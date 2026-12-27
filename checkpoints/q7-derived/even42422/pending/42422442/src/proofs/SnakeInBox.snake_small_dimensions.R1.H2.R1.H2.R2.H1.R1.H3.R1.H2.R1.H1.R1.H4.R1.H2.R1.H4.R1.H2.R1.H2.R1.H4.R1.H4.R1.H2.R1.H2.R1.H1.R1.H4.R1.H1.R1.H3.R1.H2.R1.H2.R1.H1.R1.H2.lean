import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s41362 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304291655872) (lf 1153035862943596552) (lf 57349)) (node (lf 319523) (lf 810740302842593320) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 7822284265248361283614) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 85222083657748) (lf 1810525) (lf 1810525))) (node (node (lf 13356032135) (lf 3326257) (lf 7305793440084505690132) (lf 13356032135)) (node (lf 89462576903014139050622984) (lf 1008906383028650038) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1646665) (lf 7896071249239915102252) (lf 1646665) (lf 1646665)) (node (lf 1925351) (lf 16509747227) (lf 1925351) (lf 1925351))) (node (node (lf 2080497675) (lf 3162467) (lf 17181376568) (lf 2080497675)) (node (lf 1466419) (lf 7822122127965194256400) (lf 1466419) (lf 1466419)) (node (lf 130306960629901) (lf 7896161332227578953792) (lf 130306960629901) (lf 130306960629901)) (node (lf 15638241449) (lf 936849887965347896) (lf 15638241449) (lf 15638241449))) (node (node (lf 1237015) (lf 900827137522073616) (lf 1062963868517138480) (lf 1237015)) (node (lf 35737953558569) (lf 92369446043676) (lf 35737953558569) (lf 35737953558569)) (node (lf 12544308438262509879316) (lf 1130481581190922252) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 13798732086116386390070) (lf 1130537662727225452) (lf 13798732086116386390070) (lf 13798732086116386390070)))) (node (node (node (lf 1597575) (lf 3211529) (lf 7674584201973245181964) (lf 1597575)) (node (lf 99517145063557) (lf 11275624488) (lf 99517145063557) (lf 99517145063557)) (node (lf 11806208975238779568176) (lf 7527046293573482151976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832738461) (lf 1130538756333289492) (lf 14832738461) (lf 14832738461))) (node (node (lf 756683911430455428) (lf 3473729) (lf 127553416003606) (lf 756683911430455428)) (node (lf 1044936279962452104) (lf 954873077803057219) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147973) (lf 7084369478396991160372) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 1062939682415673380) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898505) (lf 3162479) (lf 129756331606096) (lf 44531361898505)) (node (lf 93089501971846011145191444) (lf 6641602564839673528336) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 6375923727) (lf 116561923440716) (lf 6375923727) (lf 6375923727)) (node (lf 130307900154029) (lf 1044942876092203076) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 819742003734659206) (lf 878288799225069596) (lf 1153056756886061112) (lf 819742003734659206)) (node (lf 12953526441) (lf 7896026204447548293148) (lf 12953526441) (lf 12953526441)) (node (lf 65426780905495) (lf 1130512367516958732) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 7305577260705321746440) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 4630683653) (lf 3424537) (lf 108861181181966) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 11543085091) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1614019) (lf 8264961092519480180776) (lf 1614019) (lf 1614019)) (node (lf 17114587351) (lf 1130531059885998102) (lf 17114587351) (lf 17114587351))) (node (node (lf 24740957921293) (lf 3391821) (lf 101166076067876) (lf 24740957921293)) (node (lf 90671650296583557193433100) (lf 13691805772) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128107132035209) (lf 7896125296833490157620) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892455) (lf 1044926383417786406) (lf 1892455) (lf 1892455))) (node (node (lf 114358941237388) (lf 3449251) (lf 17181884534) (lf 114358941237388)) (node (lf 9002839869819446395028) (lf 7527091316375616405520) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 44535388905489) (lf 138005084799003) (lf 44535388905489) (lf 44535388905489)) (node (lf 7986913395) (lf 1062958374113345606) (lf 7986913395) (lf 7986913395))) (node (node (lf 237595) (lf 1008892084880957468) (lf 8707908146763358076998) (lf 237595)) (node (lf 1564843) (lf 7896161312436369653788) (lf 1564843) (lf 1564843)) (node (lf 15101255893) (lf 10403037198) (lf 15101255893) (lf 15101255893)) (node (lf 2007225) (lf 129751499767816) (lf 2007225) (lf 2007225)))) (node (node (node (lf 4764803079) (lf 3227941) (lf 90169885884436) (lf 4764803079)) (node (lf 31339370061863) (lf 1008905279020490804) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747289221) (lf 116559507521576) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821457) (lf 16845832248) (lf 17248821457) (lf 17248821457))) (node (node (lf 95118293082253) (lf 3424599) (lf 17181229094) (lf 95118293082253)) (node (lf 16040419471) (lf 15033172003) (lf 16040419471) (lf 16040419471)) (node (lf 59928551661581) (lf 109963377180726) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911047) (lf 138001997414448) (lf 16040911047) (lf 16040911047))) (node (node (lf 5704687637) (lf 123158389325859) (lf 140748628820006) (lf 5704687637)) (node (lf 101717107859607) (lf 139647641436176) (lf 101717107859607) (lf 101717107859607)) (node (lf 5839151123) (lf 882790748243132424) (lf 5839151123) (lf 5839151123)) (node (lf 16443662549) (lf 1098992668690514000) (lf 16443662549) (lf 16443662549))) (node (node (lf 990878240020267148) (lf 918821190502998046) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074909) (lf 8264916051025648255006) (lf 4094074909) (lf 4094074909)) (node (lf 12765570287955020955674) (lf 1130531059349127182) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 69826975227999) (lf 7305739390291907379208) (lf 69826975227999) (lf 69826975227999))))) (node (node (node (node (lf 548871) (lf 3219847) (lf 7674512144379207122956) (lf 548871)) (node (lf 1368227) (lf 864783498371137576) (lf 1368227) (lf 1368227)) (node (lf 1581247) (lf 7896107270340352737310) (lf 1581247) (lf 1581247)) (node (lf 6510321693) (lf 1130511268542185492) (lf 6510321693) (lf 6510321693))) (node (node (lf 2751602697) (lf 3424565) (lf 8560181044298291658772) (lf 2751602697)) (node (lf 101716168335497) (lf 1144014371850010678) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 7527172396562072010796) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990891) (lf 2097403) (lf 1990891) (lf 1990891))) (node (node (lf 9731956875) (lf 3342691) (lf 129755526299716) (lf 9731956875)) (node (lf 12282405043) (lf 6641539514444890226704) (lf 12282405043) (lf 12282405043)) (node (lf 8707854109071898132620) (lf 123158187999296) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 1130533261190987832) (lf 7449976939) (lf 7449976939))) (node (node (lf 5838725143) (lf 963859940119330832) (lf 7305793459875714990136) (lf 5838725143)) (node (lf 4362543157) (lf 7379472334386467536924) (lf 4362543157) (lf 4362543157)) (node (lf 14832804037) (lf 1130485979237498892) (lf 14832804037) (lf 14832804037)) (node (lf 17114783987) (lf 1108016360619688046) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1335443) (lf 3391755) (lf 7674674273965792755724) (lf 1335443)) (node (lf 125906229502117) (lf 819749701120606252) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187618913452080) (lf 94569274638376) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 794719) (lf 738675561106538518) (lf 794719) (lf 794719))) (node (node (lf 900812294115631238) (lf 3178821) (lf 7231952421693516349462) (lf 900812294115631238)) (node (lf 15772000427) (lf 13423370312) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 100067638165556) (lf 114912455614601) (lf 114912455614601)) (node (lf 6778560549) (lf 1107975678689460260) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398541) (lf 3178869) (lf 17181573200) (lf 44533509398541)) (node (lf 134702591025331) (lf 7527046280379342618640) (lf 134702591025331) (lf 134702591025331)) (node (lf 12322920481182422974478) (lf 117661971955796) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1067481769849749676) (lf 1071964473856475204) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 963870386419851398) (lf 878296495806578716) (lf 1153030369411907652) (lf 963870386419851398)) (node (lf 499739) (lf 7527136358968959959068) (lf 499739) (lf 499739)) (node (lf 12618104422856248573974) (lf 1062934733606715404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577896633) (lf 7231799291609604079624) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 11074084997) (lf 3440925) (lf 17181032462) (lf 11074084997)) (node (lf 15503532199) (lf 1144008874291871788) (lf 15503532199) (lf 15503532199)) (node (lf 1613893) (lf 8265006128515753967656) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348688) (lf 1130537656955863062) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42334217805837) (lf 3359055) (lf 127554355527716) (lf 42334217805837)) (node (lf 130303739125901) (lf 963886874261880899) (lf 130303739125901) (lf 130303739125901)) (node (lf 630859) (lf 8265105214304626065460) (lf 630859) (lf 630859)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535))) (node (node (lf 10134659219) (lf 3391869) (lf 1153012775078117412) (lf 10134659219)) (node (lf 31339772698647) (lf 7379562399781945344016) (lf 31339772698647) (lf 31339772698647)) (node (lf 114912724066449) (lf 698136016694919176) (lf 114912724066449) (lf 114912724066449)) (node (lf 16443662547) (lf 1098987171132375110) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286299) (lf 10469531676) (lf 9003074071839315427408) (lf 1286299)) (node (lf 1466523) (lf 9371909845535072895004) (lf 1466523) (lf 1466523)) (node (lf 1843415) (lf 1130494775464869902) (lf 1843415) (lf 1843415)) (node (lf 1908921) (lf 17180983304) (lf 1908921) (lf 1908921)))) (node (node (node (lf 2617434119) (lf 3162407) (lf 107762072190996) (lf 2617434119)) (node (lf 57728185999399) (lf 12080144436) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670170696942895236) (lf 7084360466799689891884) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 13288128539) (lf 876647) (lf 876647))) (node (node (lf 112710479093893) (lf 3391835) (lf 13959299120) (lf 112710479093893)) (node (lf 130854635782310) (lf 1144037461594194016) (lf 130854635782310) (lf 130854635782310)) (node (lf 100344827939107644646129676) (lf 7896161326730020814902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15503777959) (lf 138004279394352) (lf 15503777959) (lf 15503777959))) (node (node (lf 117108525670547) (lf 756694357259911184) (lf 8707800042780114944038) (lf 117108525670547)) (node (lf 135801968418967) (lf 7526983236581629083676) (lf 135801968418967) (lf 135801968418967)) (node (lf 14295916691) (lf 936833943771676680) (lf 14295916691) (lf 14295916691)) (node (lf 16443416757) (lf 140751447654427) (lf 16443416757) (lf 16443416757))) (node (node (lf 1302559) (lf 963857187447791646) (lf 1302559) (lf 1302559)) (node (lf 499741) (lf 7527082316872943042590) (lf 499741) (lf 499741)) (node (lf 2056413) (lf 1098963530759962638) (lf 2056413) (lf 2056413)) (node (lf 1720444884026638398) (lf 7305793433487435923464) (lf 1720444884026638398) (lf 1720444884026638398))))) (node (node (node (node (lf 1106053) (lf 3326211) (lf 107761535320076) (lf 1106053)) (node (lf 29140078370853) (lf 918841537642201128) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292319) (lf 112160789856286) (lf 12819292319) (lf 12819292319)) (node (lf 761933) (lf 1130517865612050452) (lf 761933) (lf 761933))) (node (node (lf 79791760605864921497911300) (lf 3506487) (lf 1153035863748902932) (lf 79791760605864921497911300)) (node (lf 128105521160357) (lf 954868679756505152) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 7822338316140471222316) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 137999715532836) (lf 1990819) (lf 1990819))) (node (node (lf 10671480971) (lf 3260777) (lf 114362497499206) (lf 10671480971)) (node (lf 16308953267) (lf 7822131135164449013776) (lf 16308953267) (lf 16308953267)) (node (lf 6376005703) (lf 112163608428616) (lf 6376005703) (lf 6376005703)) (node (lf 9224444023324234301610) (lf 1130537659237564472) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 47832447049751) (lf 1008913528579162128) (lf 7674737348549831868472) (lf 47832447049751)) (node (lf 101717107974313) (lf 9371720694350722990108) (lf 101717107974313) (lf 101717107974313)) (node (lf 16443416725) (lf 1130494775330652172) (lf 16443416725) (lf 16443416725)) (node (lf 17114783959) (lf 140754334679156) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 872488965) (lf 3162383) (lf 8560226075896518934540) (lf 872488965)) (node (lf 8412490009117514285188) (lf 918828887084204067) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140750441922748) (lf 7379508369780556333096) (lf 140750441922748) (lf 140750441922748)) (node (lf 8523604055) (lf 137998776008726) (lf 8523604055) (lf 8523604055))) (node (node (lf 80396297311661228071944203) (lf 3342661) (lf 7674728322658879438870) (lf 80396297311661228071944203)) (node (lf 26941055131685) (lf 963882481382768716) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027399365) (lf 7896071253637961613364) (lf 14027399365) (lf 14027399365)) (node (lf 15638241445) (lf 1130504672680280102) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035389090457605750796) (lf 3342709) (lf 17181769832) (lf 10035389090457605750796)) (node (lf 103916265447573) (lf 7084360451406527102992) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 123159664394326) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 1107993270875504708) (lf 1957999) (lf 1957999))) (node (node (lf 3825393673) (lf 878307490923020316) (lf 9076734940747651481668) (lf 3825393673)) (node (lf 417835) (lf 105563585773596) (lf 417835) (lf 417835)) (node (lf 14967038151) (lf 1098963530625744908) (lf 14967038151) (lf 14967038151)) (node (lf 2023657) (lf 90169080578056) (lf 2023657) (lf 2023657)))) (node (node (node (lf 13221601413) (lf 3359007) (lf 1153035863346249742) (lf 13221601413)) (node (lf 15503646887) (lf 864790088998453300) (lf 15503646887) (lf 15503646887)) (node (lf 97926681115943860034904130) (lf 7896107275837910876200) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 193520556818512) (lf 11007123492) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 95117487743115) (lf 3375445) (lf 11140464678) (lf 95117487743115)) (node (lf 846771849111306380) (lf 14228676692) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772246155) (lf 139650057355316) (lf 15772246155) (lf 15772246155)) (node (lf 7986798663) (lf 1107976778201088038) (lf 7986798663) (lf 7986798663))) (node (node (lf 14161207443) (lf 3506557) (lf 8560118002699601379364) (lf 14161207443)) (node (lf 65424633159703) (lf 7527172381168909221904) (lf 65424633159703) (lf 65424633159703)) (node (lf 1008921229187940496) (lf 16845438984) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16309182643) (lf 140754334302278) (lf 16309182643) (lf 16309182643))) (node (node (lf 1286173) (lf 878294296917508126) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 7527028273677414498334) (lf 2056347) (lf 2056347)) (node (lf 1745097) (lf 1130504671069667342) (lf 1745097) (lf 1745097)) (node (lf 2056427) (lf 1153011673687425032) (lf 2056427) (lf 2056427)))) (node (node (node (lf 10134560903) (lf 3309863) (lf 129752305074196) (lf 10134560903)) (node (lf 57727649128485) (lf 878307492667850806) (lf 57727649128485) (lf 57727649128485)) (node (lf 6912925767) (lf 7896017206044386557996) (lf 6912925767) (lf 6912925767)) (node (lf 876611) (lf 16846028880) (lf 876611) (lf 876611))) (node (node (lf 7526974222789667537028) (lf 3318163) (lf 16509747248) (lf 7526974222789667537028)) (node (lf 1071961176328683662) (lf 17047249022) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 121510062301381) (lf 9371909859828724056118) (lf 121510062301381) (lf 121510062301381)) (node (lf 1621353597059760168) (lf 138004682096688) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 117110136348821) (lf 878296495001272336) (lf 1044936275599491120) (lf 117110136348821)) (node (lf 9076653869361651925142) (lf 9371657643955939688476) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8929188018558074372242) (lf 1062934733338279944) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 69826975260759) (lf 1071984265065775208) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960982613777399830) (lf 10603487262) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12685058221) (lf 7379517371482252951582) (lf 12685058221) (lf 12685058221)) (node (lf 2056415) (lf 1130485979774369812) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 1153029265873731592) (lf 9445881521099734106302) (lf 9445881521099734106302))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 129751768203276) (lf 1597573)) (node (lf 88255274414894044026257412) (lf 963877533915988008) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 9371909846634584522782) (lf 17114325151) (lf 17114325151)) (node (lf 15101305037) (lf 1071941933398343700) (lf 15101305037) (lf 15101305037))) (node (node (lf 92918464454789) (lf 3350935) (lf 101165136543766) (lf 92918464454789)) (node (lf 1044936279962468516) (lf 12885450816) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12101532526851584983048) (lf 117659287601196) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 7852597349) (lf 891802896575283236) (lf 7852597349) (lf 7852597349))) (node (node (lf 9346855575561) (lf 3195245) (lf 134153707094086) (lf 9346855575561)) (node (lf 31339638464533) (lf 7379454313390888255504) (lf 31339638464533) (lf 31339638464533)) (node (lf 7449698375) (lf 123158724870216) (lf 7449698375) (lf 7449698375)) (node (lf 7315693645) (lf 891820488761327684) (lf 7315693645) (lf 7315693645))) (node (node (lf 100615985488007) (lf 13087408144) (lf 8707800052675719594040) (lf 100615985488007)) (node (lf 12416639145) (lf 7896017197248293535772) (lf 12416639145) (lf 12416639145)) (node (lf 65426781003847) (lf 1130504670935449612) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577650871) (lf 78074452492296) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1409392645) (lf 3457297) (lf 90169483231246) (lf 1409392645)) (node (lf 30239321546759) (lf 963864889196724268) (lf 30239321546759) (lf 30239321546759)) (node (lf 565315) (lf 98967321215016) (lf 565315) (lf 565315)) (node (lf 8523603999) (lf 891797948437413910) (lf 8523603999) (lf 8523603999))) (node (node (lf 1155085) (lf 3375433) (lf 9076734915458884042774) (lf 1155085)) (node (lf 26941055082509) (lf 1008918479804039244) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490495625) (lf 7527172400960118521908) (lf 13490495625) (lf 13490495625)) (node (lf 16443547845) (lf 1130512369261789222) (lf 16443547845) (lf 16443547845))) (node (node (lf 114908697059465) (lf 3252619) (lf 135255903092846) (lf 114908697059465)) (node (lf 134702322458773) (lf 98965710602256) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510223433) (lf 137998775836694) (lf 6510223433) (lf 6510223433)) (node (lf 17114718443) (lf 936857584546742342) (lf 17114718443) (lf 17114718443))) (node (node (lf 153935386165268) (lf 918841536836894748) (lf 8560226107782356140102) (lf 153935386165268)) (node (lf 1548459) (lf 7896107269240841109532) (lf 1548459) (lf 1548459)) (node (lf 16577650839) (lf 140754333827084) (lf 16577650839) (lf 16577650839)) (node (lf 2105589) (lf 107761266884616) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1105927) (lf 3490079) (lf 7231799298206673846292) (lf 1105927)) (node (lf 26940786663461) (lf 963869282075574307) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 7822338313941447966760) (lf 117111747322053) (lf 117111747322053)) (node (lf 141302345490641) (lf 393243) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112711552835723) (lf 3490133) (lf 114360350015526) (lf 112711552835723)) (node (lf 8707709974640019669132) (lf 14362001475) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551710733) (lf 7896071254737473241142) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577798375) (lf 138001057775664) (lf 16577798375) (lf 16577798375))) (node (node (lf 29139004465171) (lf 3408255) (lf 1153049058962374692) (lf 29139004465171)) (node (lf 93696104730989123407757334) (lf 116557896908816) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008921229187940496) (lf 85221278351368) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7852679221) (lf 1062963871671484496) (lf 7852679221) (lf 7852679221))) (node (node (lf 103914386137229) (lf 878301993499017246) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575917) (lf 7084324430306089467934) (lf 4362575917) (lf 4362575917)) (node (lf 761939) (lf 1130512367651176462) (lf 761939) (lf 761939)) (node (lf 208914994659388) (lf 891787497708060680) (lf 208914994659388) (lf 208914994659388)))) (node (node (node (lf 11208351879) (lf 3457325) (lf 9002758786880050085908) (lf 11208351879)) (node (lf 31339370061833) (lf 954870335600754742) (lf 31339370061833) (lf 31339370061833)) (node (lf 963880284776317062) (lf 7896026213243641315372) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1925349) (lf 16846258284) (lf 1925349) (lf 1925349))) (node (node (lf 7527046286980976582788) (lf 3473761) (lf 114361557975096) (lf 7527046286980976582788)) (node (lf 35737416572945) (lf 6641530507245635469328) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510062301325) (lf 109964048269376) (lf 121510062301325) (lf 121510062301325)) (node (lf 1621353596925313064) (lf 1130511270958104632) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 954862087519248530) (lf 819734301515366416) (lf 140750642249776) (lf 954862087519248530)) (node (lf 1515577) (lf 7379454319987958022172) (lf 1515577) (lf 1515577)) (node (lf 64327135158293) (lf 1130537656016338952) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975162423) (lf 1130538761970434152) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 999903581552459926) (lf 1144003926154002462) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564735) (lf 8264961087021922041886) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 738675560972320788) (lf 1728667) (lf 1728667)) (node (lf 17249067233) (lf 9076689871766028861448) (lf 17249067233) (lf 17249067233)))))) (node (node (node (node (node (lf 286725) (lf 3162371) (lf 1153049057083326472) (lf 286725)) (node (lf 352291) (lf 878300894658461736) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 7896071241543333707806) (lf 8523341879) (lf 8523341879)) (node (lf 6510321749) (lf 137998641790996) (lf 6510321749) (lf 6510321749))) (node (node (lf 7305658333200028598407) (lf 3195187) (lf 9076680871163843870740) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 1008913531129298998) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 8265006130714777223212) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990887) (lf 16510050422) (lf 1990887) (lf 1990887))) (node (node (lf 2080497671) (lf 3195235) (lf 108864805060676) (lf 2080497671)) (node (lf 3691421747) (lf 85771570872336) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132676) (lf 116561118134336) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15638012073) (lf 1130517868027969592) (lf 15638012073) (lf 15638012073))) (node (node (lf 2080563219) (lf 918841536031588368) (lf 1071971067906097200) (lf 2080563219)) (node (lf 4362543159) (lf 6641602571436743295004) (lf 4362543159) (lf 4362543159)) (node (lf 14295916741) (lf 698139315498287116) (lf 14295916741) (lf 14295916741)) (node (lf 13798732086116386258998) (lf 140754334613612) (lf 13798732086116386258998) (lf 13798732086116386258998)))) (node (node (node (lf 1204363) (lf 3227913) (lf 7674593209172499939340) (lf 1204363)) (node (lf 125906229469349) (lf 13087604776) (lf 125906229469349) (lf 125906229469349)) (node (lf 1441187619047702584) (lf 7822194198753371848744) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1008927826794610844) (lf 140754333892628) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 900799099506311300) (lf 3506497) (lf 129752439291926) (lf 900799099506311300)) (node (lf 1400875) (lf 963880277192015939) (lf 1400875) (lf 1400875)) (node (lf 110514274869385) (lf 7527091336166825705524) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1071946881670430756) (lf 7315693605) (lf 7315693605))) (node (node (lf 44533509398543) (lf 3244399) (lf 130855843250256) (lf 44533509398543)) (node (lf 93091568025198314593337364) (lf 6715389541134645952528) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7449665551) (lf 117661435084876) (lf 7449665551) (lf 7449665551)) (node (lf 130307497500845) (lf 1130531062973005892) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 963857191810515078) (lf 756694358065217564) (lf 7674737355146901635140) (lf 963857191810515078)) (node (lf 864792845495992488) (lf 8264961085922410414108) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 12618104422856248672326) (lf 936833944040112140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249001717) (lf 7674512142180183867400) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 4630814725) (lf 3490073) (lf 114358739402766) (lf 4630814725)) (node (lf 10847144912192639614982) (lf 11544059948) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1630403) (lf 100066832859176) (lf 1630403) (lf 1630403)) (node (lf 14967038111) (lf 1130533258909286422) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143965709) (lf 3440973) (lf 107763145932836) (lf 42333143965709)) (node (lf 90673421238059478307651596) (lf 1144026466477916236) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012041) (lf 112162266251316) (lf 15638012041) (lf 15638012041)) (node (lf 7449944167) (lf 1130531060959739942) (lf 7449944167) (lf 7449944167))) (node (node (lf 114358941237384) (lf 3187075) (lf 747687701318516772) (lf 114358941237384)) (node (lf 9002857884217955877012) (lf 7822239221555506102288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53331750395921) (lf 138005219033115) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679219) (lf 1130533262130511942) (lf 7852679219) (lf 7852679219))) (node (node (lf 253979) (lf 1008913529384468508) (lf 1153049061244076102) (lf 253979)) (node (lf 1564827) (lf 116558702215196) (lf 1564827) (lf 1564827)) (node (lf 14430150857) (lf 16845488142) (lf 14430150857) (lf 14430150857)) (node (lf 2105577) (lf 130851011411976) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1543626759) (lf 3260709) (lf 91269397528596) (lf 1543626759)) (node (lf 26940786663433) (lf 1008913530995081268) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172896167502018) (lf 117659019165736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1153045214564942032) (lf 13153894427) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112710479126669) (lf 3473751) (lf 12348489776) (lf 112710479126669)) (node (lf 16040583335) (lf 15033720928) (lf 16040583335) (lf 16040583335)) (node (lf 100344827939109294114947140) (lf 9371846809433940754486) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911015) (lf 114359611818032) (lf 16040911015) (lf 16040911015))) (node (node (lf 29139004465157) (lf 734172510832263184) (lf 7231952430489609371686) (lf 29139004465157)) (node (lf 135802102669479) (lf 6641539521041959993372) (lf 135802102669479) (lf 135802102669479)) (node (lf 102158438002440724053245970) (lf 1130511267736879112) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662517) (lf 1130537660848177232) (lf 16443662517) (lf 16443662517))) (node (node (lf 990895282651873428) (lf 954852741804097566) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499765) (lf 94568603549726) (lf 499765) (lf 499765)) (node (lf 1827037) (lf 1130533258372415502) (lf 1827037) (lf 1827037)) (node (lf 69826975227967) (lf 7674674271766769500168) (lf 69826975227967) (lf 69826975227967))))) (node (node (node (node (lf 155659) (lf 3227907) (lf 90169349013516) (lf 155659)) (node (lf 1400995) (lf 900812295390167080) (lf 1400995) (lf 1400995)) (node (lf 12953575583) (lf 109961766567966) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 891797948303196180) (lf 6241820749) (lf 6241820749))) (node (node (lf 4899086345) (lf 3506485) (lf 8560226080294565445652) (lf 4899086345)) (node (lf 128105521160359) (lf 900825483422752832) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 7896107278036934131756) (lf 44535120453641) (lf 44535120453641)) (node (lf 1925315) (lf 747687708499165220) (lf 1925315) (lf 1925315))) (node (node (lf 87420906365063) (lf 3178857) (lf 130855037943876) (lf 87420906365063)) (node (lf 12148170899) (lf 7084261372214724771856) (lf 12148170899) (lf 12148170899)) (node (lf 8707854107422429315212) (lf 9371954901322555981888) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449960491) (lf 1071957876786708536) (lf 7449960491) (lf 7449960491))) (node (node (lf 5838921751) (lf 963849490866397200) (lf 7674728341350577111096) (lf 5838921751)) (node (lf 3825639465) (lf 7527046286976412385308) (lf 3825639465) (lf 3825639465)) (node (lf 14832803989) (lf 10403020812) (lf 14832803989) (lf 14832803989)) (node (lf 16577880279) (lf 1130538762373087342) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597587) (lf 3195149) (lf 8707691942095406694412) (lf 1597587)) (node (lf 125906229436549) (lf 864785690750451747) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304824) (lf 9371720700947792756776) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523620447) (lf 747682760361295894) (lf 8523620447) (lf 8523620447))) (node (node (lf 900812294115631236) (lf 3195205) (lf 7305739397988488773654) (lf 900812294115631236)) (node (lf 1400971) (lf 1144024264971190339) (lf 1400971) (lf 1400971)) (node (lf 15638012103) (lf 9371765743541136310324) (lf 15638012103) (lf 15638012103)) (node (lf 15906709733) (lf 91269867372582) (lf 15906709733) (lf 15906709733))) (node (node (lf 44533509398537) (lf 3195253) (lf 129757942218856) (lf 44533509398537)) (node (lf 99517816152213) (lf 94567664025616) (lf 99517816152213) (lf 99517816152213)) (node (lf 12322920488879407054862) (lf 9371909876321398472788) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 130307833036972) (lf 1130534361507938372) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 7896026205551422750854) (lf 810737553593761820) (lf 8560226106682844512324) (lf 7896026205551422750854)) (node (lf 516147) (lf 7822284264148849655836) (lf 516147) (lf 516147)) (node (lf 14430134471) (lf 1130533258238197772) (lf 14430134471) (lf 14430134471)) (node (lf 17249001705) (lf 7305586267904576503816) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 13221568645) (lf 3473693) (lf 828740400520232974) (lf 13221568645)) (node (lf 100616656707719) (lf 819754099167117364) (lf 100616656707719) (lf 100616656707719)) (node (lf 46734412161093) (lf 105564391079976) (lf 46734412161093) (lf 46734412161093)) (node (lf 1585320401457348688) (lf 1130538756467507222) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 80999653353768227677749252) (lf 3408207) (lf 129753378816036) (lf 80999653353768227677749252)) (node (lf 103915460010125) (lf 1008922875703066708) (lf 103915460010125) (lf 103915460010125)) (node (lf 876619) (lf 117659824472116) (lf 876619) (lf 876619)) (node (lf 7986864231) (lf 1130534359494672422) (lf 7986864231) (lf 7986864231))) (node (node (lf 12013707411) (lf 3416479) (lf 828752495148138532) (lf 12013707411)) (node (lf 65424767508519) (lf 7527136352371890192400) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709085556881) (lf 1130481580922486792) (lf 123709085556881) (lf 123709085556881)) (node (lf 16443662515) (lf 1130537660177088582) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302683) (lf 13087506460) (lf 1153051260938453072) (lf 1302683)) (node (lf 2056371) (lf 123155772080156) (lf 2056371) (lf 2056371)) (node (lf 1761481) (lf 85221681004558) (lf 1761481) (lf 1761481)) (node (lf 1153056760913526968) (lf 738665108900970504) (lf 1153056760913526968) (lf 1153056760913526968)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 108861583835156) (lf 4764917767)) (node (lf 57727112241161) (lf 13087703092) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172895966150788) (lf 7379508371979579588652) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 942183) (lf 13288824902) (lf 942183) (lf 942183))) (node (node (lf 112711552835717) (lf 3440987) (lf 15570108464) (lf 112711552835717)) (node (lf 130853293572238) (lf 17046683683) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912724082885) (lf 116560447045686) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870068535266164902) (lf 129752774836272) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117110136283283) (lf 878294295977984016) (lf 1153049059096592422) (lf 117110136283283)) (node (lf 135801968320663) (lf 7822131141761518780444) (lf 135801968320663) (lf 135801968320663)) (node (lf 16309215443) (lf 1130517864806744072) (lf 16309215443) (lf 16309215443)) (node (lf 134705544077493) (lf 140754334384208) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 34636696838159) (lf 963877533244899358) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559221) (lf 7822230222052832739358) (lf 12953559221) (lf 12953559221)) (node (lf 1810587) (lf 1107970730014720014) (lf 1810587) (lf 1810587)) (node (lf 141304358953199) (lf 7674728314962298044424) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1138821) (lf 3350935) (lf 108861046964236) (lf 1138821)) (node (lf 88255274414894044227608610) (lf 954855490918711336) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325175) (lf 116558836432926) (lf 17114325175) (lf 17114325175)) (node (lf 6241755165) (lf 1044920335634071572) (lf 6241755165) (lf 6241755165))) (node (node (lf 92918464454791) (lf 3359035) (lf 9076897043945958047764) (lf 92918464454791)) (node (lf 128104447385737) (lf 1008911880586788928) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729259970569) (lf 7896125292435443646508) (lf 57729259970569) (lf 57729259970569)) (node (lf 8929278100447367282850) (lf 828752501791981604) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480967) (lf 3309929) (lf 127556637229126) (lf 10671480967)) (node (lf 16308920467) (lf 86871082516496) (lf 16308920467) (lf 16308920467)) (node (lf 7449747527) (lf 116561655005256) (lf 7449747527) (lf 7449747527)) (node (lf 1941613) (lf 1130538758749208632) (lf 1941613) (lf 1941613))) (node (node (lf 100615985488019) (lf 9663963152) (lf 8560181064089500958776) (lf 100615985488019)) (node (lf 12416639157) (lf 7084360458003596869660) (lf 12416639157) (lf 12416639157)) (node (lf 134704470204565) (lf 85221546786828) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783927) (lf 76974940848136) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 1409359877) (lf 3244303) (lf 8707800028486463782924) (lf 1409359877)) (node (lf 8412526037914533249156) (lf 918828892922937388) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 140750441922744) (lf 7527082322370501181480) (lf 140750441922744) (lf 140750441922744)) (node (lf 6376054815) (lf 1130504671606538262) (lf 6376054815) (lf 6376054815))) (node (node (lf 9597722763) (lf 3162439) (lf 8560172038198548529174) (lf 9597722763)) (node (lf 59926672416811) (lf 963882476215304259) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 8265006135112823734324) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443613413) (lf 882796796832153638) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389090457605734408) (lf 3162487) (lf 134156257230956) (lf 10035389090457605734408)) (node (lf 101716973625493) (lf 7379508356586416799760) (lf 101716973625493) (lf 101716973625493)) (node (lf 5436448841) (lf 139652339056726) (lf 5436448841) (lf 5436448841)) (node (lf 8523735147) (lf 1130538759554515012) (lf 8523735147) (lf 8523735147))) (node (node (lf 3825377289) (lf 900805692213452828) (lf 1153035866970128452) (lf 3825377289)) (node (lf 11584834534455200006170) (lf 9371810766343270563868) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 14967038103) (lf 1130537656284774412) (lf 14967038103) (lf 14967038103)) (node (lf 16577798329) (lf 91268592222216) (lf 16577798329) (lf 16577798329)))) (node (node (node (lf 11074183301) (lf 3408159) (lf 82473304375316) (lf 11074183301)) (node (lf 15503515783) (lf 900818892459933748) (lf 15503515783) (lf 15503515783)) (node (lf 97926681079912863791333380) (lf 8265042157312772997160) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 193520556802128) (lf 16845668388) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 112709673787531) (lf 3391829) (lf 101166210285606) (lf 112709673787531)) (node (lf 1062952877763674276) (lf 1144030864524427348) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1053954476615417994) (lf 7379562420672666271798) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986798631) (lf 1130538757541249062) (lf 7986798631) (lf 7986798631))) (node (node (lf 7748434236364146507923) (lf 3539325) (lf 8707691955289546227748) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 7822320286348798918672) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 114912656949392) (lf 738675560167014408) (lf 114912656949392) (lf 114912656949392)) (node (lf 9224480056519836713138) (lf 1044949469739221019) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164998020038606868) (lf 810734798842003486) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 9224227824150015983770) (lf 92369580261406) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1843401) (lf 882790748645785614) (lf 1843401) (lf 1843401)) (node (lf 7852630109) (lf 747672308155727880) (lf 7852630109) (lf 7852630109)))) (node (node (node (lf 11208302727) (lf 3326247) (lf 134150351650836) (lf 11208302727)) (node (lf 31338833158153) (lf 918834384642531382) (lf 31338833158153) (lf 31338833158153)) (node (lf 5839052807) (lf 98967589650476) (lf 5839052807) (lf 5839052807)) (node (lf 942147) (lf 15570526312) (lf 942147) (lf 942147))) (node (node (lf 7527046280383705464964) (lf 3375457) (lf 2097200) (lf 7527046280383705464964)) (node (lf 35737416605737) (lf 5829873768000938803216) (lf 35737416605737) (lf 35737416605737)) (node (lf 130306155323589) (lf 123157516910646) (lf 130306155323589) (lf 130306155323589)) (node (lf 13282128667113555558440) (lf 138005084799024) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 117110136283269) (lf 810737552788455440) (lf 1062950674377408560) (lf 117110136283269)) (node (lf 9076626847213796245654) (lf 6346436651858344083484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 1130533257969762312) (lf 1744981) (lf 1744981)) (node (lf 69826975260727) (lf 1130534363923857512) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10551960982613777399822) (lf 10940039198) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12685058205) (lf 7527091324072197799966) (lf 12685058205) (lf 12685058205)) (node (lf 1826971) (lf 9932333076) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 7674737322161552801800) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 135249326424076) (lf 1138823)) (node (lf 99517413531813) (lf 1008898686447255592) (lf 99517413531813) (lf 99517413531813)) (node (lf 1581121) (lf 123155906297886) (lf 1581121) (lf 1581121)) (node (lf 15101304989) (lf 1130534358286712852) (lf 15101304989) (lf 15101304989))) (node (node (lf 110510650499205) (lf 3375425) (lf 107762206408726) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 13087801408) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12101532530700077006856) (lf 9371909854331165917228) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 7047258181) (lf 1130512369127571492) (lf 7047258181) (lf 7047258181))) (node (node (lf 26939175854093) (lf 3244397) (lf 135253218738246) (lf 26939175854093)) (node (lf 64325255864357) (lf 7527028265980833103888) (lf 64325255864357) (lf 64325255864357)) (node (lf 5033746447) (lf 139651399532616) (lf 5033746447) (lf 5033746447)) (node (lf 7315693613) (lf 1130512371275055172) (lf 7315693613) (lf 7315693613))) (node (node (lf 118208171532423) (lf 1144003925214478352) (lf 9002947957855609290808) (lf 118208171532423)) (node (lf 106115288703145) (lf 98966515908636) (lf 106115288703145) (lf 106115288703145)) (node (lf 47834326425623) (lf 882790748511567884) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204310421687) (lf 1152999579059339272) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 2483134469) (lf 3490065) (lf 9529851918) (lf 2483134469)) (node (lf 10846928731713944436742) (lf 1008900885470511148) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 581699) (lf 7084369471799921393704) (lf 581699) (lf 581699)) (node (lf 15101321431) (lf 1130512368188047382) (lf 15101321431) (lf 15101321431))) (node (node (lf 42332338626571) (lf 3424585) (lf 1153035863883120662) (lf 42332338626571)) (node (lf 59926672416805) (lf 13690830883) (lf 59926672416805) (lf 59926672416805)) (node (lf 128106595131529) (lf 7822320306140008218676) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547813) (lf 936839987327189019) (lf 16443547813) (lf 16443547813))) (node (node (lf 114908697043081) (lf 3277175) (lf 17181818990) (lf 114908697043081)) (node (lf 6936804533563976614036) (lf 9371756716550672252944) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5436416017) (lf 2056219) (lf 5436416017) (lf 5436416017)) (node (lf 17114718439) (lf 1130517868967493702) (lf 17114718439) (lf 17114718439))) (node (node (lf 153935386165256) (lf 954852741669879836) (lf 8707800060372300988486) (lf 153935386165256)) (node (lf 1548443) (lf 109961632350236) (lf 1548443) (lf 1548443)) (node (lf 135804116164759) (lf 698139315632504846) (lf 135804116164759) (lf 135804116164759)) (node (lf 17248985273) (lf 108860778528776) (lf 17248985273) (lf 17248985273)))) (node (node (node (lf 1006706695) (lf 3522847) (lf 7305586274501646270484) (lf 1006706695)) (node (lf 31338833174565) (lf 963869282075697204) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 7896125290236420390952) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 1269808) (lf 15101305041) (lf 15101305041))) (node (node (lf 86321394720901) (lf 3539285) (lf 127554489745446) (lf 86321394720901)) (node (lf 1062952877763625100) (lf 14362894422) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 8265006136212335362102) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257863) (lf 107762541953072) (lf 15638257863) (lf 15638257863))) (node (node (lf 1946329093) (lf 3441023) (lf 1153056755543883812) (lf 1946329093)) (node (lf 101717107957927) (lf 9371900831738748370960) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 137997836484616) (lf 1728595) (lf 1728595)) (node (lf 7852564533) (lf 1130533262801600592) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506572181645) (lf 864777994370547742) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575901) (lf 7379472335485979164702) (lf 4362575901) (lf 4362575901)) (node (lf 778323) (lf 936833944174329870) (lf 778323) (lf 778323)) (node (lf 208914457788476) (lf 1044909887320358920) (lf 208914457788476) (lf 208914457788476)))) (node (node (node (lf 13355835527) (lf 3178801) (lf 7231952420594004721684) (lf 13355835527)) (node (lf 57728186064937) (lf 963870386754863158) (lf 57728186064937) (lf 57728186064937)) (node (lf 1035937878814244998) (lf 8264961094718503436332) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990885) (lf 15973179502) (lf 1990885) (lf 1990885))) (node (node (lf 1171471) (lf 3490145) (lf 127555697705016) (lf 1171471)) (node (lf 1369121227708629008) (lf 6715317483540607893520) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 130306155323533) (lf 7822338327135587500096) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257865) (lf 891813891691561016) (lf 15638257865) (lf 15638257865))) (node (node (lf 954862087049461892) (lf 864770297789153296) (lf 1044943972181000240) (lf 954862087049461892)) (node (lf 35737953558581) (lf 7527028272577902870556) (lf 35737953558581) (lf 35737953558581)) (node (lf 64327135043605) (lf 1130538755527983112) (lf 64327135043605) (lf 64327135043605)) (node (lf 69826975031351) (lf 140754334580840) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 999903581552459918) (lf 1144001175226966046) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592311) (lf 100066161770526) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 1130493676355878932) (lf 2056395) (lf 2056395)) (node (lf 17249067201) (lf 1153030365385375752) (lf 17249067201) (lf 17249067201)))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 78074720927756) (lf 548869)) (node (lf 417827) (lf 819747494782369827) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 8265006123018195828766) (lf 8523341855) (lf 8523341855)) (node (lf 6510321741) (lf 1130504671472320532) (lf 6510321741) (lf 6510321741))) (node (node (lf 1122313) (lf 3375413) (lf 1153029266679037972) (lf 1122313)) (node (lf 92919941079177) (lf 12215148598) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259987013) (lf 105564659515436) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 16846340214) (lf 1892547) (lf 1892547))) (node (node (lf 9961376916589078724614) (lf 3260771) (lf 114362363281476) (lf 9961376916589078724614)) (node (lf 7717969971) (lf 9371648630159615164432) (lf 7717969971) (lf 7717969971)) (node (lf 8117504253868195217548) (lf 8265105220901695832128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1049465172316979368) (lf 1044936279022436408) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 2080563207) (lf 954852740864573456) (lf 140751447654448) (lf 2080563207)) (node (lf 3825655849) (lf 6715389547731715719196) (lf 3825655849) (lf 3825655849)) (node (lf 16443416787) (lf 1130484879725854732) (lf 16443416787) (lf 16443416787)) (node (lf 13798700558169410289718) (lf 1099009161364930670) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335435) (lf 3293449) (lf 828739301008605196) (lf 1335435)) (node (lf 125905424130181) (lf 1144006675268616232) (lf 125905424130181) (lf 125905424130181)) (node (lf 1441187619047702576) (lf 7895981175048344272936) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826911) (lf 10403102742) (lf 1826911) (lf 1826911))) (node (node (lf 7379454313395251101828) (lf 3522881) (lf 135249997512726) (lf 7379454313395251101828)) (node (lf 1417387) (lf 13422362659) (lf 1417387) (lf 1417387)) (node (lf 14027399367) (lf 7896026217641687826484) (lf 14027399367) (lf 14027399367)) (node (lf 7852564549) (lf 1098968479434702884) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175837705) (lf 3285391) (lf 134154378182736) (lf 26939175837705)) (node (lf 101716973740197) (lf 7084324422609508073488) (lf 101716973740197) (lf 101716973740197)) (node (lf 12322920488879407054918) (lf 123158993305676) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 130307833233612) (lf 1062957274601717828) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 963870386419851410) (lf 878294296783290396) (lf 8560181070686570725444) (lf 963870386419851410)) (node (lf 516157) (lf 100066027552796) (lf 516157) (lf 516157)) (node (lf 12617996332616565440534) (lf 1044920335097200652) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16577896681) (lf 8559955857719852957704) (lf 16577896681) (lf 16577896681)))) (node (node (node (lf 9463472261) (lf 3375389) (lf 127552879132686) (lf 9463472261)) (node (lf 12282306727) (lf 11543273516) (lf 12282306727) (lf 12282306727)) (node (lf 1663171) (lf 9371765736944066543656) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 1071941933532561430) (lf 17114587295) (lf 17114587295))) (node (node (lf 42334217707533) (lf 3457357) (lf 108862657576996) (lf 42334217707533)) (node (lf 95119232770189) (lf 1144026463994478659) (lf 95119232770189) (lf 95119232770189)) (node (lf 8560226109437932765320) (lf 7896161325630509187124) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7986815079) (lf 1062940781927301158) (lf 7986815079) (lf 7986815079))) (node (node (lf 114358941221000) (lf 3219847) (lf 6789149506826970382372) (lf 114358941221000)) (node (lf 9002857885867424645268) (lf 100065222246416) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53331750363153) (lf 698134917183275016) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986896979) (lf 1071965573368102982) (lf 7986896979) (lf 7986896979))) (node (node (lf 221203) (lf 10469269532) (lf 8707908152260916215888) (lf 221203)) (node (lf 2056383) (lf 8265105201110486532124) (lf 2056383) (lf 2056383)) (node (lf 1761493) (lf 738675560569667598) (lf 1761493) (lf 1761493)) (node (lf 17248886969) (lf 134149546344456) (lf 17248886969) (lf 17248886969)))) (node (node (node (lf 2617368583) (lf 3309861) (lf 9932505108) (lf 2617368583)) (node (lf 57727649128487) (lf 12080021539) (lf 57727649128487) (lf 57727649128487)) (node (lf 7822338331541218279556) (lf 123156577386536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 843877) (lf 13154607172) (lf 843877) (lf 843877))) (node (node (lf 112711552868493) (lf 3490135) (lf 13153894448) (lf 112711552868493)) (node (lf 16040386703) (lf 15033172035) (lf 16040386703) (lf 16040386703)) (node (lf 100344237589254090412032012) (lf 7896125297933001785398) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577781959) (lf 138002668585008) (lf 16577781959) (lf 16577781959))) (node (node (lf 46732801187861) (lf 702640711203520528) (lf 8560118003799113007142) (lf 46732801187861)) (node (lf 135802102669463) (lf 6715326497336932417564) (lf 135802102669463) (lf 135802102669463)) (node (lf 14430150867) (lf 891797947497889800) (lf 14430150867) (lf 14430150867)) (node (lf 16443547861) (lf 1107999867945271376) (lf 16443547861) (lf 16443547861))) (node (node (lf 990895282651873420) (lf 954849988058832926) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4094009373) (lf 9371720695450234617886) (lf 4094009373) (lf 4094009373)) (node (lf 1810643) (lf 1071941932995690510) (lf 1810643) (lf 1810643)) (node (lf 1720444884563640414) (lf 8560117987306438590472) (lf 1720444884563640414) (lf 1720444884563640414))))) (node (node (node (node (lf 286731) (lf 3293443) (lf 9395634188) (lf 286731)) (node (lf 1466531) (lf 900827139132686376) (lf 1466531) (lf 1466531)) (node (lf 17114341567) (lf 7822338308443889827870) (lf 17114341567) (lf 17114341567)) (node (lf 761941) (lf 1130512368053829652) (lf 761941) (lf 761941))) (node (node (lf 40134926016521) (lf 3359031) (lf 9002947938064399990804) (lf 40134926016521)) (node (lf 128104447402121) (lf 900827140743299136) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 8265042159511796252716) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925283) (lf 1130494776941264932) (lf 1925283) (lf 1925283))) (node (node (lf 9731956871) (lf 3211625) (lf 135253084520516) (lf 9731956871)) (node (lf 16308936883) (lf 7379409277394614468624) (lf 16308936883) (lf 16308936883)) (node (lf 8707854109071898083468) (lf 139650862661696) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040960235) (lf 1130534360702631992) (lf 16040960235) (lf 16040960235))) (node (node (lf 30238650327059) (lf 963877532305375248) (lf 8560172056890246201400) (lf 30238650327059)) (node (lf 4362543145) (lf 7895981168451274506268) (lf 4362543145) (lf 4362543145)) (node (lf 16443416773) (lf 738675560435449868) (lf 16443416773) (lf 16443416773)) (node (lf 16577880247) (lf 140754334629998) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 1153029266142167052) (lf 7158066364012550996100)) (node (lf 6641602578041397330052) (lf 900814494413422636) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1153027620231151800) (lf 6715425583125804515368) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6510338079) (lf 1130494776001740822) (lf 6510338079) (lf 6510338079))) (node (node (lf 1006739467) (lf 3227973) (lf 7674674279463350894614) (lf 1006739467)) (node (lf 1925291) (lf 954875282128011340) (lf 1925291) (lf 1925291)) (node (lf 13490512009) (lf 7527136372163099492404) (lf 13490512009) (lf 13490512009)) (node (lf 16443580645) (lf 137999849750566) (lf 16443580645) (lf 16443580645))) (node (node (lf 10035244958226898321416) (lf 3277173) (lf 130857453863016) (lf 10035244958226898321416)) (node (lf 134702322573477) (lf 9371720687753653223440) (lf 134702322573477) (lf 134702322573477)) (node (lf 12322920488879407022094) (lf 123159530176596) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1067481769849749676) (lf 1098986071620747332) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1543675913) (lf 878300893853155356) (lf 8707800059272789360708) (lf 1543675913)) (node (lf 516139) (lf 7896071240443822080028) (lf 516139) (lf 516139)) (node (lf 16577650899) (lf 1071941932861472780) (lf 16577650899) (lf 16577650899)) (node (lf 2105591) (lf 7674521149379438624776) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3490077) (lf 140747018207246) (lf 10000375941)) (node (lf 127005875314855) (lf 878301994975412276) (lf 127005875314855) (lf 127005875314855)) (node (lf 55531042086981) (lf 7527172394363048755240) (lf 55531042086981) (lf 55531042086981)) (node (lf 193520556818524) (lf 140754333909014) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 81000834017446539126980612) (lf 3457359) (lf 135250937036836) (lf 81000834017446539126980612)) (node (lf 130304812884133) (lf 1008922877850550356) (lf 130304812884133) (lf 130304812884133)) (node (lf 15772262603) (lf 9371909858729212428340) (lf 15772262603) (lf 15772262603)) (node (lf 7449927751) (lf 1098969578946330662) (lf 7449927751) (lf 7449927751))) (node (node (lf 14161191059) (lf 3441021) (lf 1044925280483147812) (lf 14161191059)) (node (lf 65424767508503) (lf 7822284257551779889168) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709085524113) (lf 1130485978969063432) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577880275) (lf 1130538759688732742) (lf 16577880275) (lf 16577880275))) (node (node (lf 1269907) (lf 1144000075715338268) (lf 1153056758496673872) (lf 1269907)) (node (lf 1400987) (lf 139648446742556) (lf 1400987) (lf 1400987)) (node (lf 15101239497) (lf 137998239137806) (lf 15101239497) (lf 15101239497)) (node (lf 2089211) (lf 6789140484234552836104) (lf 2089211) (lf 2089211)))) (node (node (node (lf 4765048839) (lf 3227943) (lf 114359142055956) (lf 4765048839)) (node (lf 31339370061861) (lf 864791194952532022) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 7527082324569524437036) (lf 1630279) (lf 1630279)) (node (lf 843843) (lf 16845946950) (lf 843843) (lf 843843))) (node (node (lf 112711552966797) (lf 3473755) (lf 15838576688) (lf 112711552966797)) (node (lf 130854635782286) (lf 17046986878) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912724082829) (lf 9371900852629469298742) (lf 114912724082829) (lf 114912724082829)) (node (lf 1908841) (lf 138004547862576) (lf 1908841) (lf 1908841))) (node (node (lf 99516339626117) (lf 774708755769425936) (lf 891813885987192880) (lf 99516339626117)) (node (lf 7010591510958326464662) (lf 7895918118056491204636) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430134419) (lf 1044920334828765192) (lf 14430134419) (lf 14430134419)) (node (lf 1103514964915290292) (lf 1062977065811017832) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10551816850382935736334) (lf 1008895937332641822) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12953559213) (lf 98966650126366) (lf 12953559213) (lf 12953559213)) (node (lf 1827027) (lf 1130538755930636302) (lf 1827027) (lf 1827027)) (node (lf 141304358887647) (lf 8560172030501967134728) (lf 141304358887647) (lf 141304358887647))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 114358605185036) (lf 1204357)) (node (lf 88255274378863047984037892) (lf 954870334661230632) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1564831) (lf 8265105202209998159902) (lf 1564831) (lf 1564831)) (node (lf 761885) (lf 1130531059751780372) (lf 761885) (lf 761885))) (node (node (lf 110510650499207) (lf 3391803) (lf 1153056754470141972) (lf 110510650499207)) (node (lf 128105521160329) (lf 1008913531800387648) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729796874249) (lf 112161729380396) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 1130504672546062372) (lf 1876069) (lf 1876069))) (node (node (lf 711647915559436422) (lf 3342697) (lf 129755660517446) (lf 711647915559436422)) (node (lf 8929043885775664726162) (lf 6346436645261274316816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436399631) (lf 8265105225299742343240) (lf 5436399631) (lf 5436399631)) (node (lf 7315742797) (lf 140749837656120) (lf 7315742797) (lf 7315742797))) (node (node (lf 118208171532435) (lf 10939924496) (lf 1153030368606601272) (lf 118208171532435)) (node (lf 106115288719529) (lf 7379508363183486566428) (lf 106115288719529) (lf 106115288719529)) (node (lf 9003002017000365523092) (lf 137998104920076) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 6124949611188743929864) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 2483101701) (lf 3408145) (lf 8781587004781436207116) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 918841537910636588) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140750441906360) (lf 7822230227550390878248) (lf 140750441906360) (lf 140750441906360)) (node (lf 1040479) (lf 882790749182656534) (lf 1040479) (lf 1040479))) (node (node (lf 13624254603) (lf 3211591) (lf 8560226081394077073430) (lf 13624254603)) (node (lf 59926403964965) (lf 1008918477656555596) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 105565196386356) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676933) (lf 1130511269750145062) (lf 15906676933) (lf 15906676933))) (node (node (lf 79724190736521) (lf 3211639) (lf 135255768875116) (lf 79724190736521)) (node (lf 134702591025317) (lf 7527082309176361648144) (lf 134702591025317) (lf 134702591025317)) (node (lf 6510223437) (lf 139653010145376) (lf 6510223437) (lf 6510223437)) (node (lf 8523735143) (lf 140750642962500) (lf 8523735143) (lf 8523735143))) (node (node (lf 1261038683465875464) (lf 900827138327379996) (lf 1153049061109858372) (lf 1261038683465875464)) (node (lf 1564861) (lf 7527172387765978988572) (lf 1564861) (lf 1564861)) (node (lf 16577650887) (lf 1107970729880502284) (lf 16577650887) (lf 16577650887)) (node (lf 2023609) (lf 9127198728) (lf 2023609) (lf 2023609)))) (node (node (node (lf 13221666949) (lf 3440927) (lf 6124994653782087483412) (lf 13221666949)) (node (lf 8486322021408760414342) (lf 918833290969448500) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115941660810297348) (lf 109962437656616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321425) (lf 11141341222) (lf 15101321425) (lf 15101321425))) (node (node (lf 95118293049483) (lf 3424597) (lf 107763280150566) (lf 95118293049483)) (node (lf 1062944631225090188) (lf 1008923977362178134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679437) (lf 7527136373262611120182) (lf 1679437) (lf 1679437)) (node (lf 6912794663) (lf 140754334040102) (lf 6912794663) (lf 6912794663))) (node (node (lf 1220629) (lf 3359103) (lf 1153022670682914852) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 109960827043856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159329734800) (lf 747682759421771784) (lf 123159329734800) (lf 123159329734800)) (node (lf 2007157) (lf 1044949473161969744) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020038606860) (lf 819744752982736926) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548349) (lf 9371702681051725103134) (lf 1548349) (lf 1548349)) (node (lf 123159665344712) (lf 1130511268139532302) (lf 123159665344712) (lf 123159665344712)) (node (lf 7852630077) (lf 1153012773199069192) (lf 7852630077) (lf 7852630077)))) (node (node (node (lf 13355786375) (lf 3457321) (lf 135249863294996) (lf 13355786375)) (node (lf 57728185999397) (lf 954863187500105782) (lf 57728185999397) (lf 57728185999397)) (node (lf 98531217821732469624815622) (lf 9371756731943835041836) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 106994141370981130044981282) (lf 16846225512) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7527046286980976582794) (lf 3408225) (lf 107764488110136) (lf 7527046286980976582794)) (node (lf 26941055115281) (lf 6198808649475800924176) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912724033677) (lf 139650191573046) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282128667113555558440) (lf 138005219033136) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 810733704834072708) (lf 810727102260609040) (lf 1107986671322202160) (lf 810733704834072708)) (node (lf 9076653869361651826838) (lf 6641584557038233780252) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135158341) (lf 1071941932593037320) (lf 64327135158341) (lf 64327135158341)) (node (lf 65428660084791) (lf 1099005862830047336) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 855771350710796430) (lf 10603749406) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12684992669) (lf 7822239229252087496734) (lf 12684992669) (lf 12684992669)) (node (lf 1728715) (lf 10403086356) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 8560181037701221892104) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 17181016076) (lf 1204359)) (node (lf 95119098552453) (lf 1008913530189774888) (lf 95119098552453) (lf 95119098552453)) (node (lf 35738222010417) (lf 139648580960286) (lf 35738222010417) (lf 35738222010417)) (node (lf 14832804045) (lf 1098963531162615828) (lf 14832804045) (lf 14832804045))) (node (node (lf 110512261111941) (lf 3408193) (lf 108861718052886) (lf 110512261111941)) (node (lf 8560118005452542083208) (lf 918844288233209928) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 114912455614661) (lf 123156845821996) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047258149) (lf 1044925283906158628) (lf 7047258149) (lf 7047258149))) (node (node (lf 44531361898509) (lf 3309933) (lf 17181491270) (lf 44531361898509)) (node (lf 64325255864341) (lf 92368640737296) (lf 64325255864341) (lf 64325255864341)) (node (lf 7449698319) (lf 7896161338824648720460) (lf 7449698319) (lf 7449698319)) (node (lf 7315497005) (lf 936856485035114564) (lf 7315497005) (lf 7315497005))) (node (node (lf 118209782210711) (lf 1143993478645571600) (lf 9076734934150581715000) (lf 118209782210711)) (node (lf 12953526453) (lf 9371756723147742019612) (lf 12953526453) (lf 12953526453)) (node (lf 65426781003799) (lf 1130511268005314572) (lf 65426781003799) (lf 65426781003799)) (node (lf 140204310323383) (lf 81372987424776) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 4630618117) (lf 3522833) (lf 101164599672846) (lf 4630618117)) (node (lf 10847144912192706764834) (lf 1008900880973979692) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 614467) (lf 7379517376979811090472) (lf 614467) (lf 614467)) (node (lf 17114603743) (lf 936833944711200790) (lf 17114603743) (lf 17114603743))) (node (node (lf 24740957888523) (lf 3457353) (lf 91270471270436) (lf 24740957888523)) (node (lf 59926672416781) (lf 13691543628) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638077641) (lf 7896107282434980642868) (lf 15638077641) (lf 15638077641)) (node (lf 15369543845) (lf 936839992360697894) (lf 15369543845) (lf 15369543845))) (node (node (lf 79724123619464) (lf 3309943) (lf 135256305746036) (lf 79724123619464)) (node (lf 9002857885867424759972) (lf 7084369458605781860368) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510223377) (lf 137999849668635) (lf 6510223377) (lf 6510223377)) (node (lf 139654017663206) (lf 1044943975603830854) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 153935386148872) (lf 954870333855924252) (lf 9076734941847163109446) (lf 153935386148872)) (node (lf 2056381) (lf 7822338307344378200092) (lf 2056381) (lf 2056381)) (node (lf 135804116066455) (lf 698140415144149006) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007273) (lf 114358336749576) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1543577607) (lf 3178789) (lf 7674521155976508391444) (lf 1543577607)) (node (lf 22542605918217) (lf 1008905279020367907) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 8265060171711282511912) (lf 112713432342661) (lf 112713432342661)) (node (lf 17248821469) (lf 2056240) (lf 17248821469) (lf 17248821469))) (node (node (lf 95117487743109) (lf 3359063) (lf 129753513033766) (lf 95117487743109)) (node (lf 11476983951) (lf 1144031964036055126) (lf 11476983951) (lf 11476983951)) (node (lf 44535388872717) (lf 105565330604086) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257831) (lf 138001863180336) (lf 15638257831) (lf 15638257831))) (node (node (lf 3557007381) (lf 3506559) (lf 828753594659766310) (lf 3557007381)) (node (lf 101717107957911) (lf 117657408552976) (lf 101717107957911) (lf 101717107957911)) (node (lf 5839167571) (lf 828747552714588168) (lf 5839167571) (lf 5839167571)) (node (lf 7852433461) (lf 1071971070926241872) (lf 7852433461) (lf 7852433461))) (node (node (lf 121508719730829) (lf 900806791725080606) (lf 121508719730829) (lf 121508719730829)) (node (lf 532541) (lf 7527046288075924013086) (lf 532541) (lf 532541)) (node (lf 778315) (lf 1130517865209397262) (lf 778315) (lf 778315)) (node (lf 1711431637323710524) (lf 140746615554056) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 11208417415) (lf 3211569) (lf 7305739396888977145876) (lf 11208417415)) (node (lf 57727649128457) (lf 963870381587324982) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486466154191170060422) (lf 100067101294636) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1876163) (lf 16846274670) (lf 1876163) (lf 1876163))) (node (node (lf 1140973579) (lf 3514795) (lf 129754720993336) (lf 1140973579)) (node (lf 1369129474381414416) (lf 7084252365015470014480) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 121509793800333) (lf 7896125303430559924288) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638257833) (lf 1130512370469748792) (lf 15638257833) (lf 15638257833))) (node (node (lf 7822230220957683957892) (lf 878307490117713936) (lf 140750776483888) (lf 7822230220957683957892)) (node (lf 31339772813353) (lf 7822176177757792567324) (lf 31339772813353) (lf 31339772813353)) (node (lf 12544308438262509879364) (lf 140754333794312) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 65427854778423) (lf 1071986464089030764) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 8191210140077751713934) (lf 774711505823563816) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592287) (lf 9371765731446508404766) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 747682760227078164) (lf 1663131) (lf 1663131)) (node (lf 141304358772929) (lf 8560226073697495678984) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 90119) (lf 3195139) (lf 81373255860236) (lf 90119)) (node (lf 1351843) (lf 878301994170105896) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 105563719991326) (lf 12953575607) (lf 12953575607)) (node (lf 794717) (lf 882790749048438804) (lf 794717) (lf 794717))) (node (node (lf 1140924421) (lf 3391797) (lf 7674737328758622568468) (lf 1140924421)) (node (lf 128104447402149) (lf 13087719478) (lf 128104447402149) (lf 128104447402149)) (node (lf 40136939708425) (lf 9371810775139363586092) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 2097307) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365067) (lf 3309923) (lf 127556503011396) (lf 87420906365067)) (node (lf 92487031301390908245950482) (lf 6346391609265000529936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8707800064226900869260) (lf 117660629778496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 1130531062167699512) (lf 1925227) (lf 1925227))) (node (node (lf 3691241495) (lf 954842291477438480) (lf 140753058463792) (lf 3691241495)) (node (lf 35737953542185) (lf 7084324429206577840156) (lf 35737953542185) (lf 35737953542185)) (node (lf 14295916693) (lf 698140415009931276) (lf 14295916693) (lf 14295916693)) (node (lf 13798732086115580952630) (lf 1130537662861443182) (lf 13798732086115580952630) (lf 13798732086115580952630)))) (node (node (node (lf 1597579) (lf 3326217) (lf 936825693676109836) (lf 1597579)) (node (lf 99517413499013) (lf 810742501865848876) (lf 99517413499013) (lf 99517413499013)) (node (lf 1441187619047669808) (lf 8264916056523206393896) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510338135) (lf 16845553686) (lf 6510338135) (lf 6510338135))) (node (node (lf 900812293645844612) (lf 3547567) (lf 17181098006) (lf 900812293645844612)) (node (lf 11611234443) (lf 13422362691) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 8264961099116549947444) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564517) (lf 1130537657895387172) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361882121) (lf 3482023) (lf 135253889826896) (lf 44531361882121)) (node (lf 101716973740181) (lf 7379472327789397770256) (lf 101716973740181) (lf 101716973740181)) (node (lf 12322848423588385046542) (lf 139651667968076) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 130307833233580) (lf 1130533261996294212) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 963870385950048390) (lf 774708756574732316) (lf 9076689904751377694788) (lf 963870385950048390)) (node (lf 499763) (lf 9371765730346996776988) (lf 499763) (lf 499763)) (node (lf 12618104422856248672278) (lf 1130531059214909452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2023669) (lf 82472499068936) (lf 2023669) (lf 2023669)))) (node (node (node (lf 10000343173) (lf 3391773) (lf 135249460641806) (lf 10000343173)) (node (lf 11342766215) (lf 13087637548) (lf 11342766215) (lf 11342766215)) (node (lf 1728707) (lf 7527136365566029725736) (lf 1728707) (lf 1728707)) (node (lf 1843297) (lf 1130534358420930582) (lf 1843297) (lf 1843297))) (node (node (lf 42333143932933) (lf 3539277) (lf 114360215797796) (lf 42333143932933)) (node (lf 130303739125925) (lf 963886879429279828) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663051) (lf 116560312827956) (lf 1663051) (lf 1663051)) (node (lf 7047274567) (lf 1130533259983028262) (lf 7047274567) (lf 7047274567))) (node (node (lf 1543675923) (lf 3375485) (lf 8560036937906308562980) (lf 1543675923)) (node (lf 1499191) (lf 9371765723749927010320) (lf 1499191) (lf 1499191)) (node (lf 123709085556937) (lf 1130480481410842632) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896691) (lf 1130534361642156102) (lf 16577896691) (lf 16577896691))) (node (node (lf 221195) (lf 10940022812) (lf 1153049061915164752) (lf 221195)) (node (lf 1466539) (lf 117658213859356) (lf 1466539) (lf 1466539)) (node (lf 15101255881) (lf 747682759824424974) (lf 15101255881) (lf 15101255881)) (node (lf 2105529) (lf 135249057988616) (lf 2105529) (lf 2105529)))) (node (node (node (lf 4764852231) (lf 3326245) (lf 101165002326036) (lf 4764852231)) (node (lf 31338833174537) (lf 12080930868) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412634141899923931268) (lf 139649252048936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 827459) (lf 16845930564) (lf 827459) (lf 827459))) (node (node (lf 95118293049477) (lf 3359067) (lf 13288128560) (lf 95118293049477)) (node (lf 104465014505614) (lf 15033983072) (lf 104465014505614) (lf 104465014505614)) (node (lf 100344827939109294114947084) (lf 112162400469046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781927) (lf 127553751547952) (lf 16577781927) (lf 16577781927))) (node (node (lf 99516339626131) (lf 711647910458277904) (lf 1153022670817132582) (lf 99516339626131)) (node (lf 100617327796375) (lf 7084261378811794538524) (lf 100617327796375) (lf 100617327796375)) (node (lf 16309199059) (lf 1130512367248523272) (lf 16309199059) (lf 16309199059)) (node (lf 16443547829) (lf 1130538760359821392) (lf 16443547829) (lf 16443547829))) (node (node (lf 8117414155484147122316) (lf 963859941058854942) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 499757) (lf 7084360459103108497438) (lf 499757) (lf 499757)) (node (lf 1810635) (lf 1130534357884059662) (lf 1810635) (lf 1810635)) (node (lf 1720444884563509310) (lf 1153022668803866632) (lf 1720444884563509310) (lf 1720444884563509310))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3318163) (lf 101164465455116) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 918826693899681832) (lf 1351717) (lf 1351717)) (node (lf 1564855) (lf 7896125284738862252062) (lf 1564855) (lf 1564855)) (node (lf 6241820701) (lf 936833944576983060) (lf 6241820701) (lf 6241820701))) (node (node (lf 4899282953) (lf 3424567) (lf 9076734914359372414996) (lf 4899282953)) (node (lf 101716168319113) (lf 954868685058244672) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 109962706092076) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 90170355744804) (lf 1990851) (lf 1990851))) (node (node (lf 10671497359) (lf 3228009) (lf 17181474884) (lf 10671497359)) (node (lf 12282388627) (lf 7526983229984559317008) (lf 12282388627) (lf 12282388627)) (node (lf 5436432455) (lf 7896125307828606435400) (lf 5436432455) (lf 5436432455)) (node (lf 16040943819) (lf 1098979474550980664) (lf 16040943819) (lf 16040943819))) (node (node (lf 47830836371475) (lf 1008885487811190800) (lf 9076680890955053170744) (lf 47830836371475)) (node (lf 106115288719541) (lf 94568469331996) (lf 106115288719541) (lf 106115288719541)) (node (lf 14295802005) (lf 747682759690207244) (lf 14295802005) (lf 14295802005)) (node (lf 17114783975) (lf 1130538762775740532) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1089541) (lf 3293453) (lf 7674737324360576057356) (lf 1089541)) (node (lf 8412526040113757855906) (lf 900827139401121836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1153027620231151800) (lf 7084360464600666636328) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 778327) (lf 85222217875478) (lf 778327) (lf 778327))) (node (node (lf 5033271307) (lf 3293509) (lf 1153022669743390742) (lf 5033271307)) (node (lf 1417261) (lf 954875284275494988) (lf 1417261) (lf 1417261)) (node (lf 128106595147913) (lf 7822284277342989189172) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638241477) (lf 828753601303609382) (lf 15638241477) (lf 15638241477))) (node (node (lf 10035389073414974177288) (lf 3309941) (lf 135255500439656) (lf 10035389073414974177288)) (node (lf 103916265447589) (lf 6715425569931664982032) (lf 103916265447589) (lf 103916265447589)) (node (lf 12322920488879004368910) (lf 139652204838996) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 130307430383788) (lf 1130537660042870852) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 3825393685) (lf 878301993364799516) (lf 8781587035567761784900) (lf 3825393685)) (node (lf 516123) (lf 8265006121918684200988) (lf 516123) (lf 516123)) (node (lf 14430134423) (lf 1130534357749841932) (lf 14430134423) (lf 14430134423)) (node (lf 17249001657) (lf 8559964864919107715080) (lf 17249001657) (lf 17249001657)))) (node (node (node (lf 11074117765) (lf 3522845) (lf 1153022669206519822) (lf 11074117765)) (node (lf 12282290311) (lf 864790095440904244) (lf 12282290311) (lf 12282290311)) (node (lf 46734412128261) (lf 7822320299542938452008) (lf 46734412128261) (lf 46734412128261)) (node (lf 1585320401457348688) (lf 11006148635) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 86321394720907) (lf 3342675) (lf 17181212708) (lf 86321394720907)) (node (lf 130303739076749) (lf 14227767363) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 123157382692916) (lf 13758980235) (lf 13758980235)) (node (lf 7449927719) (lf 1130537658029604902) (lf 7449927719) (lf 7449927719))) (node (node (lf 12013723795) (lf 3473789) (lf 140748494602276) (lf 12013723795)) (node (lf 65424633258007) (lf 105562780467216) (lf 65424633258007) (lf 65424633258007)) (node (lf 123159329734856) (lf 10402988040) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577880243) (lf 140750777180230) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269899) (lf 756694358199435294) (lf 1153052362060709992) (lf 1269899)) (node (lf 2056363) (lf 6346436652957855711262) (lf 2056363) (lf 2056363)) (node (lf 1843413) (lf 828747553117241358) (lf 1843413) (lf 1843413)) (node (lf 2056435) (lf 7305649318299359805448) (lf 2056435) (lf 2056435)))) (node (node (node (lf 9597689991) (lf 3260711) (lf 127553281785876) (lf 9597689991)) (node (lf 26940786647049) (lf 864791188510081078) (lf 26940786647049) (lf 26940786647049)) (node (lf 5839069255) (lf 7822230229749414133804) (lf 5839069255) (lf 5839069255)) (node (lf 942187) (lf 13959913552) (lf 942187) (lf 942187))) (node (node (lf 6346382602072256233604) (lf 3539291) (lf 16375513136) (lf 6346382602072256233604)) (node (lf 130854635749518) (lf 17046683715) (lf 130854635749518) (lf 130854635749518)) (node (lf 112713566560397) (lf 117659958689846) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621353597059760200) (lf 130852286480432) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 117108525670533) (lf 774698305241579536) (lf 936849882931986480) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 86871887822876) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309182611) (lf 1130531058946473992) (lf 16309182611) (lf 16309182611)) (node (lf 2023543) (lf 1130533264412213352) (lf 2023543) (lf 2023543))) (node (node (lf 10551960965571011592206) (lf 1008893184392585246) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953559197) (lf 7084369466302363254814) (lf 12953559197) (lf 12953559197)) (node (lf 1827019) (lf 698140415546802196) (lf 1827019) (lf 1827019)) (node (lf 140204310388959) (lf 9076680864566774104072) (lf 140204310388959) (lf 140204310388959))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 127552744914956) (lf 1335429)) (node (lf 88255274414891845003001860) (lf 963862690173468712) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2089151) (lf 117658348077086) (lf 2089151) (lf 2089151)) (node (lf 15101305045) (lf 1130533258775068692) (lf 15101305045) (lf 15101305045))) (node (node (lf 110512261111943) (lf 3506491) (lf 10066722838) (lf 110512261111943)) (node (lf 828755251310133384) (lf 12886237248) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12101424440460528091144) (lf 116559775957036) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7315726437) (lf 882795697320525860) (lf 7315726437) (lf 7315726437))) (node (node (lf 1187857) (lf 3178861) (lf 130855172161606) (lf 1187857)) (node (lf 1482805) (lf 6715371526736136437776) (lf 1482805) (lf 1482805)) (node (lf 7449747471) (lf 117661166649416) (lf 7449747471) (lf 7449747471)) (node (lf 7315742765) (lf 140754334187576) (lf 7315742765) (lf 7315742765))) (node (node (lf 118209782145171) (lf 9664225296) (lf 8560226100085774745656) (lf 118209782145171)) (node (lf 12953526455) (lf 7527082315773431414812) (lf 12953526455) (lf 12953526455)) (node (lf 1761367) (lf 828747552983023628) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 6789032397843495747592) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630585349) (lf 3440913) (lf 1153035863212032012) (lf 4630585349)) (node (lf 1368103) (lf 954857689941966892) (lf 1368103) (lf 1368103)) (node (lf 1597507) (lf 7896017203845363302440) (lf 1597507) (lf 1597507)) (node (lf 778271) (lf 1130511268676403222) (lf 778271) (lf 778271))) (node (node (lf 7453250302387237781643) (lf 3293511) (lf 9002947939163911618582) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 1008918473160097859) (lf 59926403964941) (lf 59926403964941)) (node (lf 15638012101) (lf 9371810779537410097204) (lf 15638012101) (lf 15638012101)) (node (lf 15906676901) (lf 891803996086911014) (lf 15906676901) (lf 15906676901))) (node (node (lf 114908697059469) (lf 3228023) (lf 17181802604) (lf 114908697059469)) (node (lf 103915996881045) (lf 7822230214356251344912) (lf 103915996881045) (lf 103915996881045)) (node (lf 5436448785) (lf 137998641618964) (lf 5436448785) (lf 5436448785)) (node (lf 1648386740300103782) (lf 140754334285892) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 153933104447496) (lf 918820090991370268) (lf 1153051260133146692) (lf 153933104447496)) (node (lf 1548467) (lf 7822320292945868685340) (lf 1548467) (lf 1548467)) (node (lf 14430036119) (lf 1130538755796418572) (lf 14430036119) (lf 14430036119)) (node (lf 17248985321) (lf 101164197019656) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13221798021) (lf 3473695) (lf 675621311187435540) (lf 13221798021)) (node (lf 1384489) (lf 954862087988478004) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 9371846801737359360040) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 17248821471) (lf 16845684774) (lf 17248821471) (lf 17248821471))) (node (node (lf 112710479093899) (lf 3473749) (lf 108862791794726) (lf 112710479093899)) (node (lf 1062952877763674252) (lf 14362001443) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 42336231399437) (lf 7822284278442500816950) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040927463) (lf 101165472088112) (lf 16040927463) (lf 16040927463))) (node (node (lf 1946329107) (lf 3383707) (lf 8560181053094384680996) (lf 1946329107)) (node (lf 93696104703966975552176150) (lf 112159850332176) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 123159329702032) (lf 1130494775062216712) (lf 123159329702032) (lf 123159329702032)) (node (lf 7852679253) (lf 1130531063778312272) (lf 7852679253) (lf 7852679253))) (node (node (lf 85837127663780156267462668) (lf 819741998096760862) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575925) (lf 6641602572536254922782) (lf 4362575925) (lf 4362575925)) (node (lf 778333) (lf 891797947900542990) (lf 778333) (lf 778333)) (node (lf 208914994790460) (lf 828737101985349640) (lf 208914994790460) (lf 208914994790460)))) (node (node (node (lf 10134610055) (lf 3391789) (lf 17181081620) (lf 10134610055)) (node (lf 57727112224777) (lf 954863182198366262) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575462789314) (lf 7084369473998944649260) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1892581) (lf 15838961772) (lf 1892581) (lf 1892581))) (node (node (lf 7527046286980775231620) (lf 3440993) (lf 108863999754296) (lf 7527046286980775231620)) (node (lf 35737416605713) (lf 6346382602065745772560) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960662733) (lf 7527172407557188288576) (lf 130306960662733) (lf 130306960662733)) (node (lf 1621353597059530792) (lf 882806692436803640) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 954848892909928580) (lf 819744752043212816) (lf 140749836845104) (lf 954848892909928580)) (node (lf 9076653868811560468630) (lf 6715371533333206204444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 46734814781461) (lf 1130534357481406472) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975162455) (lf 1130537662458789992) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 999886538786652302) (lf 13087522846) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 864795044384964764) (lf 7896026205547059920926) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 2056403) (lf 16845537300) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 8707754990291166740488) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3178761) (lf 6789140486433576091660) (lf 1335431)) (node (lf 125905692598437) (lf 11274616867) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238779568176) (lf 7379472340983537303592) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832803997) (lf 1130537656821645332) (lf 14832803997) (lf 14832803997))) (node (node (lf 110512261177481) (lf 3440961) (lf 114359276273686) (lf 110512261177481)) (node (lf 1044936279962468488) (lf 954873083104755784) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 13490512069) (lf 139649520484396) (lf 13490512069) (lf 13490512069)) (node (lf 7852630117) (lf 1130531060825522212) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854089) (lf 3342701) (lf 127557308317776) (lf 26939175854089)) (node (lf 64324987297813) (lf 9371702673355143708688) (lf 64324987297813) (lf 64324987297813)) (node (lf 7449862215) (lf 8265096220299510841420) (lf 7449862215) (lf 7449862215)) (node (lf 13429720636300764741676) (lf 1130517868833275972) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 118209782145159) (lf 711654507528044572) (lf 1153049060304551992) (lf 118209782145159)) (node (lf 12416622761) (lf 7084369465202851627036) (lf 12416622761) (lf 12416622761)) (node (lf 52232641372183) (lf 891797947766325260) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310192311) (lf 666607514862911496) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 2483200005) (lf 3408153) (lf 107761669537806) (lf 2483200005)) (node (lf 10847144904496058220550) (lf 1008913530458210348) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 680003) (lf 7527091329569755938856) (lf 680003) (lf 680003)) (node (lf 15101321375) (lf 1044920335768289302) (lf 15101321375) (lf 15101321375))) (node (node (lf 42333143932939) (lf 3375437) (lf 11006246948) (lf 42333143932939)) (node (lf 59926403915789) (lf 13690830915) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399305) (lf 109963242962996) (lf 14027399305) (lf 14027399305)) (node (lf 9003074085041038983332) (lf 1130517866820010022) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 936828446616682632) (lf 3342711) (lf 17181868148) (lf 936828446616682632)) (node (lf 9002857885867424759956) (lf 7379517363785671557136) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53331750395977) (lf 138004279394331) (lf 53331750395977) (lf 53331750395977)) (node (lf 1990771) (lf 1130531063107223622) (lf 1990771) (lf 1990771))) (node (node (lf 1269787) (lf 963856087936163868) (lf 1153035867104346182) (lf 1269787)) (node (lf 1564851) (lf 112160655638556) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 1130485979371716622) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16443580601) (lf 127552476479496) (lf 16443580601) (lf 16443580601)))) (node (node (node (lf 2617319431) (lf 3195173) (lf 9002686729286012026900) (lf 2617319431)) (node (lf 57727112241189) (lf 1008905283517022260) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 112161460944936) (lf 125908377247941) (lf 125908377247941)) (node (lf 141302345474257) (lf 12349300792) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 112709673787525) (lf 3408215) (lf 135251071254566) (lf 112709673787525)) (node (lf 16040419495) (lf 1144031961552699459) (lf 16040419495) (lf 16040419495)) (node (lf 59928820162573) (lf 7896107283534492270646) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577847527) (lf 108862053597232) (lf 16577847527) (lf 16577847527))) (node (node (lf 5704491029) (lf 3539327) (lf 1044926379994775590) (lf 5704491029)) (node (lf 105015777091751) (lf 123154966773776) (lf 105015777091751) (lf 105015777091751)) (node (lf 7718232147) (lf 1130504670667014152) (lf 7718232147) (lf 7718232147)) (node (lf 13724904574675183108148) (lf 1130534362313244752) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 846763051944411276) (lf 918823944785068062) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094074925) (lf 7895981169550786134046) (lf 4094074925) (lf 4094074925)) (node (lf 680011) (lf 1044920335231418382) (lf 680011) (lf 680011)) (node (lf 2089087) (lf 7231952413996934955016) (lf 2089087) (lf 2089087)))) (node (node (node (lf 13355901063) (lf 3244337) (lf 7674674278363839266836) (lf 13355901063)) (node (lf 57728185999369) (lf 963877534855512118) (lf 57728185999369) (lf 57728185999369)) (node (lf 1035945575395639430) (lf 9371765739143089799212) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876131) (lf 16846323828) (lf 1876131) (lf 1876131))) (node (node (lf 2080514063) (lf 3539297) (lf 135252279214136) (lf 2080514063)) (node (lf 11215908654132547092496) (lf 7379400270195359711248) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 130305886822541) (lf 112163071557696) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638241481) (lf 936849882931986459) (lf 15638241481) (lf 15638241481))) (node (node (lf 954862087519248516) (lf 900809545336029200) (lf 1044949469739221040) (lf 954862087519248516)) (node (lf 3825655861) (lf 7895963154052764991516) (lf 3825655861) (lf 3825655861)) (node (lf 12544200348022960848916) (lf 698136016963354636) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 13798732086116386390102) (lf 1130534364192292972) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 303139) (lf 878296496611885096) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 7527136360068471586846) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 1130494775867523092) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17248821441) (lf 9076734907762302648328) (lf 17248821441) (lf 17248821441)))))))
set_option maxRecDepth 524288 in
private def p41362 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4d7603880a686eb1b9403a847c86e70dcc1df8374a6b7011409a9328a59307fc964535184024d429acc201069609a412092f10ded20ce49c8832a6af16dc23e5355802a00440d053538022068a9a8c6c900d2090223bc44308ed4d3e14a84c301510d1603d847a86830d141db8340a69b070c31584050fce47ac0f852538102494a9a5c6750efe240c4a2893483530f741f38c68834b06a400e81a4a53b1e4c94e5349a27e433c18f9076a68f3e747e2831f1f614d16103804f04594d0e1fe862d25714d060a481748e5f008c06b92008e571cbc33c872aa67f151c30c850c8587184406292bd0e3a0b0c4a78879924e21e299ec1e10292480299dc6c70de94ce635e8234a66f02cc0775335881e0db2999c69100594cc60a481a2a65f226448a532d8a6e349210ac1ff00760afc10a532b829205ea994c0b301e5483e0e5920f0bfd4c7e0b4931ea64f10249315325874202aa991c35512b6223e4a0888ea643110435c846b0c3e164c0f1531f8c3e078a0f2c1c903c94c761d0842aa63702cc0785319839e072407853178ace1d4a495c94512554c560598114a627082c153802ca6230e6c0ba530f86960902986c40908554c2e00f8692a61310ec0368474a60f218c496c92512594c1618483d2a6070eec1e682d0a60301540bb52ff84121b8c34952fda3ee207a97dc1510b5e15c297cc09110bf217c97bc94510414bd6487887f927221fa979c6f3047e4bc68fb890aa5df250c43d52ed803a4bae0118114a5d312542448d66a5cf0a9417352e59e220c6470f52e38afa4b864a688d59282235296fc44109724b76025846892931a4c3e7874d0bfd20564a4881525b723d432644538872114a96cc94311654b5e96b92d921b6096486452d984e2099485e52d7a17e43ac12f90d0a5ab0d2c61e52d383fe0852968c07101454b3e14c82a1048e028a965c7cf25954b3621c869b091e114a965c7490bfd4b2618c869d007e085a963c14902ed4b16264860509c903e632284190fe903d607a801301f14ae695c864ca5871f34320879f0fe54b060e18401030e07c295fc40d0f9a1e243fd87f2a57b0f9c38e87daa577193c95cc425256f23ec47e88a283f3072c0fc52b58c7a1f343fe840d0fe910d62d3817f902e21520bcc179002a05fa219c20700921aec19a828f046502ae21a83b5086502a605580110151202602a8464900f003c40488068e1f1c3c26952b3816a13b4079447f80fe11fa958c7cd0f121fcc2f68752a55f193c956c7e92557255447952a991ee21064a0884088ff110c2de86e508fd4a9e20b87f6a54b1abc23152a38d620a1c38252a184120d841458254a53f1a7410a527b888649ea94ec4130fe14a6e36186f6a5330c441e9529786120dba94ac05502f54a4e4a1890aa52305240d347f78f9a1fda23cc44308f14a3e2529274a51b1104103805700594a2e94386f49243250c490480f901e24ba944cde71bca17fa943d28112194a1635e805708cd4a0e47888aea503251442f44798b6e129423c527f894e49f636d9274a4f716dc252847c90cf0524029833902f5204e4098866816f073c05b5279818603145c75277888611e293ac44308f549ce37092718dd20ba2934c44324d11d2e9218dca865b0cb435d874b0ed9499e10e802c903b216c327881d11fd21469338850a4df1cc4176526d8a4e206442b526b8e1a1cf2934c6e908f5476e30d91da91932324933c95711e549960b781690059498e15282eca4c3110c23f5251a4a2193a92fc4430dd211fa927c1c9249d49761f784308acb15942ca525b915a20b649c882ca49b0724926525992ae232248dc9391235495e30c8504a4ab251445552538dd20952004c00900021a8438f8453123624e445648dd92ae237291dd23b11b9233641d88f4903320644664877929621da928d1f111e9239647e88e4902f205c470524f8c4249361f781e4a49722bc4788864a4930fb490f51dd8c4247723f8c7cd0fe1491e37a92459156251448652438396073c08a5241a46648fe3868726a47b22244a0894ca477255c4425239854a0ba291bc2a50e46087c16952358d061a2439e52338cee19e439e5231a3b22542917c0b90e26487a916c0891f6948ae1f6842aa45304440a481130059489e1bb9225878e0bc2911c0e903c94886105820d07a5487e15282d6a43b21a44a188a8a4372d5417b8c8ea433133c2ff521785f22d5290ac077022947fe1fd91fea427480c2114847913a20ee4a588468843480c210481b903620ea908c21b07e20b420fdc11303f5483e0a881f8910f252c4434981888a111c2ff497f930225fc016520d8aba1602905c55d0b4d48261849207854a0fc41e95205838218540e95203a3e22272900c1e503c20fcc0bd51ff86060d528fec6150fb147ee35c8468a3f321748fbc94310d1229640e88a4920318d43f44805900a240433a51f5829200b28f9c1cb03f547c64a58948a3df226c8f6c95710a147ae4ae885991fa21624aac95712a947a605c82d6a3cf10ac8f2c3b706dd0e6e1cd91e387d610aa8f0c3f105a5477e4aa8957113547760e480ed23b70fd40f251d99036213241ac847129620d2214c6290c9d078e0e481e2884f10a41d28426a3af070430483db03a547560e1862d07fa07c2329c4cd0a05194632985d70ca1474e1c183fb084d474638883cd0bfd) (q (ReplayFast.packedGroup 6 0x19140fe53ff899e02da74dce991d3617fa913c40f244d4ff64068870a7f71aac38252f1a5e24fd29fcd3f50d360104486925508a94fde03286c9047d4fd634d86f2a7e71b8423e53f192161bc29b4d369254147968f2842ca7db137496653e18a2a43129eac6b508cd4f4638087b10f7a1d4c34953c7881e0dba9dfc6d70e0a1fe491953a9819e00b29d1c63f23e54e4e3ff80aaa71f186c1f981e4a6c3137401e869b248e4b329afc61b03c1451e9af914d04c2451a9afc26904f6450a9acc69b26754cf634b86f0a58b1ba423e529f8db611f2911c6090c9948064c093c6a3ff1b249ac51d183924cf24abc1c92401252e36493e0928b1a5c9c949438d924f524a0c6c927a10b0e1f382c292771f448e8492788824fb2492c05b277d242602f93a8920f11049b0490580da4e3a47ec43b26bd23ee03693a291e307fc94f48ef8a6a4b120e9c1c103a507b60e181ec83e7070c0f948ed8c42488a109c1ff042508660ff8218842f07fc10b41d5838207520ebc1c103ad114621c845088af10e422b48a786f647fa0f8c1c303e107be0e181ee84870804121423b840208ea23ac43b08e908f6100823c83f710540fd485b914e216a427c8a7109d20f6453883c91b323f447d489991fa2362421c8fd1085204644c88109103226444048279132209a406c8f1101922de47888b6905f23c441748c5924e231245ec927117921d649388749073249c41c48bb928222ea444c9411111220e4a588829017252c40540b1929602c2460c94b118122564ab8894911b255c44648eb924a24ea183c945060d20ae4a2882a9007250c4014675921219d2474c9070ce9239e48286748bc323bc2f048cf91d6178244bc8ed0bc1225647385e0910723a42f04563919e158a1d9c8970765202e44a83b2860f220c183400f9016003a401c803001d2036406800e90232044007539783924e5a9f7c6e108ed4a8603692a0868b110c1a25339840e4ce298bc7cf262d08563518214a5f7111c97d470f888a1c3a964c275259120262208808a4571024915447980fe11e2952c441254949ee03f927aa5471b7495151db8392476a0a9c1cd02a51d4e3e787528fe71f343f947f58f9a1fd2269c44509a5077e0e481de83c307240f041e78392079a11ac207046908ce1038232845f081c1174231840e08c2232c44108c911ae220846a8e231f44388447d888611f218ac20d062915c62238570845b081c11641f7839607da0fec1cb03f907d60e581f4a3fb0fa48fe44678882119a231c44108c54ece37293b2905301f441452c388264b0a07cc7cd01f14a162209284a7db13d423353eb878e0f041b742db820e00b2120c6c904024f3c12042d585aa0ee416d53e98dd24f9e2569274a7cb128c93a53e3804603ba9f0c26525e54f7e03a938b8dc249d21bac4ad088616d41ba52938e1a1c92434c6c710d24a4c99d52098d6a4e2a426c40f24110b8e42683b311fa225a12ac28900e6082437182df05c609529eec6e30e794f6e18b817aa7b301cc144937890e72264439539384f61bca459c269272521a6100843b10d222cc1208475068e165c0d353d7899e142212ac25506b70d6c1e953d584ca1bda979c20125e54d9602584b926b922be9b288aea7a7190495352af8c564aba9e8c269261e4f3e97886f4a79b1eb4055472f8c421cba9bcc20926f14f2e3a087851276249448886f091a7252c46953c9908e107a92fc07f24bd4f1e96585ff02a215c29e2c08124bd115621c8454a7870804120539384021b249c953c182320242929c20924a508fe100823e91c31784470894111d5494e1b09252a77f1b249d453bd8d361b0c37953bb824a02429dcc69926754de63739378a76f491499d532f904e4cbc37953b5a65e209a255c07f0955161e2c385fea767110c03f85bd08f911ee36d844300ea11ea9d8c6d70e0924664a2891892731a942bd875e9063250c41849239272248a9d7c2bd0d4213849ab52efa5de0bea9d6c047014d4dce3579372926321cc3af889912614eae31e8662a6e7163c9b9489392ae224c1d953a98402098c11f53a781da05da9d2c6ab26f54e8e1a492a0a743011c051539f8e06028a9cec4430db612bc23d539b8412494a9ccc79906e511a62208468a72f187c0f052efa5de21a29cac3b905cd4e4e1a48240a7171104028938aa70b22dc9c2878486630cc419383d2a61f080498753578e121c7a255c6db088612ac9ab53918d0a1a1c016435d86ba0f4a9c7c43b06a24d7c9509369a6d222da9c6c4430d560144250938b89fe119a27ec4fd09de17fa9c4c70d0e7a4e1e3c48692920725144818674a70b23c449e538384120952407c80f115d4e063c2937f925224ce4a18932a6fb080402f930f8da64c3a9bdc70d0e514de61b18254a6ef10e401b8454a6eb0abc394537388824dca97bc83b10a522ae15683d28f0f4bdc45547838f0e19ac3c1537380aa4dca950c2010daa0902414c6dd254102c641480b0a6e712dc2345371809a4b1a9b7c90b0de54db620c864503f1245648a8872a6d7163c0bb536991e221c29b3c8b726cb4d9437745b38bde140a2d7c5b30b5e17fa9b2c8f112254b7622184a325b94d8e0409268a6c31d1c35c8692a5bf1ae42c692dea3f711048fd535186a24d4248ac899122a1bc2810c035006240829afc6d10b4211d2412c8f11049) (ReplayFast.packedGroup 6 0x1c4c16b41d78ffe075cab2c3ed247555860ae81d2a47b48f41915559878e0b4aaa6c7312a5f03ec99341d78ffe075a44bc17103c5075e0eb888587d648ea0ebd52f0a961534aa6889703ae339c6888cc31a4e0c0c3ff95612aca556444288dd0b9e3484ab395698b92348aab3c63508de1dec2ae85a2aacb1d74aafc5cf1a4155661ef955f06462efc0aa95578c365042463c3ef0ffe48ea2bcc77b0fcd075e26488972a9a14c4308871d07ce556466886352aae2e6c0e080c909ce22fc46388c5112a213c4a781d70fba15e4ab1c5cf198d555eaa6871d0c221324aab55598992153429895592ac61324ab283e70e3a184406484e7118e213c0ae81d6aacb173c5e155598e3a1844aabc5310c360fbc0f280b92aad48ee2048430912f5574206863d0ffa1fcc3b7954d0a9654bc2a685310f22173c91d84c9112e55645e148978992182cab18cbf1736332c22581c10e3a18bc2ae889709c5558e30583df0e3a1d743ee894f12a223148ec84e32ac6112c5dd556387be182c064816503ad48ee6738d11177e330c691830308de18bcab08d210eba1574aaf923b0b4555861bc80aaaabf0f940ae8322aabb1ff4aadc40d24b9556638e86110192555e27388c5129e4af2aa6d54d0ffe4c92aaac10f05d9554e91993b0aaa308dc174554d8a9a152c64a952f2a9a2f8c205954f8c7e043c8f9554d881231cc1f18611191e31f46398c2906fa023c0c387ff08620fbc5c7815d03a6552ea9f81b4aa93012405348e591ca2572aa3c6bb045d551626985feaa87253c46284e6aa8303840f2553f907620faa9ec2d12a770aa4392553980aa4f52a9bc6890e4954d6203838f23c554ce1cb80aaaa63014c116552f872e4e4aa96c1810ede0dc2a95c24505cd54a6358822eaa4f186c92655258c360792a91c07f24ed548641c8856aa3f1aa4a43551d8d62546e0248230aa3309b4a435405895e5012a8bc04d02fa0724a8ac1db0bfd47d603b91f4aa271b5411f5511a90e049497c550f82960c52a86c23501da05e2a85c035024a4be4a6a55098c8607e2a83c6c9289d5416048882512264ceaa81c63d0fe5540603d938aa9ff1ac43824cdf8af6337aa7ec82512265232a7dc6c90de953e602d94f7903e47dc28654f5869208eaa79c4950ded52fe35e94bea9e316dc93054ef904a0242a52c05329494f6e35493daa9db190c8f954eb850e08caa74c14301e9539e35e805728cd539603e83612705538e0298337045a0fd49a054e180a61aec19c8232a9bf237c2d154dd80a21192a0cc49f2831536e01b94d98122209448993f4a9af1a7499d54d58d3a521aa69c6bd00ae11aaa68c0b50e1d533e0489421904a5082a66c89d0845532e363848d006a532634e94baa9870204a6154c78bfe53160a68570a98749842e59274a5171a74361928b290d4cbe99793c18062016c9e052538506494aa60c5b7093e4b12a5fc05708d152f69228452a9774cbc04845ab8b6216ac2ff525f8b6e497aa5cc49d124d52de34d94aca96b163c40454b38d7a12c449354b18d52114c96984d5055e4ca2a57c6af0966249a2c9c0550b25249e0288926a95b1154229860b0aba52ae2738897918a225aa54c2b905f5529e3539486a94b0a4435894a3866608caa4fc31b293d52863548452a9231b6ca48549f8d4e085aa4ec4b30e09526e2668710a9330c241b854978d9e08faa4ac09129274bf411f5491894e0d12a36c32f28d9523e03980a6a91b1224379548b89ba3132923d24708a5522603781350145521e01d82b925a552160208319042d520e261804905264d72a40c5b7280d51fe46a88cea8fb012435d8232a8e7010c2429473042d515ea2b890ca8f70c242078370a5eb0bec97a86f6a8f319dc93a547787e2487aa3ac6b1046151ce940890d267551c637493e4a8df22c44098216a8db0b2c116546b8d925142a34d28b11e1519e9c18233109a08c2a32c6bd0465518e0c18802a8c31af4118545f809208b2a2ed2c928b71a749455459a50224343785457a502085aa2ac04b09760292a29c3f30c42078aa28c0430d3a1bcc48692552502114c96984d5055e4d6aa27c69d0de94f6e0218455042e15cc9ed52f18d924bc2286c6c904d608fa283c5070bce1432a26c6d500da512e8fb823ea8931a6c9db93ec85b7052416d9330a85b10441b8458b921a495429b92cc8b0f162c2c350398d3650b237cc6f92071511e26a8724a88b193444188f4a52b052494a54438ba205daa20c311262d50fe1568692a87b1a04392543b881610c292dc6a1015a00f415e80cd24b6114aa1cc4db259950de2b98176a7c3104c1e946f98df24f82a1ad2350f414d9e34b9366a86720ec8eb543187720792a17c6970ddd50b645793ec916701a4459542b921a1bbaa14c6e124c14bc697893f6a84f495448686f6a84b1064a11c64523e51be625686f8a843244c37b541f82d6054aa0ec6990de94fb601e93ec99bf1a9422a4c0997e230240c38cde97e3062c0c48bf0a837491422854198b1e11a2a0bc28d014d505602586af08cd504e2f78662a7c34f84863541187de078a8a8c40b03e9451e1858152a28b451c8a8914504ca452aa07c5f50a091be681c90c7280e4f8237bc6f90cca1bdaa06c63f03ed502e48586eea8131a6412045938b2647eaa03c07524ed501603a929ea8070a3436e8704a803))) (q (ReplayFast.packedGroup 6 0x57a67508d8d1d46049417d887d12324ebc74b80551bf23df60e681cb036606b47498e2906c206827b6c62d2bd13d060d981b11bf238a402a84ab1d2e121c74c4f25a76a0242775c31b18e536a608d82fa9ae313846104a3382ae20324dcc5b506e1135e1dd83cd05ae07341e181cf09ae28cc103820f251a25c44dc802d1ae2588c1744d7188860f341e18da91efa3c947a082e90d9a00f412b8285050e35c47b68125090e0184a6c4a3389ae0eec1e682d7039a0f0c0e78a331d420ba410496349d433a84b108da89d430ae415e8ea09467135c1dd83cd05ae17f40e683c30bd6073c7758d931466142c220802d293b082417444d787760f3416b85fd039a17ac0e784d71dd6364c4dc8e8f057e28cc284850b088200b410486871d56527412b9625042a3b7cb15d44d10b952761048eab0d0e19fc4fe825f293a3b9a519ce8f057e07340e78a3309be13847718edb088200b4104867f1d56119c25a84b31ab20a6c12e89fc9373364c77583bb079a0b5c2fe81cd039217ac0e78207251a25c4016850b1db6095c22184e10d4200f476f8a35137203044c19637153a114c04f88b11ab2209cb155637890a121c77382931ab125c60e681cf2c71135e26b83bb079a0b5c4b885fd039a17ac0e7963705760af46c68207251a00b4285867d0462095cb2096311581590615e84431b3e073c0e682bb1b1a4a346cd8d8f2c7e01b436a96271a8a00dc243963cac7f0f341e182e6ac7b490c08b9494ac774bf404856398462081c33e802cac6f0eec1e682d7039a073c5219635948e00b2b19c3fd084528ce0e681cf146628d40165631ac62137c26d8d9aac63368c2708f1c9aab58c412c826f1aa958c674582631aa558beb17827104ca3a2ab17ce9d04b23b02334c6690de1589e09c924289af07340e78da909ae00b41038ea10572589ab16c7b70fe5589e1dd83cd05ae290ab12d2751d8b128c250829a89af0eec1e682d712e23b146d487310882110c7928f41007a1b5403684d71d420ae4354825925a63d66a25885c89af3b142218f4100da1b542208f25007a19f4118825709ae3db41498d71024a121ca4a44d784ae3b142218f4100da1b542208f25007a0f340df83c3090a1a6c7ac9283116e115422993ed08ea182c26b855d0c5e220c465852b01f60b9a7acc06d0daa21c411f49718bfa07342f581cf041200b422084430cfa142cb138da91e4a3d0401e89711d4208c412b8285050e35c47b68125092626a603086c729b125c62208f25007a19f437181c9057228d44d484dd01863d644b88f6d2c4a095c1378705098235c2b12c4411e4a1aa415c803d08863d044ff828d1ae2121cb12497192e2110c7a084411e4a121413888f1145e27fc432809f104a35c4b15c0610121589eb139622ac5309c4a3456278576291ab12c0612a21588e33e84430882588c15e8a46ac4707340e48d9b1b3e3634350823104ae0a0c14282871b2e35146d2803709261b1c379890d24aa11542b981b302ee360ab10c2bb1b19587610481cd039e587412b827d1a8a0124016867d046158760e781cd251a366c36182092c3a00b4221867d1b3e08c42428523050a1bcc6bf8d45122600dc03088250122587e08b9242ac3b073c0e6928d1b3601240298d451b06124c9fc857b1b621aec0d98d970506585ab0dc18903dd539e374808129cd58660b883a2ac2f0cd4117561581920752b09c60724261f6ab08c3fb06a6108cb07c88f113d5836105820905cd582e3049560ac1306540cd802cac0f11042228502ac0b1814ad8560385ea022409956018822190c0ce81f8abff149cafec81911c557ee208819903e957e630495e52bef233432655f58a7a18a430495f3abca233432755f181fe14f40f988510ca157be3288131107b20f447f55ed8d72164c23495eb81d2079aaf4c1f32bcf214432655e587ca03040ea51b98aae141a7fed1ab1ffa121c8dc55e3890612447f052e18c1a1d743ee92e1241957860498142ab0b0ee41da82472b09577e20b82ef8f2219043f942eb85de0f0417552bd8c0a494495e55dd8aba2252aedc24506e5576630594aaabaf0914aead3eb05d1574e31e87f90feb105c3fa51dfa3be1f9aaa8c2a32aa1574607181e0ab9f15b40a955afab5e2532ae6c4050c721fa2ae5c6b7046155ee0aa957aab931d342b853ab8ffa4eaa937c0fb24dd571e1ce842e874f0e9c1a955c58d6e08baae1c7930fe557061f7956eab7f091417455bd8ff602aaaddc3b9076a0edc12282e90fd60dbaadcc3ef085d56de071924eab6b184495e55b382aa15faad8c4c909cd56be46a8580ab5b093c99a55ab901a23a2ad4c3ff0fcd569e29a8648ab4b0f8c3ae87d891cb23942d355a3872a10aaacfc0dd2b3d56861728372ab3f0344016559d86120cfaacdc5ef0a11566628295978d6a11a2125c24b06d9565690187daab271324271559187c648f43ec558f86aa223c42a558d8c36078aac1c3f52b05562e2b48152ab1309748af5587849e561608682e691b7213c46d55838c365502ac0c6b7046555fe1f486150e261f6aabec21b067955ee3aa833eaaf31324295557782aa0d02a9bc07900590b2616483d3062a19eca9b557591b21922ab9c40d0ff610c2a1ac6df286955c62038397085555be2038397085d553e20a954eaadb10143f391eb03e555ae3728476aacf) (q (ReplayFast.packedGroup 6 0xd0c2ca8c6d02ca324243ec02f1a8a012c02480471b363a846c6887d1b4a1ef46c18d8d1b360eec2f583c90bf236c41a1859518dd21f6350827111e221949409283121a50e46d184bf2716367c17ec48526750856370928e815f362c00484d7005e0eec1e682d7024a02bc17e887d00c235c470e8ddf05ca3b0413186d5047e58f4435848725023c8410a80571d393876030869704fa1234a824d7180c210ec09282bd005e02b46b88e1d1e42015c02a8e9d1c2607fc137821510ba2184401882d02ae032a70ec125090e15da6b8c69704fa1234363932e90fb00bc6b88125057a3cf413e8e1d10fa0bea775c3611df5387634b85fd039a17cc2f585f9039e495494082151d364a3478c84e10926114a6b8c2bd0bfa17ac3709275090212742858d711c3a0b946e7891f9e423acc13e891e9c3b0af46e98dcf89c232526b8c1250aee3c8413e942127810bf60578125057a135c17e84df2c623d5402b827d218e35b6a6a8d5590c22f7643f82fa85fb17f42f58509024a0af404283bb079a0b5c17e491f80be1b24b1e491d89021254a808f3c85fb051459440af857a002426b802f07760f3416b85fd039217ac1e480af041e07fc351826f290e21743de891f0a120bf421d80612a22121c2458f1d1ec201541a18e0f063e2e0c63680bf02ae200a17ec5fd0bd6142413786a3290e2184416885d03fe049415e8085005e0eec1e682d717ba120417e8d55027e540448e4d55805e07245948af712de137cb1880bf00aa200c0ab8e0e85fb001c02d80cd09be0bf25eec26f0d46521c432882510c220b409282bd2a224f0400380cd09be58c46ed8f390942540248fc0af04de1a8ca438865104a002426b802f24fe247ca8893c100c2017c518cdd705ca3ada48fc3bb0f7a0af41e682d7123a121c48f8f2d00aa38743e481b31e1d247e3e483bb041e0f2419e8eeb0f863c5248ec7c31e9d0bf66ed95011e7102be15e84d707760f3416b81cd039e02bc17e891d251a014c11082910f7a17ac2fe850b039217e42ca891f18da2e2c648875d02ca387248fc4e11dee3cb4703831d18e5247604288818f920a5a417c4530e7f1e1c04842fd815e0af404283bb079a0b5c17e8d5518510bf615e84d707760f3416b85fd039a17ac2fc81cf251a014c35895290a160bf439f96170b2a30a41318eb31bfa3b34270857b19211cfe15e8eaf1dee098c6b842fd857a0eec1e4837904f20cfc61087b709c23cd2057c2bd07760f3416b82fd04f230a4004828705ca0bf409282bd010a135c0178dc5015e02b44178821105603342708e9709661cfa417c05b04f200bc7a080908e7f021426a813d0aa50bf617e828705163a4a17ec0090dae04941dd83cd05ae07340e782e527060bf4946952925460e4c2408dcf1dee15de270925a85fb1f2474940af87760f3416b85fd0bd6142409f90c709be2ca2004c4d7002e00641dd83cd05ae17f42f983c30bd60f242fc893b05d2002412b82fd04de09f413c873f015e3a8c7b885771e151cfe1e485f91b1a36946cb85778d621b749bc961c815f17ac2fe84d70be617e449d83cd07860ba4004825705fa09bc13e82790aee142c176802f002e00641dd82d7024a1cfc73980af09c258c4a488f18815f0af459480af0f923bda057c2bd03962f740e48b8b037e1a849d7891d123e20bc9418881015e115a39fc73f1e421a849d784e1090e245e48e928308a51cfe366843b057a1c2436e8d6d1d263bdc35886a1275e1384349891714621cfc4024d6d8dba0f242fc882926f235b4358961d8d26585c3a94d6d8be611b42fc85bf1d2e38a475484e10b42324a2bbc01700320f242fc80571d3a15dc74942fd8012095c1e683c305d217ac2f985fd0bf224ec26b801700320f24b0f82fd08925874138826d1ada35742bbc6dd0d5e4de434987bf0ea50bf6b0f8d45057a0eec1e682d709ae0f0c1768e7b005e17f40df81c90bd6073c0e5850b1ac21a849d784e1123a247c5c58bdd105e4a0c4408457022a02be30780fb022e033417e80af07fa0f6c31b81f310a620ec441857703a5587e1dd83cd05ae135c1e182ed0bfa17ac02580490a163a84af481392c623252af4c1cf03960f341e18e19822a0bb2637c57b063e31ba004c3cd07860bb426b83bb05ae073c0e580091c3200bcaf4961f1a8a012c0248d9b1d42363435082fb25a65886940887cac3f0af417d887d12324a049d782152c3b587402b804b1aa558766b080491d2d57a62fe85eb1b5a35d415e804b0a163ca42708c2101322ca2004c3cd07860ba426b802f00123a84af486a325a6218443f82fb079a0f0cb0f82ec80130f341e182e905da135c1dd82d70bfa07342f581cf03964a3428580091c33045c08a400980a6073c0e6928d005e072c0048e192c3a588415e82fb10fa24649d78e07035a06ccb12ce351dee588e1b09354ac43366c2439624ac3b073c0e6928d01222084411925510fe0bec15e8d9b1b061a8466f8db12c3a1ef46d24e199b5a3ca415e84e118420a1c7b8849325e900260e781cd251a588402e8061039e073494681cb1c3200240d181a12c460d8470581b31df5588e02e85b700131c246c38e35057a13840044e1980ba018470c8f451c8a06cc9298f0aac43018424096252c4658847a25625890258846cf5623857a0bec43e8919275e3c64b10c6e90689) (ReplayFast.packedGroup 6 0xb2516d62f025207340e7804b005a3dd44b6ca2d1ca20ae4a9c809f12d928b651682b91ca13dd61dd83c909021224acb8e9d0b1a163c15c8f751c260d0c18f8a26ac9b00241dd83cd2c720b4491f564b88da363c6c6964b1b4a48fca54564b84b2592636a806d0912541ca25890a9e2b0eec1e6963905a200242fe85eb088219f43458f14ac8b0ae474b56438a2a374ab1cce6f039e073494685fd0bd61414103891f009200b4b1a8e5b1b16073c0e68207009200b49468e65025213742418983153a027c5088e5504ca130c7395635888639aaa9cc1cd039e27f44ff802ca9b70b4439454d58e7a1f143f954a9a952367a91fc6ab247d52a62898daca8c73ca46e982e51d654fce2898f289abb0b4439547bf8f9235723d9c6ab079217e438686930f7e1ecc3a9502181224bf4a4b4eeba9523a5a255c4ab1c55247e48f8eeb1ce53e160e681c900a60ccc0ba4f0584f23c126e3cec91d6e148c6e34ef7806200dc6cd4eeb8f863a1a749ce65090e39aa6bacf491f0a148c6f44d699aca365c77d8ef71d26018435495109acb09bc13c8e929ac30f341e182e89aab0e4c19f4d49806a00c46c6496f8dae1cf248fc009079a07341dd81cf123e35544b78d45251a0b4465c4d4589024e2c6a28493091a4a6a6a2cd65090a35824b7c0091aaa1c3448f84811cb60f340e683bb039e38d435a928d05a225bc6a28d531ad20ae401d827129aa12244308d65105a54046a480af09aa1cb24b7c3bb079a073c0e6891f1c6a4a341688d550902396c0e5827d092a1234b268da32042431c79c81ff05725354a8093f310ba04fc6ed85b712de2c1c056805b28c638f26aac91f039a073c6ba8d55251a38d671a8493092a3c7271acd69091e35826aacd75123e396c71a8d451aa635a415c827129aa04a46aa4e3584fa1254b268da31ada431a6bac91f0902396c0048eeb1aea124c2468e351b36367c27995392ca138d671a927184fa17f42f985eb0bf23a6c7a2869d29aa1b0ca2c4d759dd6396c6a28d751aa61b0c34e827128b25352775c91f09020f340e683c3039e4a347758d61090a3594934cbb505d93bae0e781cd251a1204249848d1e3238d6b228bb5879a0f0c9388344923f396c0e681cf1a9e09f45da928d1c6a00c40929269123e3bac0308091104a244ca6d562da77a57a62918dd2a9b739ec9de8e64923f49a448f83cd078612949389274a6eb016c02e927b1b793bae0928031039e0734946827d03963d1478c93bd0d3624344899255104a1154048857300be0174b0b8eb71c72382c0d081b31dd549a648f8bb524d2353c72d8e350012073c0e6928d25361a6c386812500621adc13e82152c921b2475b82e51bae4f04410882324aa21fc22982fb09aa4dd294dc2151e3149a66a78e5b176a38d4092803104fa0184a674e359cb638d4b294cb98d6a58d25dac91f1cb6353c13e86ed001232e4018812525362ed42528c5524d20a6a94dc6c700c2532c048882512261bcc9fa86950d323a5c752928b896213cc2c684629973396c13e8d8d0d3a00d465c964b1c6b045c92196429973396c13e82151b5a57a436181170de64ed4b27491f9cb6353c13e964d123e536cb298d8d0d3a00d4b27882512261bcc36086c52c7258b248fce5b1a9e32e448f85fd0bd6073c0e68cb9251a141400486b71a9e396cb26827d1c6a1c3439482af2cae208c43f82fb1cb538d672d8d4f2c9a38d465cce5b1a9e5934b2a8e50976b09f42fe85f30bd617e474d950b2516017c02d8a311e8926a678c94cb1d2d247e018964d04fa1bb42fe81cd0bd6073c9468505098a26a478c8f1d0a2614547948dd305ca247a4d4c031176a26a479c4bb5840e07340e481cf09ba4d8454e8c4d176a1b1c016822100a632e40ae8e0a9f1302f44014e35acaa110c13e81cd039e081c946802d00a63e247948e072536243492a81ad266638d27c4c44304fa3e2448692552cb24fb40d693331c793e269de93f50d821b14b1c8f88acb307340e78207251a00b40298e0f27da381a71ac1cd039e38a471e928d27da38d2b2bc0312782024402f805d266638ac1728dbcacab09f46b6c2b91ad9593e048805d2c9d594e13e94db088607340e78207005a014cb28cd83035a593e9998d86a9b707340e78d9f2c961b1c030928d29b6366ab26c12b024a368ab25cd8d1b3e532e03094caac9300c49fa8913104a591e04880611cd559161e683c305d9590e08f81251afd5906036894aac7316d4930563784e25352b1ac4f326f558c6943927eac5b09f46da8ea92a164a2c02f805b1f123b441728deaac3f587c37186df1da1587e7c486e71d9158760308474ac2f07340e4805302ed54a638692feaa0b097c74753918d6a3cd2999c1cd039616dc0d1532f8d361a7476d80571d1d49fe36286f4a4b7089c1684f4f839a073c34793329e831ad42588f3589e6119a78ac5050e513c3e0e681cf27213c2e3c4962d0ea5373e6e78ede9d433b7c2898ee29b9f3b8c28a8dca9ae30c641a58c2c96531f2476b487d8f7a0cfa004c0091cb5135e09484dd165100260048e76815f02b408d80cc80130eec1e682d709ae00240578d4f10fa012c73285eb0bfa012c28582bd1b9d324673584851ce531be04c8b29025239ba5c5c04b0092011c63781c9171605740af8c6d0ed23242637c1c917160eec2f583c90bf2)))) (q (q (ReplayFast.packedGroup 6 0x20401652e18d52010c97c92d29eeb0974048418d840220c48fb823f04760414336818d10053d3e12e84950d92532279acf0f24e93c5631c81f2923b122c48e4f018d2e09ac3794eeb9c6a536478e4eaf8c2a0fa43ed4e0fa3de108a6d6cee7091a3b7a648cc6f1913145c28a8f4498df17f42f985eb0bf2376c94485131bad2de66ef8b791ea9308672d8e7304ca395257fc1cd03924daa546ca8d1d5609f47604a8d84c609ac7734a2f84f23aba3d9c01f00421b5c3d9497fa5de525a48fc89311e502760048e5b1b16046c0928dc100de353a004c09b123e12fc004891f0136285404e83bb079a25fc168821d1e1e087c1038f4f15fe1c8434984430526260c554497f8012247c04d8a15013a396c0e683c3039e308410386b700920a141498235005a110c4bf839b13062a3417b8a2e92ff110c50a81cd039e31bc4c1897e98df0f341e1813905cd3086004891f013628547328e5b123e026c0048a15013a095c57f8d8b09aa00f472882b92a3e218441680af1841308e02186a91912547a610d6271b812bfe004891f15fe026c50a809d0132154a57fc1cd039e2bfc5c5c67d0cfe00b257fc1cf039a2bfc016868b00122e2c3944bb59d46148c6e24b8b8012247c04d8a15013a0f341dd82d1050a0f341e1962705cd2bfe00483cd0776081c34694da942b1ad402584b51e69135e25f80a8813b2bfc1dd83cd123e285402482d109ae027404d8e5b1716362c73282b92c6e218443f84bf183e32449c58bb51b5237025c5c0491ca12bfe48f8a150092135c72d82711ca1285604d896d123d260e6488e6492db12fc05344d79ce6027604d891f00120f341dd86ab09821c143408f0f00920b44393409b923e00242fe85eb12da082478a85050136027426b817d1ea9135e48f896d04123c5404e8f1d01361b8c72d8009039a073c26b938313061adc0248233005a110c79c8485142a09ec1c98f00942b07340e481cb134a27445068aff142a170c0d18a19031238f257fc57302be585c7074983813a368c72d896d0136135c1728ddb0236247c1048f151e3a002438685fd0bd614141e683bb039217e4168964b218e09c4a9c8c21008e3dd460f844b0e52308c359859489af247c4b682091e2a02746d1800901361c342fe85eb0a0a396c1e681cd0776073c144828505a2592c26b802d0cfa1ca226bd0c71e020eec0e483c9008e0264707833b18de0c645c180c3164102762fe85eb123e25b41048f150a0a396c1e681cd077607241e481cf1b1604a44c18257051a0a2414282d11716110c01680470132027419d8aff09ae123cb228e0715ee057459044d79e423a7415c84d697172e2c7908e9d1e7a137401e82b90d524b4c2418c89a496114a5c5c5fd0be617ac2fc8dad17164fb49b088b10d8e204cb1b8e9a97173c6474b86c728b658da4c1c91f12da082478a8b8b1912260c6d6c489091e3c624c1cc8912da026c398891f04123c5411b89831e321454a314983839e07344b682091b5a00b472d809b05ca362c09485fd0bd6247c78a850509ba05044c14dad9912396c5c5800912da17f42f5891f04123c54282809b02fa0b946c58129079a0eec02482d11b5a4fb445888132c6e371428a8e989913396c5c5800912da17f42f5891f04123c54282809b02fa362c09483cd039a0eec0e78443005a01241688c891b5a4fb445888132c6e39426d6c049039259149f98f75183d3226247964527e630a25c5c00912da17f42f5891f04123c54282809b02fa0b9472d8d8b079a07341dd81cf1e4213746448443005a012402382d11d3a384c15c8b8a9913377c5bcc5151e7905f638686ab0e49026e48f896d04123c5472d81cd03924b8404d825705120a145bc8c891b1a36946d68d9b1b2e010c34e848f277a243492a928108aa085c9648573062e360c023817c9913396c48f896d04123c54970809b04ae0a145bc8eeb19125934a454c898bfa396c48f896d0bd6082478a850525c2026c1dd83cd050a0b4412b8b791dd6002464496509dd708240e681cf08861ba4016809d24e92de66d18f1d1eba3d54863951f0d861a6ca2c409b9cde247c4b68209039a073c04d8049005a110cb1c409b9cb6247c4b692e127d217f42f582091e2a141400483cd07760b44b28802f008e52a43748b7902523bac26b809b24e93bae7908e9727e63bacb10963696f336946cd848f16f152a62fe85eb0a0a32229f9cf2104e23a5a644d4a927e6137426b809b1912120c2478f3ca7e74fcc78c5651839a073c016964f8cfa1a2c39453e9855e25c49f4964a92e301244b853e9ac9e4fa4a454b79839236346d28dad1b061aa413886c327f24ef44869281095a085c0b28b78ac9f11b4a54964d8572144c751564b9b460ae48635645ac8a366a970c91f09864b82b1cce6f1cd658d62898e7aa5c325b436e891f051a4fec0044a2d82c24b824b6cd612c7e28b448f896d1cd6128ca80496d9cb6247c737963907760f341688a2d2c9a17f42f585052c6a362c7328e73091e25b2a45c5fd0be617ac2fc8d9f05723a6a78ac1cd039e1104025802c945b3c541dd83cd2c720b44737891f1cb600242fe85eb2c963584b268a2d0a0a25b424484831e4125b6b178129039225b47ba8aff0132522c7324aff96a22bfc0648b269eeb027404d8af51636032458a496dac5e04a40e681cf12da) (q (ReplayFast.packedGroup 6 0x24744838f450d86063c9de869b121a244c92a882508aa02442b9805900ba38e40d083611df606cc9b88e0a831f026c73b81cd039e3c642208051005a063c02c94c8920f02e404d8e77037e07240e780610d8e0244410881f104a495494092d9122611d44d48d4919723ca448384ff11e2354e15780f6997318bc363869b291a32e42294d498c5e1b1c05c809b037e01440278f291d461a6ca50948d19731324a5649a9813639dc2918513277a532c65c8051009e26a265ccc6f0392073c3df80f101ee04dc644c2cf218d31be27d84ff1e392476104809b1cee07340e481cf005e00dc01a8907031e148c3df8079005a11044d482cf01ee13ec2898f1c831f17f40e485f30bd617e40e78e9b031e3c62483c1c9039e3ca40c78ea28f7f07240e78dd3031e3712290c02f0a411ea609b92428a4300dc01a8edb1d1e063e27f82cf01ed051e04d8e770012027400880591bd2063c03c81470f7e14846c78eb71d9200c428980911d7a20944898f411b9d148604d8009031e01e40a38e771bd21efc4838077123a00c46c98d9f1b0e1484b2081b10d32365c3d48db0923b002402c809d01362c62483c00900b202746d28ec11ee200c481047bf8012004465c87bf1dae3cf23dfc48d0f7d051e6f48009002239dc0a38907197239143df8f3c920f063c00480791bd2016404e809b120e24746cf8eb700622c66a7b8090923b026c04e800900b237a40c78079028e241c0088d8b013600c4048881f104a47dc48986c70a1a026c73b8f4127ea3aca483cb191e79051e0c78de90136241c004807700f2016408681471e7a3adc48e850c828f002402c809d0876051c58ccda51d8200c436a9494828f002402c809d010a072448e850d1d56363c715950b00623a2c58e89931606024414f881f10463e1443f8dfd05f6051c7c4491d8012016404e8871104a02440188d8a920f24747aa848d1e7114866d28d871b1e36d42468904831f37a40c785211e7a375c76f809b1b3e39dc3df93c1103e47dc9fb8eb7104621fc35b8009002202746444807848e2c623dfc4951e72120424987bf1e31148673b818f1bd2002402c8011013a026c403848d2c7e14840188091103e208c41292d910fe244c6a4890718de37947a0962c920f016403e8dbd11fa37ac3638e770d6e008404d87310e1a241c97f8d5329193526004807d1cee1adc008809d0136145429189071c5e32261238231151b0abc17d490780b239dc35b801f11fa2a3464482372c3e026c73b8f1d1eba3d94386890727723d82644c2372c3e00440108e771e823ca4798870d0e7a1e2497f4a8d81364d62290c6c7091a026c73b81bf1afe2a34410881f24aa4b6423a851b0a4214546d18f411dee52dc6cd4a0589aa20c634d8452900f002402c8011013a026c73b8ee71b4a00c476b8091103e47dc4038e3f00fa3b0436a8908900f377c6d28009013a063c6f480850302020c73b80111dae148c7b880590d6e201c15782470461201e73b870d015a00c404d8c890121063e6f4800900b2027404d8e77079a0f0c0e593031a9232e40488821103e4a0496c8dad08760b9c127807d048e20c47738e9d1b4a377c71f81ff2a220ae405688070cca2f3c0c78474906310ec04e800900b2026c6a48091103e20c496c86c708ea3c146e28d8d1c5202b4082818f032228144014f05813a026ca654dad9e7a3b7ca4588f11d3132e69818009002236b465c848d1daf39142458f5499733cf46cf849509263ce478c8cb924e1391624684871e823c8271ec3cd05cd384e24e93909c033b9c2498eda9bd30f0c004807b079a02041734dcf9d823b249de8eb29acb12743df4d599bb638f46d18ebd151a00c405693ec9aa71a643a38de8951b4f046c54a2fa4a21f6a3dfc4f32509026e73b82570136373c51786b71652002400887bf04660ccc546807d1aa609f470981ad1c7d354e04d8dcf151a095c5178b2900121adc00887bf04660ccc03e8e01035a38ba644c8211056511c0664a2f945e3b9c13b8e8e945f09f41378e9c8f7f1efc13f827d1dad1efe7828ee681371efc04d8d4f0dba1f246448a2f1d55322613182671dad1efe3df82571652002400886ab04661f241dd83c90f7a0cfc9fd85d12c2d2ca60278c888f7f026c5948d591aa6026c13687be96532ca474787c91ac92ca6139826f16512bfe02a8afe901f203c49c4dcf8136353a644c6b7059e08c2610cc6f1912148c7ae409b9842095c04d86dd09864fea04dce550136397c1308e5a9843026c72f8e7304f6396a4b8c4fb26311ece92181350011026e04d897100de01cc03a80711c5638bc6de8e3904ca1eca4b8c09b04ae002402280a71e1e25c4261825728b653947148e2f04e238fa4b8c2cf12e11ece71f87b30a46391204dc09b17170044022800896f305dc1a146f9839a073c5c544d7839a073c345868d0059026e610809b00e61f24a2d409b9842135c12b80a70142026c09a86f90986516a37ccf0f0302095c1e681cd0be60f0c2fc81cf04124de401682ed08861a2c2df86f91b9e09c4a6a8b78a8b758bc77395051d55308612b86b704620b3c61044d789ae04ec610c00900e61f2461044d784ae135a9f9c7c9067d4fb60c6881e966b2c840648b34a7d3014427a9318a6d70f341dd81c9039e03c407a804f05a54be609d804501494bbe0e681cf0412) (ReplayFast.packedGroup 6 0x39dc0e681cf0e8e4a3449290c71dc63af434e87be8e8f3acc3a3805f1db6374c08f88b10121249635a94b8923b39dc637809b00220164040807b2632249408b8e1301223acca7c8dd28e97063c1e683c30e9624744d4c07b05cd249677189251d7924763a58521028e1ea63d48ebd00be24723d4c3cd07861ea4173491d8d922472492cddb023e58ec492491d81360f341e1963d05cd241e08f80909163207c41291f7122614346e747bf80be252a3a3c08501f6490c3a38117026e1b0c75e805f1dd51d2e290818f0886051c04092ef009a1d2c08b8e5b023e1efc9218dba8f7f241c22192ef009e020434d809b023e1d1c3df86c3121a4fe494088b0920f020417282151dc6204e08f8dda8e97026c0c7844325de051c026804f0d36241c0408521010a39dc0e4874b104249549408d7f10260b9410a90c711e20abca74481381020f341e182ed01f61efa3a5c44325de0134027869b120e1ba4040809100b61d2c17287bfa77a1d1a3a5c05b26ea376a3a3c5fd0be617ac2fc92890f523d72290c18f028e026c29087bf00220144026804f0e96204c3a382e5104e1a6c37b89078022243448992552502209422a809100ba22c49998dee916324747be482783963a5c703869d1e521b0c379890d25024b240d696248e8f00440288813009e0134221809b1cee209c74b8e071ba61a7402d8091104220949408913042e1bcc18f86c50d863cb479887471e51209e0088813009e01342988443010a026c73b81c9104e4b3426a814301ea0abc4588821104a4a0448988f1277a4fd46fc86c519be241a458c09100b63702413c1cb11624954413890d01224fd402d805d0d8a36f46f5836b26a924760b08216920f3a8c7548ea50e8f1c343a386b325fd204e0e581170256048498a8dca8e971efc0088813022e04ac090874a90271efc0088521031e026c409809100be01749998e2a9027051c3df804f009a014400b8521031e026c41289131026241c02f8f4e920f2094489882124aa110c04d8e771d66373c6fe870d0dc2337c9fa8ecd0d8a1acc76887470d25204e74b8e8b0d3653ea3dfc521031e110c0a3809b1cee07340e792ef1026135427f891d120e28c40488821103e49548fb89a9259a3a5c7598207124a00b403d87be946307340e7805900be00b41038e8a920f051c2908813123a063c22192ef013628c4483491d9cee07240e78117025603bc48e924b135128c673b84ff09aa026c410882524aa244c96695071d65204e0c7844325de14840a3809b0392073c07b9319055e045c40988f110ca2094483c09100be3952409d319022e39dc0e781c901ee0b3c22192ef01363a2c02f8b188a43063c2218147010a026c73b81c9039e00bc01b803500661484977812b08d613fc07b82af25e911ae74b8e070d6e2ca4167823506660a7a0c7c1471cee063c4838813005e00dc01a803308d6217e27f8e6488d707240e780f7059e3a5c6fc86b50b1e11aa409c09b1cee07240e78a311a92217c08b80f112e203bc6bf82af059e22c440990c690bf3524518809b1cee217c03080911042495465c8d7f89aa20c46374cb98136018404888212502495473b80b90392073c07b82af059e23c465c90c71e823a5a42fc09b1cee07240e78f3909f625c409b80f71bae0abc167805b1d32024442f88f09a9328c404d812b1a922084b234d49825602e404d8e770bfa07242f985eb0bf2073c92a92811a92399496684d501ee0abc16788f119723a6a6a4c12b013639dc2fe81c90be617ac2fc81cf0d6a13fc23580f70b1a0abc16788f11d363a9403086c70d3253f40484a319cee1c3404d801100a201340278d7f1a92135406f8a3124aa20c478c8c6f1d2e04aca654d7f809e0134008809b055e0374518928111e23942518ca31039a072c41088b50122047c73586c708ea165c92181a31b7606b46de4a3180c2017c02d8a309a93013c02680510172026c0e481cb01ea045c6a488210122018402f805d1c163adc71c81b32c463bea6a4c09b1cee4a046a48e071d2e1a7410b8729063e1acc7964d49a4aa32e470581b319be3bec3e08f489973026c0df80610d8e024440f882525b2244c65c8474920f026c73b81c9039e3b7c03089070a420244410882524aa4a04489891d135203dc997933a9353135427d84ff1dc64b3476d491d813639dc15782cf11e23a3a290c1c9039e1482483c0611cee07240e78117120e00bc01b80f109fe3b6a483c117013639dc0e481cf120e03c44b880ef09aa13fc77182af059e3b6c9668e8f1162204e40988f0920f045c36380b9013606fc0e48051009e4cbc76d8e8f120e03d415788f110ba219496c928308ea114c264862f0a6e52da483c0511db61b1c04d8e7709f63b8c2c593f4831f051c73b818f022e241c76f8eef00c226a4017891c93533bbc4b88ea0923b1b1c05c809b1cee06fc0e48051009e3b6c74785131dc613ec07a82af11e2217443292d925062472483c1171cee17f42f985eb0bf2047c095890713524a247ae89710022490a4d4c6c7013639dc0e489a918de4c6407a802f00a2013c1578e970d3a51a24d4c6c700c202e404d81bf006e4ef4486890b24aa4b6448ec4750a3e1464a5b4907813639dc0e48f451e7213ec4b893e901ea00bc0278f19055e3a649de928711e1063e0a3809b039a07240e58d610412))) (q (ReplayFast.packedGroup 6 0x482a700c6c3285d37f634c927e85171a9c1454a2d87c628b26fcc10d2bc137be29a96049bd718ccb0d4577823615da6f4c6392ad937961f095609bbf0fc4abe4ddb84ee532a6ebc065047d158e21f85628163071c0584307840a0c1a6c6c3e51b1935fe31c8d7e8af3100c2bc490987d22422409c0751025374e02194a09b9f01b4a894dcb80fe4cca6e3c60d2b49337e0208cde9b8b01c49984dc187ea550244bc61f112d36f602a94189b77013ca364db580fe53026d8c26527ed23f603588fc9b5b102c9d148ed839223b20fdc1cb03f50d6635b83589b4b110c9774da380ae51826cfc2932a39366e25d94149b2f02049624d9380ae4ce26c7c4170e76092491c4d8d8c2658526c5c613279258526c3c1e303ca02cc9324d8382de079a6aac30902e235526bfc4050fcd35d61f48615107647c40e9957b23f935a6306815f07d2074a6b0c245266915e631885789ab318f420987f29aa70f6417b841e9a93118c31095ec9a8b18e48f6895503e20d343f348818c26220265cc62b0c9932461858970991323cc3264c6f8f260dc2610c627244510d621a81f0976b18cc0c481f09717193495587e69633103ca954a8d8c8a10643f94a318992182c2f049a9878e0edc10d82d292e30ba417680b32a6d24961f89559067924761f8839f04365564abe49098c2a0752458c62103c9220606181d490bf1e3c9c34827883250021acc04f059e08d21abc35907560d5a39bc7090e6d208e31b926d03dd2086317855d2bfe1692286c05f0a19204e25492f88f7f1adc16682308f67495494093da8f5312ec23d474b80861aa422a474780e24a42290c70d09671b8439e428b863e085a120c6b5251506fe1a48240813b1aa402184b2801306fc0048075095a2e2c79a4009813a353c004828b1cd639bc28a87b31b810a2e1e683c309ad00265c58e77079a0f0c145800909af01cc03782e68967337c18f946e89571a04393428b827625c20dfc09d1a9d051e02186a925a5027673b8521013a06fc0a3828b0dba12043558705048e120400484d70e4a482427d8746851739dc0a3809d09021aac0428d610dae209c91f87050f7e00220dfc09d0902110c29092ef079a0f0c3a5950105d102762908147079a0f0c04e81bf08864bbca4882e6813b02740dfc1bf1cd5027604e8e5b0a42051c04d8e7708864bbc9c684b30e96490c08b84ab1cca110c97781cf039a00b4103828b039200dc04888211046495443f963d0cca114c26a8a8d01ed0a2e1458eb28957017c02e84aa8e970f0c221852125de38f2145c1c9039e3a2c145874b25c112ce221852109650a2e7458eb3006a1cfca50409d813614840df8009013a0a2c3d444b3879a0f0c25947a980b2008479c92ef00fe01ec6ac428b8012008429083cd07860a2c259d2ef13510a2e0048059013a06fc0a3809b1cee367c41380310122207c8fb80591e8a525c75b8079192106fe0a381bf006200cc1458ef726e6360a145ce77028e06fc01a803705163a5c25b9208851739dc29081bf006e07240e782cf10be03da0dfc0610a42051c04d8e770392073c1458813037e12cc27d8971026e03dc08b82af059e2ed497087a8837f204c145846d0a42051c6b08c211cee220410480b9039a073c0e58079262a00b408b84412c6a018404d8091103e4b644109255037e3d7478e90c70d9a528435484750992147ca564881850e2ca2409c28b1cb639dc0a386ab01361c34392872709f60abc16788811cee13fc27d8061013622c4172881325c2590c78e48138256204a458ce7709fe13ec26a8061013622c40958ebd18de544c90e94a09163018404892e1103e3acc8fb951291030184863812b0122207c8fb85151b8a0b94a898e8a900f0084985428b801239dc0a385210516201c03b8079003e1aac36b80210e1a1a4c030809b013a024440f92d923ee1cf4a898e2b11fa1e247684807879a0f0c1738009003e1aac36b80210e1a1a4c1e485f9100e1d4c3b194eb26061c9a403c01f0d561b5c010938885170a2c0a388070bfa17cc2f585f911024a2428a84bd1eb922062898523097a376a403c00900f23582145c06101360274048881f23ee00240a380851cee209c1458881013a002409f880712110a2e73b81470012209c030809b013a024440f91f71cb6148435584b31162242436e806101224a8c5da8821250211b4382828b1ad2527c3de8d74921311b4a898dc69163018404e8091103e47dc004888180f239eca4b8e54904f007c01086ab0e1a1b5c349873d0be60f0c1e485f91e1512ce25993908f7f1f2416782968e9713546a94521879a0f0c290874b05d91ea6af48f288e970044004924301ba037c3958e768a43051c00880091cee1aac38685208e8f1d1c24384911e711d1e78c848b1e39148639280eb0e4d129e354948488d705840af8af8831f129c44093fa828f021473b83cd0786051c0c7848124123804739848d092a124c71a8c6f1e3211ac0088d4524d111ae221809b1cee07240e792ef01ee3acc15782cf0d923a5c484803523f223c20c7ce73028e021473b81c9039e063c22185210e8e00bc01b803500664bbc637846b01ee249464447478a42063c0a3874b123a1d1c3d4891d088611b4977805125363c723a3c147031e1d2c221809b0e8e4bbc028804d009e209a3a3c147031e14843a5891d0136) (q (ReplayFast.packedGroup 6 0x138e186875288b734d46679223017617f422d87130ba23c8464e8823243a0c245e581c90d65116e69a8ccf244617f43f584e301763c8420b87cd0f1e116c37f87670d7e28fc63d480f901e337a63dc5f321c528fe115822306120dc41b7824f05be1be405083d329c6419487181b31f691e3e69a8ccf24461e3c2fe493b867a0cfc0298230908728ec51f86928f1f1fac39c873b01763c8464e85eb061a1d8c3a985f90ad634c43598cf30be6474c0c5889d113e20ec4208ea503722f2c0aa8e968d671fac20b836f0d66091463246b38fd6105c3e6836f05be0f4c1f98bcb1d4a20ec44e838d084d17f639c80bb0bfa1c9c35986b70d560d0468f85cb02aa1e4c3c7482387ba33cc696860d2b2a474a3c7cc9d1a6233cc2f9818b07f6354c0dc870b9086228a2fec41703b6138c39c873b017617ac37f87671a3e3a8c3c982230bf91c1e1c18c7a8bfb3bec2f9c38319e517ae5738ae30d25138e05d872b0aaa349464e871d0a6e44820edc30d0ec64ac205dc1db0176138c2f5928b0e461c841ee87cd0bfa363c3c78eef254e17cc312884d251117ae93883dd09c617ac1528ec90f9a3c3c26a85fd0f1e4a9c2f185ef0be621347b08425113a20ec38380b912123baa383c50b096214222fecae7082e1f342fe92a70f460fc420b87cd0fde217c1e48207067917f62f992428bd70a9476483f1082e1f340e58f0b244249fa271c3f1082e1f343fa87f10be6488457384e30e421c8c42f44e38fea2b9c1f884170f9a17cc91087f1054a3b242fe885e8177076c1f885eb09c602ec33e867f0cee1acc11486b50d560d0419e830b0e22105c2aa87ad0ba24a9c2f1870702ee00440238f708e0f0a941f8816d12e2079205dc1db0bd61c9438384e325161c4c00487110f9a213405d8625251902ee7b083dd0175138e389841707ba1f343fa80f90be61894320884d240e3d841808d25183602ec26480ff0a6e070c0f9885310ae202c40c870b0a5502ee5728ae11a4a33cc60d8d31099203fc30885370322070c0f9882310a611c423988c123e2220c76b84e30fba15842af803d01761a94ad545eb8bfa17aa388c79127a517f615283f104520b4a2f5c1db07e24a1c38885f9079217ac2f985fd12764a9c3d18ae7067a081c42f4711a50e1f3420b8f0f07e20f74426922115ce4a2c7b08425113647b460d871110be3b049534711854a1c442f7928d8f5a4a9a945c7ad1e154a1e3fa85f3250d4a267b08425113647b475ecebd18354a1e1f884170f9a488415287f50fe217bc388927f95ce217a934c30b0059076e20b87cd0e761ce40ed927f0e261c8c934527fa4e21f3420b8f0f0e721cec15283f105a6086c72d90e3109a1fbc5418381143949c611486ff0ece3a8a934c00924872b9c3f741db8e721cec15283f1082e1f340ed87ed24861c9433d86b304520cf41a085cb0ba20f24185857105a25344026951502ed347e3b387ca8fdf0fc49039221061a1a4a2d6c6110c1a347a0edc7390e760a941f884170f9a490c3898725001219ec35982290d56481c1a082d106160134a6894430682076c0b885ad0fde1f2a2d6c7cd0fe617fc2d68570a4870a941f8947705a64dac1038229240e0c345738692a447333c04d8d34a43b0f9c30a8ea524621f6a810c62103cd3b7e3aa83428f3b1e7476f4f89848e044c17548978c420fcc44b88ed03c607ec3978f8582ce00b2613c2f905ee309a40dc81b11453df61748f5d05d93dc693084c49ecb4884a1f83d29ec30ff41fd8bf89ebb01e49c14f55908e109a7a7c2f705853d26093900c9e8b0c341e94ea19d420d0a79ec3d324420aa43494f1d87e23c7279cc22905a93cd670792c09e6347bc20f4f2d8046069a04dc09b1a113c062aa91289dc701bc413409b81363b8a775cd2501da2f2a04dc39f1dde0e4c38983dd06f233cc63283fb0136107c44e88a1107620e4775872b193a3a947808bcb07e622c2775c3f1073e319404487cd082e481c1938f2d03be3baa796c0b9121204cc5e5853701da3492794c0ff0c6e07ca790c2f719393c761698f19864a0f4a787c3f11dde086c73d4ee386f20e7c1c98ee31df53c2e32284190fed3c160b881e69df73bbc1ee8c9d19e60fec20f889d114220ec41c8ea517960fcc77d862103ca3c0620b8c65011202e409680fb01fe508c60d4efb9a4a155438e853723013bde39d86929ddf0be46324ee387260e7c1ee837918ca33cc17c83fb083e2274450883b10720e7c63280890f9a105c7738d251dc63bae5e58d690ba234b2771c2a507e207240768ee29dcf0a941f888810a6e2f2c09981c901723b8e903832505b13b7e3cd86929b0f187c6c34edb818a3b5e29b95b09da322942114ecd87ea03b416b4ec98e72526a760c6251d7b03fc0f942c387ba56d41618953075a22942124eb788220f4a518c85b14613ace1f988969d57064431981f09d53088c1504ea58c2a5792751c45b0d7d0946349879704a20dba750c3c705b13a7619582d89d371d5c4814e99854a0b6274bc3f3067d1e5e3c687970d253a3e184942c9d170fcc0f14e7b854a0b4a73bc26f2a213956026950c9c8b1304a014e3f8d923c0271ec3dd2c2538e631495f09c6b09c4a854e2f8d5251ca715c489289138a6363948c9c27123c9b04e0b891e4bc2397c0130e5d35563b48d549a931ae46a44e078c4e) (ReplayFast.packedGroup 6 0x3ecc12f8fb09e1f045c9118f0eabd3004c05055e5a9aa011400d80eea8c303eca304efb8c420fcc77d53ed87e605b49f647078e0e320aaf0c3d90849570e42a95b1908206e27c2ceb307e6072431088ed0e5e3e14745545b8822516a55acab5157200b299cc639080a47b44aa9338ab57104cae155a586761aec19f4eb788220dba125c411049521de1848eb6858321dc160880aab3721040da5589808e05daabec3ff08494fa63fd85ac85830c049f482c0aaf701bc05045df8c5e496446e852b0bbe169aab6d2030849558690191fcaab318742814c8d81163232aa5c643033a07f28afc27522bd21e643c82c0a917522c7db90d304d643eaaa0c181037154fe3228980a9931b5ca645539873e377aa9bc847084554762ac9128886b15743198434a29b54fc0de51438c1e5472777ceef1a113f2e7e5914d2b123f6a7e5cfcb04d609dc8a1552d9236243aa95c60f07b654760af81d2a9d70fc419c82cf03cd3f4e1f8832529d53f2e7e5825f1fa55456342868b0e79544e00c802b02ed10be205842eaa23190c0cd81fca6c31dbc0c09360aa1b0fa4440550b87d24812271c56b0f161d8c2714f1d9e3a1cf29acc4050c724d64ae65507a1c20d2c8804327864e53f46844f1d8fa23c72a82d00304e23f4278ec70d1e393fce2428ff2a9fb0e7491547ef880a1fba962c3e9258953e6184836c9dc701c477152ab87d24aaaa75c2c707a553a60fc807723e5538e1f8816d01ce077aa6dc0a129aa011c0ef54d98bda07e2a6ac04501415346a658d5f04f635baa65cd5b1db209fc7744e2f84ea38baa64c6d90fed53061e382d0a96f011405154ad9e2e3dec13f8d7ca95325642bc54a18ff610baa4ac633080a15e40c89358a91b52341398267217952367d9825b1f61522ea45826904ce3efaa45d0db04fe3ecaa42c3e92a964812a39c32b07a54b3e4468844a43b0c243c9836ea3d701c40d347ef854a0b9c91c80fb0e621fbc78a492584522492773c2ed05ce1b8c574c0732705287602383408fdf47acae6424d85521a4c3cb824d06dd092e0cc824a864f106c19346d3882e1fba2d6c79315190c9e2d6839f15d216b43ef88010da60e4c77783ff07ba0de421188a1107222748f8883b113647b46328cf30112502c60d8e89082a07241f883268b5b2ba41ff83dd0da6072450e85ad12a622942118ae315ce50542f945ad84360a941f8921d02e216b250ec6d303923b9c6208a1d282a0e3450d4ee795d21f7c648c80122012ba6574839f15d21b4c1bc8eef084e228441c889d23e220ec1ee81c907e2319469a80890f9a105c193d207064e408469286110fb61c4c7734ae9822e0c5c05d82a50da607241f88ae904360b4c90880ed01ce4b3c35587250fa21a2c346870d1922481c20b8d3495d31b4c0e494731882287442694150f9a2ba2a39c117062e02ec7778117015231940448fd6a45b48b4632546f882a481a50ec38d143951b60548fb48b5b0b4416980ed0e2616b43ed546981ce0b42a31c181241551860c081fca8b71e640ce8370a893061c1aa5447830207e2782c61f1e09502e31c92c0a5df184426f87da8ef31dcc3bc880528153c3e044808b18a51b4e3698eef1e1e2f2c15292110e260f74977541586124a9c42687cf282950fe1fd838308451b4e36987df260f200487952aba40a47f476fc1551dbd31061c6838318811b4ea2386d297474c1c3af46d39a6a4aac3e684171eca1b4c7b0943f113a51245d190e2a8930f7496246d3882e19140fd81f923e6069c2cb87110f220b9487890d121c60d2c3c186d3127e0e34439823ca88f1f1c87954438616052419d543f884e10941ed8ba387062e8aa16c3c70685508e1ee87d8a8331e7c3fb54158612213420787d104a11fbe39d87390fdd500e3b382230681500675e8880a7ef030480653ed84420cea9f4c20f06794f6e20b873b05d24f4e3738f0aa7930f6c44053c18e621dbc78553a7848a0dba9c8c845183647b49b5538d87ba4e1e1fe9386a7133b444af5387884a4dd644d9371a3da3ca2648c3bf078e32429b5c3fd1e514d866bf9359a3d607c299ccd7f2a5a07c2999c5e50bea142a997c83b05ee4c6644e8424a6170834934521d87e2487294dc3ff253549beae6926f1e294aae72e92aaa6073a1c744884ca5df185405c87db259348c448452c5a3e220ec30a89090fb602e43899476a563178cacd52ab9cb62132154c7d105520f4a953c3f104521d9c19e529b928e254c6a28ed0a51b01bc052521d84364872944cc9d1d4a2f2a810c0ed20414a1e29d8d18a4ff106407d9422a4e308a43b38340a48714ec2378526a43b0cec1a089a90eaa1c4c3eb51d38c2a1f6a7b8d1f10fb53d960e6830b240d3bae30a83e91dd6074a51fc113147d3bee0b695ea9dd748c48fe4edb844e4c6a764c16702da00b2760c63725813af642384249d4747bc0f94e978c221c7476d4e19804e0452411d60903f11afe0d381f88bfb01349d3445b8eaa1da43ec860d1a5902ee22d8d35199e488c05d85fd0d7e02ec3c988229b1f0f1c1dc83cd1ec931ee1e383b9067928fe088802c90473c8463d478f83f2483c0d346bf8e223c8420b83dd254e3c2c312928906120dc41b7807d0f724cc40d1833f00460ee470c45fd817617f2359c18b213117f694e80f90fea3d843128c9d1d7a47b444d85f31aa5))))) (q (q (q (ReplayFast.packedGroup 6 0xb9c91a824717f200b4455814f03e9241615882a501d648dc4008415039628fcb48949b24725a740a7814b21221c3429084ff0e7a1bf436f913122824384853911d221e12144825091882a0ac491c81131002026c08b8e7b2d565aa44009509022e1e84b5387030526155c9439001212206b485d56ab8dfa1b7cb5396a9851e3f2483b81ad214d5a9e14f87cb0eda1744051569d882a072c74483d2a9370a9412482e50d261c84a4d56918f9e0c4c1e9424d882a0a9404d8245163248e408887312d22093490f82d10e1a081c10f821d2d395a465318a950c6a0ffc3f4969113855a761cc969c849b0a9458c81130222105412292390732072c08b96a5263648dca8a92352d460932b52c21d008a0a5ab51c6870d1a1cf2126c399005a0c3c12656a180460054078569f85a25a2c14b569d8f2e586caed569ba3da255493755918eba18340b09590a63b4c7415856998e621f92902c15d24094c7620483ed2639568e20395a2a8030f6ca005697ac9648c46e3569187d25a42b4ac3892a6e3792b49d52d0e3d5a464ac895f2c1e3b42b47c20704120a62b3fd67f199d5a3626485370a555a2e02280f0a647062c9915465861e0dc2902c3e10c2a5194902568987da10c29fec43b27f95a1e69a85791a615a161cc836e97c30ee45f0568381fe3012b40c0ff1bd559fe1c48d08a833104ca0c442d872a10b2b3ec6db0d25552e208954aacf70e8421653fd80da4ff46e74de981fe37a2158c2b1179559de381829eabab103c12283952cee21644ae8d7f2b9a1dbc39895d4acef0e542028639064e07c407d81812cee2c629c8c4130f2647963fd87f28563327415891e527223a928f2c2b123ca3a944229679a3da59d660d960519e5479663291e52ce959de1e38d60a3cb34241ca84130f261fec12291e4aceb31941588ea5108a306c6848395081e597469a5673ab622122b38c37f0712336ab07c3e92c1d59a61878d6085630ac4b348bcaacdf0dec679566d83961f3420c8645284a03e417781f929d2069c0a7966b85c20f4ab34cf211a123c54b33d657107622741c48426accb3c546848389220156f61ca80aa8563319415895bd07421eb48f3c2450816479aaded32518c90ac66328c9d1e2a0e84ade82b117954c8e201877b264615e2158c2b106fe33cab31c7310ede1f92158c3a11d4a47640e083e719e634d41818403271a438c15883b2acc310147945317849e0b9a1b3c36705cd1d863b09316acbf1e4c94e82e506dd59768f6895526720f1c937565b854a48bc4ac885324dd59660ae9484ac1f20ec8f89205063a47f2453d60f114d1d963b287611921595e30a8de4acab1b747ae560fac1e107ab25c3e10c1e05940e955e5913a52861fd8422a45f0fa430a883b23e248ba937c40524dd51b60238174a8cb2124427888912a60c843ed820f0e260b4a755c4011d5548be484922f0fb54e361f1938d1d494fde02b9464a71b05749aac849194f2224190437d86fa329c1c38cda86fb0df41c08cb2a45b102421651e3802a00740504f158136333a787c053258d3bde027804d0675354e0908fb49a8b502c69a4d0b980a061c66d4c918e723bda646c199104d320e008817698934b1cb114c27867e014c19e4bf985ce0bb4a8a92fe97c30bb4174807926291c1e00d801101e5116e31c840503e10c9e2028f148137026c08b845b064e1c1a22dc09b073a116a193c39d01350b0620a82c08177187428585f50b29026e1938317022e026c7908bf90fbe2f8405d8557250e43a25fcc3270136592a5f0cd090137026c2ebc41523c50b06a6d811300e207d2151d375083d026e08b82a305822f841c8845b0136175a5f0c2a3081e2fe45f0824524392f8616082a317f20c9c790840f243a093c6138be11835309e08b83f329b648b25f0d38d19062f846244bf98582116a5f0c089184e045c8718fb5071a57949fb8bae858354d4151c11705820a8c22d870781360e7c2ebc45b0fbe0c9c7908317022e3c3ca36445b864e592a161c8471aa50b061ce82a399e6306c5f083f303921c1c1f3832719223c845fc84170f9a070c2008d09084a0b0c44d889d23da47c422d8d250c4207940f180b905820a8c1e9832b0be6430415a87db0bae4b025f0c70719222f8460d470799222fe43ef8327062e045c64180bb0e0d2f86200960510a647b441d889b1d4a2ebc1c18d528e0f045c3838be1191a061c7db909926aa4b42648cbf9082e0faca504bf9aca2342c5fc8c0507063242685d6511002440467983270e0e3c846a283831a15351620083e71a8a226cabe8d08aca7108c8f7940a9883310466d8385189159461f5930cac9b0e1484c564b9e424c1ab23c5ed03f93f561348fd4ac8b17642d356438556035c9ff55778eaa55dab1fc5d10aad58d631a91de9e433c846844c27984e58d4641563d8316061c60a563b8e6203ec1755639833256b2b1ac2f5189158be0b6962d84560d02b13d3890fd15276105949cac4b45cc8a582bf2049583608a960cac470cecad28230ac430c243b3876304a122ae3e888aaac3f2554b0f87312b99587e20081c323da255478a834f01f6224c15182ecac3706640c9802cac2b57acb09c07d05cd58162008f28869f100c31c8d7f069e07c27a2c7cf1e8957fe026804f068157c663295ed85ea3272af5c2ed05ce1b8c9c152239f7e) (q (ReplayFast.packedGroup 6 0x229e08b91dd1c310df60d5955b05910b8616485ad03564d841708eef06fa0fccb36437d98820e8c87142e18592106432281f9284a06ac9b080f9151a07243e6837d1e421ce417083f523ba48841e98369029e538c4d48a3f0cfa1c9243cc39f28050df61648d8303564d84546966d07e60df49c645f3843a51a21d8c4190b5a0bbc0d3436986d221e21bed6710be632ca125c3fb114d07b654683ef085e106432281f906ca509407c81c90f9a21e4b3541ab8592105c0f68257265a3bbc08b95ed07620b24177824b06fa43c43f882a50e762f146798f1521a20b9c1a8909700ee4bac0d54f159dde53949cd909721ce16846984bc5822e07b412b8eef013602247da8bc505ce01bcaf48114978b0d84127909724c2028487380470b424194664815d17890df616482ef0f261dbc549424b84ae3bbc04d82c9022e438c1be8793253a092ca3e8f15217e1ac41198013002203ac0248115201a3ed408c903a9e2b095c777825b21a20b9481d9683070e3c52a3ed0e304ae1f2c875827f04ea3ed4a3e90beabdb0b2499681ed04ae2a342d6809b06fa3bbc9c6c7b521c54cb61d882c9081a5a22944c01300220452902d1e323d5408602480a09c331554996904295272a4c6844d838b5a0b2243cc14f0e9f1d3c18a43b183da026c667838b03da57b412b8bcb199e327494495c507d24e34060884b076221e2411c64310450b261648d3485470f5c1fe8387054535161fa90208593026c1648cce93870fb4204965a859357c408b8e1905911fbe30f83f501ce360a164c2c913863bbc684966717950b264e18c65071657c41f682a5081255bc6798303080648145e59361183635143f7818710aa08dc164568783ce538416855f1938657c4879565d881e5972ae2d68718c9551eaa395c5268a364ca9880baad0f084464e5611842242fa4e1c2572c22270c04d960d1386584404d8ccf19e60f5ca50889b113a25548f896870136333c6e385c51a5959fe1fa80ed20420b440aa820f064159be187923aac230e644e191010836026cb3f4e19a3ba3862b06d66f199d563e1ee87daa47b136c68847dda47a1f724a4c6e5129151260b0920ca8772154447931ca6c30fbca1d531d86060dfca2447dd87c61f7291dc3991ac10c8e1bf83229eab172c2ac49c39386342254ac40f048a101431c8d6126c20dba4e1c1ed10bf0fbc91d41ed83da3192158c3891eaa3792125c1170aaa4cb487441ed822e0ac4125969d03da2b8c68483dd15290b26447835283db026c667824b05625a740f682c9284a0b94684809b022e217c5e5861507ba33cc1fd969490bf509408884170c8a07e41cc885f0032270c9a0815d246f0e24833485f882e072c3e683992b764884152961b10be0874b4f42c99a120f743228417250e48e411b8f1503f206041648cf290bf105c12292870f260e64b4295bb062248dc64841ed8562092cb4e885f03d938662aa932d22512ebe012801f2c192b8e20b82a5048a2c64943879307325a141b9820d00ee3864b554a959ec2026c6678c1b2c2233ca0f6c1ed082e026c08b8a950fe2333c5e58ae315ce306cb55931d19e52a5620b82ef0ede1e4c549cf610136333c60d8d3119e63ca4181837b0322563a0f6cbaf0c2a026c659968315262a5420b81172d521fc40f696ab882e0a941228b1907325a141b983b7062201dc6489315043e0b42b54c615013632cc3c981ec90bf026c158824b01f22a346678bcb15c62b9c39c8645082e217c10f8701284a07e4172818105320a6c1bc80852cb15a9611982d4914f0dec4534d0b8c3a142cb52850899b70b443868c058d6e1c920f6cc0519b6100468581ed25ee3792b53c7930fed5a9622c8556ad3b0ac4125967918c95a461bf8354acf71fecab7567987da5212b32c61d0bfe13bc2ca56538e260b52b15c1550b294d561f0815d26aa3792b13c0eb05a1521620687fb2cf5092e1258d34a63b0dec1fe861507c205740c38de5290a211441d91ed113a07b408f841e84973194158931d0496026c66796271a1259bc1ff83d7084659e444d5627a936306ab08c37b26ea108aa84c4052ca55336188836ea937091420787eea50f09142079238a1230ffcb13456f8ade1d4a290c7ad0a410b2618182c88a431ee43a9424d8aae44a2125c2b1263a0934400824b0a424a1c14790908a430ac498e824d04960b544008415293648e438685210e7a1bf487990e1203a433c898911d2c5658daa4dd66505124246879901d024a3f22125c3d5076e045c165824b21214e7e343868d0e7a5272943c8012cc941468289185023e4002848c09b19e6100c6678bcb1a122fe630a9694849709141cc824b2d4a0a64541d39f052d0b261bd9610849b0ac498e809b049a2a0c16482b1054a487c20a8bf924c60b9c38682490e792fe640082b1054a0b4410f921f082a026c08b90910aaa4cb43929037230a1c340928bf92471424615281cb082a081c10e8a3f2d22044c400821f29361c8491c969d0d26053c0a596aa85930ac498e824d05912a0e4e18a63152a2a0c1f083ff245e0deca66490588de4642164cae315ce200420a82b1054a026c08b89050592498c1738555265a48d49199051230a54a408f8e7b17f30a1480042c9882a072c08b931b0aaa4cb400a821d1ed60b2473d4905882a072c15882a5246e03ac06c890524c6) (ReplayFast.packedGroup 6 0xa3c12b944b2e761b24b9a8e332e6e392c1a5823cae6f0dd46e78e3aae6b1b24034823ea897095c14286f7121a4954a2586c10d925cdcb92544bae5e5cd4b9d825728955cee1428e56ae7316dca91573787960f14142828f06ea0dbc22187d10f9e081cb9686931d6a1aec7678cdf1bfe16dc3a35735850a5204736806d1cad5cce77e806d1d615cc675f806d1e7552062569480ae5f0a4c12b890b0dee39d2b96c7d10f9e081c22086bd0d255cae1e783c52e531b841745727928a50747c057258d8e1b2475c4f039e12285478157238d361a6479757218daa09646eb91f9028d5c7e03692f2ae3b0aec969571b922a36c2b8cc065129502960398049050a0292b8bc65b0b555c5638e8b5685fb1a6c17e571387de077a195c32b2a1d5c4618e880ea81f1874a078594a5e71b24979570fa44609dc13590bc86cf0f1c1b3570d82be59cc8a15229882a07e491491f2ae170ff431692ba8da71f34369570981fe14f4796570782be542cb82c8cd1841479620691e4ae0718fc20581f8ab87061c960837f2b85086601f86a704314be625f92f8ae0301c49d656ff822e154ab7ecdd7015e20b443656fb84b645829ddc06f01454ebe018826327753dd601a8f74a613017c1318090a32b1b54984491789c200f448b93aea09f4654291904ea337431c8cd96f9863e41fab7bd0c121a609747db56f580860862b79c41903f1477e1ff863123be55f2abad5752b515716ae28ccea29708441c5914aade30fbc62056efadde2d5429f8b56addf15142a18d109907007464156ed98aa022c58e48238816208ab75c187080251a297bd50b25ee07c2b74cde525ee2ed2991c30326455b9e95b8650adcb1b6c23b56e3ac022beab05c609160556be6e3875d2b5d479e1ca91e6a43b0e4c90e4e0b84ca382a397c1c90e5d10be1f7842e9aab0fcc6aa428b807e0a2a2b7c3e12c150c4e189856ea9630f34004871307760b5a434c06d10d1527602194b092e352744b8418d80c6063216dc07705b54f4637e93d0adc30fcc764930b06855b7e29f8650ad9b0f6cb6652ad8c564ab432656dd8b6e5af2b6dc33d0b260ceab6cc3e70fb15b5e1f281d4adab0ed41b856d3a53656d2b68d5b5170d3dc61ee8f70ad9f006c00880f6ad9b54dc0ea56cb8c5618b43138c18ad93163caac56c78b1a0cfab62d2312b695b0e1fe8bb4ad8301f499856bf9076242405c83f105ae0f1c6ba51e99aea24241e391e8964b56d459256bd80fe11f2b5dc01b002203baa3ed47d0c9d55b63748692a00b18b4422883b23da23d40f981230c9d3e4e7c98f99024a40126a9cd532ada3e6409590429d433a8423256b98c564aeaaf8d5f10b295ade33b847caaeb55d44ae56b5877e0ed419e56b380be47fab58c3ff25755abe95b8426ad5b05340bb5675840e59d276dc3f105a63b6c16b4fcb9f960cbc7748d5b04d63ab2a68c3ff255d532ea6894caad5757fc98d56a9802a0c2c0b596229e0b0fcc782541f8ad2507ab4fc08b03755a767da90eb04d6434243bc1cb10ed5a260bb8340a9a3534413c827d1e0d5a0e76481e2acff0f6c0ea567584160b4aabec3dd2af959c635b872cacdb1c4c004503385760ae481946ad8d5a1ac419e566b8d365902b33d40308c9597e3578468977b1824302860317793a8602b8ea09f2f3e5c7eb81291fc5362e1f282f31b152e2e3158b8aa8070fcc0b6805103bd3d26a018f48acb70fcc985833f067a081c764563d8c42140ab06c20704120a7281dc207207557c69428340abdb2f646c68b6681bf037c016541f8616507aa8dc6b72a35579e31695e703dd57a66d18594aadb354c08f81231f79556e3b5833ca7673c2c20c93b303f13cf61f88f3ca9f3027c0a1503b84120a5a80ac6b508c51e6e209879b29993e4e08f811b1f25046681d94f9202a04647de54f9823a04847c9548580ea0124052547d90a207c281dd043200a049c7cc4d53a076354c87454698c5a579c0f84f1987fa3a8a197c32f1e314f863e6830927c150ee313864c9d430fc402880551d41500ea019015024a3ef2a01c12902563e4a7a4d0e91e923ed27edd4031fb609a47eb540384d6099c8b853eb8d0615c29c6c07700f253e2996c25b217d4bae1f981c924d3488493483d2a4df01d40a1524b87ba55b4a1148b181c622c28e9d1f12b693cb631683fd1e43193c42881f29e2b02cc02280f29ddf09946e74e199c1e07ca571c38d07062c5a549c08b0a8a125a50dc01b1e59229e4aa91ed054a103c93748578c3e37023a7c3b50fe510b616b80532b010df62ad85be85c30fa441d91f11212474c05c96528357026c0d542a3a5ae286a0d5c2e106fa06ac777842d1a12306c1518cce885b06ac63242c9a68a54c40ef41ab81360b243e68a9306fa105c0d581c91e420fd415283d306020b8460d842d199e1d3c3f987f10c4a1cc468496752c1a0f5c429885701fe221c40c967f2d1a34923a7c7cd082e072479083f5054a0f4c08b8c1b0e9e4bb407f88a6885b2a4c17081ab0592045c209842d15c63c82216c3ef085932ce200943a894f492c2534c418c3e0792549c2c9082e2a4c1778cb31882360e1cc824527d62c62659c2c9082e2a4c3f882e505de0b8462083992cbe0dcc1878bc580ee068a549c2c90f261dbc20b82ef03562f141708a9298830b8467981a52c7a425a5e2c3ef2909))) (q (ReplayFast.packedGroup 6 0x337c0d885731c2e4cac72152cd8dce16f49478339038e095c3e882072ada3d2c78d941d006e384c4868da124aa4b3426a97371e8555b63e887cf088655b2373c339038e0a1c3e887cf040e3cfc7b784430dd25cca2ded28f0672071c14182870fa21f3c10386c12e5a16f43738f3f1ede110cb99c6b70d251b9e0e3828705060ce494786c12e5a085410385bd0a621f443e786c50cca1adc3498443098a2aa2332cf09226a06c4b928e428b7b095c3328ef91e463c6c3628f33036238dc2de86e68ccb1b04332803709b6114c92a890d0dee3c1c79f8081036253c4720528f8672071c143821504ae1f443e782071ade359c22186e901025cb434986950d6e1aec1118d790dee243492a8d731ac617ec2f4928f1ad6140c26d8cc30eba114219cc21506723542b92c5b90dcd5b1e38a800312054ede0e38283077a0f2c25893b6a9e753cca5f53b7a76e52faa79c58f2d8d4ede2c6858f067e5cca19cc3391da7071c1438e748aeb1f443e693dc8673071c19c82492e590ce62468061038e0a0c12b857506723b6477c8f111da6088410d82fd14bb00dc486891324aa2094418809109aa045c092811f1b324ca46e843398aea1234363825714ba00dc19c8d4103664eda19cc2571da60ce469bc037091a1b1c0d98d37276f0bf4486890b24aa4b6469e88312c3a182c2ae8581099218bca3f4ed38d761f3c3b685731c130bf469dd2451a7929762ba8f2f036606c47048e370b22219a373c7cf0f9a1b9c1b587a08aeb399c12b81c705063b4c24686c700c210ec01b8d3d106215d49dc890b12264b64412961d0122162c7308e5d0362049408f8d3b099218bc3058699119e22544418817117e23cc465920b09ce192cb4687410e12201452e85d31549297604d875d14b93b4e34c848d276d071e0e38e569bff1ed47694dbd8be2110410386bd0bd21f442fd83d112923b4c24a812b0f82127c6de8ecf1bfe37f40198913104a06b40488e2d00b253ca0e3c1c7042a3542a79c5b724ed0a462428cde838f0a44b9291f71216071c246829104ae1bda779c6f129e65cc269ec69b09264dda0e3d72523ee242c438882505221b2469e82570f82071c378805f0d2e1a64b988ef31e963e0424a93af093e48246d941c79a7a1f04b9291f712160a4436481c6ae6f0b3c39641c7ae46071a6eecee51b62525c6ee5733acfa364a6eecf5f1e7654046ee567d80ae0f3c1de967cae631a5c34c8f811ec635947a553b58de64ed498457258a1a0a42b3ed4b31e820b5a148cd3d052239d2a5cc2af2e5a1af402f8ee90dc23dccb3e8da729723d5c095897eacfb5cb43708f73055e017c774812512fd34f6b3e8d3d1ce959f637e82070d6253d4b928e610fa21f3c1e283cb2e5a1a4cb3e8eb90f620dbc7a6834b150d59f6b3e84870e062aa29b4d369232959f6b3e87b11e6559f6b3e8eb4ae4b34f47308215040e35bc35886fd0fa21f3c34997250f6235eab92cd572cfb0f141e5876f06960dbc54354f58fa21f3c221967c9a7b0854376829e838f095c37841c5838a071c69e82011019512e3e885fb07a217c42f48f331e36110c4a453f1806200cc6c2537da89a242a781c91526f9392603f85b7093e49da710c4e108a524c675f8eb51d72359476348e180be2502259c7d10f9a12ca1bac6e506e921be02f84430fa21f3c3e682072e5a1a4c34a886f11c20dd40df8e4a91c31f3c3e688e090df1f3c3e6886f11c30dd47bc486f8f9e1f342498f3306eb16d43d0423da416182c470421584ae0a14147823d28963c0c10a848106ea21bcb9694bf0b1e24c477e97371c7524c61ba886f25be1224a7a86df2e4a1eb4378890b23ee24c47588f0d2e66525a498ced500da23eca4b8e4690df5c9443784851c6e3ad477c88b323ee242c3d397230de121beb928e20842b3c0ca25823d09020a3c1428257042a5c9443789311c433bf475c8e3b1e364fc44594df18cc210ac4004ca58ae61752498c4851ccd21be2f885f70b7e01241de83cb0d7a52fc23392df0ae6163c19f82351a8a21bc7898e4b035e3882437c3bd07960cfc1e2836d10de3ac47198efd1c0a0d442d08ca502ba2e82437d72510de38b475c8dff1d9e0d342d0831d194921be1a5886f1c9237c471d8699063a1d0449892a090df22cc43788eb2e621684b9bc1af1c195cc61a581af194a1e143ac8e1e842b3c0ca25823d051e0a1412b82152e6136f635e8dbcae6339c47308e851c4e395c24786c51166399c8fb92df121639fcb97c6990de1085603a8285079e0f1410a82e8a7e347dc34d93f09e0708f42409739050a0a3c11e944b04ae1204024972f2e6252fc96885b90b1e3c0ab98ce67090a39b2b97c48100920f141e5972f06de1d1c96881a51e065cc4b9ad7350912123c78d57359e76121478f57318be20f1409c91f29e075c942408049079e0ef41e586bd297e119c96f8573067e08d407282d70e262854b9a84891ece53d478197311d7e38447b1834b0e824f0c18e8930ae6b0ef41e5833f078a0dbc77e8eb91e9a38347a5834b063a32a2b97c7ad1d1153d634b86992e463d8c50a8f8090f70bec43d887f23ee243c6e786f10d323b3aa25c2931ce908f614782850526095cb9791f7047a3c1c761944b1c8253d479f84ad2e565b72a7ac23d0526095cb9791f7050a373c761544b80d253d211ed72f23ee) (q (ReplayFast.packedGroup 6 0x23f48fb86d1123e3bbc2868d5b038e1f8c718491f844a071c75a8e2d0fc6355c0308ead006e1bbc486891324aa209413e809118aa114c08b85d309aa15523f1c049097e4d72375d2550da210ec13e961d006e319c50f84530ee21c54481422b9bba08ac33b87d50fa61b443b78225038e1bacb9187cb0dde243492a87e11f223cdc1488e228fc3014ca5146eb88da377411586770faa1f4c3b787310dd61b4411281c70fa21d54a7087c11e6e388c78b869b00821bbc486890b24aa4b6422988fd09aa3934392807d1f0613846dc92f9295a34dc6be47d38f9a198440087c70fa51f566ee8e748fa70ef41e2842a84571f443e7820704561a4c3ea87c1038e377411287d3097e2aa23eac1c7040e1f3c3e88693003208cc4038ddd0fc21f543f1896d0fa51f8e1128aa9097e1f1c6be47d5838e1f54511826b0f8e0e4c9c18ed48fab071c6ee87d48fc3071c00c8233062e08947918f770e82203c70a833312da35bc0e387d5810a1f4ea658a228457377435d86b70cfa1a543688225077a17a4103822b1ede3c9c7c086ef121a242c92a92d9052223f42918e171c86378c029814900ee00b40598dab007a11542b981e5258d08ae6ee86bb0d2a1b4421d8225038e1c241158f231e5e1bbc3a0890d1216240c96c8201154a287c47e8eb5097e38dca7294ca84571c246ee86bb0cfa1a54368876f0a6211b421d8225038e0ef42f887cd079617dc10387d30b2e16fc3ea86610f8e172c2e28aa51a36344c68c87e10c1a192447a91f11b8e32fc11582292b4a3124647871d2db2344474d872f116a3b2402c84748fab06043b787cd0b9617142e487cb1a3631546898d1906f253943f0860d0c923b547bd8f9111ee09ac2bd959a8fa71c2435d86b70cfa1a54368876f1bba14c421d8225038e081c4908d3f1eee1d044e287e10fc63dec33087c71e0e3de40298e33116a240c101820515c21f4c3ea891f0c9138ce47e85231c82378403b8149147e4cc24e2c7410f9a2bac6338903126a3dec3c087c7070a3c1a490c7090da210ec1de86ef12164b6449089c5100a1d0471987710e6d38ce68b961d097e35e24e2c6d10dde243492a800315ae2a9441884550ba6135438e8ae10aaa2904b83921f01c22712457c4d5007a22bc2294ddd897a1ac40e383cf078a4ec495182e89a9b0f3c1de8d4c9acb1bec34948678fa21c92112cd65044a071c9fb8481297e4dcc6ee422590ce08946a8ce6d1aa2121c7334e27838e17ec2f485051652140a6eec3bd07961da49f94d659aca39d26b5d2e91ad6123479d4d6590ce35942468d509acb08947364d4d82760b5a52ec5131bcd219e43383c500de01cc1e782e693733cfc79184831ead219e24081c72a91090e10093fc844b12041128867038e012403a80a6844b090c19c82251e4624c619c82070d7a55b476181c71b463ba413194b8844b090c24084951372089413e826b12624d8c75a4931840e1af423cd56d1d590896221846d038e1f442fd83d10be217a410382251b461af49fb972d250a52fc157956d12920c5c36086e109aa15cc4988a5d1ebe3e2c2c68f870e821d7c49491f726a211e47234a5dae5a1b04378805f250a13540e38da3055e2434485891923ee4d5c2368ddd0be2110c10385e90fa217ec1e886bd1292359489a935108f2390a498c9311d961c24b49933c844b071c78f8a5d1e5e089475a939b0102365c1a3938b0b2e16d47958f330d864f2a112c6c900be1bc448591f727860d1c23c82251c6e0d447994a5d888611b43e887cf040e1aec3e0956d0d26512c77c8eb50d823c0a4dcc24308da12044dc97230f723cda4dcc1c727ee52fc3b4973090cf090c19c8481038e35bc6b193f7297e219c34c87691af1219e10382431ac61af4ab68d570be2110c2f487d10bf60f444a48d7b067235bc24094bf0ae65cb436081c727ee0c5c2c68d790e821d7c495890d0de209946ad4243840e090cab687cf0fa2110cb9586928ceb0f3c1e282e884871b9c24984810d761adc34d8439078a0f2ca3c805900fe020403a8d4d1aae35cc6bc86c9096635dc38482431af61ed41b68224848708043a083510cea21cc12146e7867239d21bac3cf0bf60f2c2fb8139027602dc01693ad26ba054a19cc2070d6253d2112c7cf0f9a0dd210ad39b1372365a0e3c1c7042a12049b19726842b5c9c0e386e9042a4a3c14182251db23b9493d86e6844b081c0e3956d044a087c04086e906724a3c141825729e23b4c3738e3300ba297437b46e78362389a2ded24519bd0ce673382150672071c10386bd2ada4edc79d4215a51e0ce40e38283040e16f435d956d1dfa08543738f1a842b081c0e385bd0d7655b419c82151e860a1c79f928f04ae1f4443384d509ba1cb41678da090cf1a6c01b942708a508560e382870672081c2de86bb2ada14c410a85fb0bd21c4c4338503098a48f478d4867a51e071c19c82070b7a1aecab682831dfa1b9e0d88e3b036638342c688668b7b4a3c0e38283050e095c10385bd0dce5c9c374956d2e5a1a5492f97330de6243492a92cd1df206c471b57339dd23c8c720812b006e136c02e882e9ef33ddc7918f791c2a5c463a09710ae4f0ce473652cd806e50e2373c339038e081c37386bd2ada39b2373c6e70b7a4a3c0e3828304ae4b3435b822504463c247938eed1f025c9c48692551a7a) (ReplayFast.packedGroup 6 0x9843e38f06928b37846e682651b91201e36390388e7f01bc0e3896c8b7b144c0e284df1c4e08943e887cf040e11347bf84db0b7a3dcc3588ac11aca34422dec4df0a260714713844d1efe136c2368225038e1bb46888515098a379c02485bd0cee08c403781c7079e0ef44b682d68b7b1bb40e2846d044a389c68884c50696071c2f885f71de209ec1328f0d1d9653949ec85bf1c8e3e2c2d08d2289bf071471387d112d63c8c3588945038a3c7c2de873f12d63c8c35881c51e3e389c3e887cf040e1b5c34988071b3a137c5604807838e25ac79186b10f9e1f4436b82e51d6a201c1a58edd04c6358c4b6c13520411cfe0e2873f1e3d25ae0e28f1f0696144c28a8f2b1baa0b9475a82651db90d2e1a58e66928b1c94793473f8a2a37522dec5131e55143e5118d64869707147138225038e1f443e782070a1e16f4358834b09b62844626434b8b7a0d2c0e281c70f7a05542f485f70b2a3d8c2bd8c608b7b143c0e28e27038e16f439f8f568b7b143c0e28e27038e16f439fc4db18bd16f6363834b038a08949fc857b1ec61ee47b5450f838a389c3e8850f180a3d6a287c34b038a389c28789450b7a25b469b86a50af611347b7896b0e7d25b60aa81c7077a17a405c84dd03ce31640af8b7a8b7b0d2c4a282251c560bf42de8d36928b1ee43de8f7b1c563e0c0e38b291b71143e0e28e27044a071c62d81c7044a14d42e885cf18a50d2e0e28e27044a071c1a58aa50a1e137462d450f954a071c4a2834b038a389c1128c5d038e53842878bf10ae608944b687e106661adca988f6f055e3bb4714890d121e495443f84510a6e0bea4b6c1c729c234dc2878bf10ae62c6c2e8896c96372c6c6b98e091edd2c6e11281c71652351c58d8da69a6f071c7c08b291b652fc634d86a51eed143e2b981c729c211b469b8bf10a1e1cfc59486a51f012fc6a528225038e17c41e287cd079617dc261948318ae4eb43d885bf00de0dc462881fd187a2fc43bd8e4a8e7f08940e3850f165235cc7768061006e4ddc095873e9a6f08940e38c5d89b6316e2e88c4c963734ec9dc4a11942235921a5c34b154b07147384511807a3882226c7d118090d2e4a281c51c4e1f441a584db09ba113435885110e4a25ae3588225038e1f443e7820712d61a4c36b8a1f8a263dfa4b5c4c31419144602981c728ea1ac43e887cf040e143c5948d731dda04ac2898f7f0dae1a4c015896b01c205da287c6b10fa21c946d5444f8a2636ba226c4dd09b6071c11285110a1e313c226844f12da287c6d38d4700c20bf4489858b29dd287e0e38a1e92db071c1129701143e36646d38b1b1b11143e26d84dd0a22071ca708053038a11b411284c512da143c963817723c62a946cc8db31b4e36243528b1b80d606fc28989c51b220b946d74aa5838e2ca409a85151bc5143e26e84db038e014c28780a100de271450fcb291cf1271628a8d808a1f071ca7080530bd2143c33e8dc1046125b602981c70bd254c40bc817b1b82478a288c1c729c2071423682250fc20ccc35b95311f0236ac4e284c512da03840bc434b928a0714713846d044a071c2f48c4d18b20d2ca528333098a54c40bc8dc112d90d2e4a281c51c4e071c5088225189a5384029846d0fa21f3c103834b0eba30cc2e585d318b63174b838b7b0a22287c26245118ba63174508850f0a7a2c6a287c3bd0bd20254b2d80cf03c90d2e4a281c7038a389c306822529c21f446a0834b1eee143c6028f808a1f1a6c36386f3121a242c92a92d928720004288850f08ea1574a3f920c86973c440e38a110fa21f3c1e283cb040e1ac434986dd0db20dbc7678f8f069630fa50fc6b11ac925164a28a1f0f8e388a4a2c1c51c2217a42fb85730b2a1ef43e08e151c0a1b1c4a28e131b09251634d8225038e2ca470b8e0309b6506c4a24a1f838a389c7088a1f154a1ee47114aa5838a38442368225038e1f443e783bd0796081c70f833f138a08cc00c80490d26131428986d71c35287e0e383bd0bd20f2c2fb86b70d76569470b8e1f0b2a136c62c875d18651f566b9827d1dd908f63998a1f1d363182115c3470b2e1d1a0e2cdf1097e2a946ee94cb1bba34fc5528d370eaa1f2c3ea8699045608f40e28f16847b37c469f84bf1af9071636382250dea242c96c890d24aa244c7338061087606c411e80371a725c940e24d3f9be212fc69b87d50d322a9411582250f5a350c7998f131a7e35ec17e890d1216495496c823c9be31f54552822b044a071c7448c550f5a34fe789827b1cb934de69b8e7e847b1b1c01b937703625874229855d0c5e132411e4d3784561e9c7424aa584561ed474249c5989e1d74618496d80920ccc8f1817a92871a6c3a086ef121a495469e845508a25b1c6b94921922e369a48fc3bd078a1f346f848af86de099c96a47e380da2502375c76f038e0ef42f883c50bd21f341e582071446319c6328c6318c25c1c3bd8b811886078c1b7837100a601f4914933084571f5411586d1044a071c3e8891f1e561a6c3758f7f16521adc39288af1b5d1bae34d86d1044a071c3e686ef121a242c96c88fd1c8e1f8c6bb86eb1de1247e36882250fa21f3439e86e3123e242c4908eb50d361bba490c6d1044a250c377869b1db9247e6ee8225038e47dc96c88fd123e1a6cb918eb51c6e1f047778dcf0fc63f6a48fc22525b2)))) (q (q (ReplayFast.packedGroup 6 0xd8e0e380071b462c7407294d318be173429a8c64847b3cfc0a9c5131ee50206003802f093e054a017c0850e2614c400381c727ee1af46d18225079e17ec1e883bd078a17a41e58207250a52fc28496c90b1a039419f802f067255b40408fcb18a900be00381c70bf61c4c29892851b4617a428480e5044a00bc04081539dc2032e2898ef0810304ac5aa402f800e5cb437186d7297e17ec3898531250a5b241128e751cae37dc72e869700660712003c0cb000e1ba4a61400782a6032c19c8081000e089411e8f231dd23b0c01b86a109b604ac0178452847b1a5c11e83751d6908f60038153010208949669255121a38fc11e827f1d6250bc3628dfe847b08940408153000e509c966415381960ce40408007044a0d8c7938f6f006e1a6c0a98ec71dda071613586c902564ed20a9c363040e1f3c3e880cb088607147bf86e10d261aec7c080811e4e00dc19c8f6f000e089417281531dda378c095805b012220944898dfd226a1ed433241c586c63c9c06583391ede1a6c21c8225038e1f3410386c3038a3b1cab686bb1f02054c9fa8c5518ce24349e285c3047907161b18f2701960ce47b7869b0102089402f894b1dd9054e0a980cb067202041038ee91dda09ac35b847882a7032c19c8081000e14c4713827d089a3dba040c0070a62389c0e283cf077a081c04086b106723c6c6b38d9f06c63d0c16b84db08663d1c39f815288671f443e786d715821a4a040c1c5010239b20a9c5171bb1020600385311c4e02040a9844d1ae50d8e00385311c4e113210ac26502524bd2040c08102a701240e38075095a029a000d43900024bca040c1530886001c2988e27044a071c3e887cf040e35bc6bb8d630d2e1b8421c84db0d261aec6bc8215285e24344859255126650e4228800300023a6c33780811aae252c6ad40818dc24e6c040834724c2165c2da87851af508566b786c90d8a355c6bd808126f2532c62f4153842a356c00382151ac6136c21c8d6f0d861a5c3988713088614c47138225038e0f3c1e283cb0bee245c6a38c5f06c60ba402794cb00f6494c9bc89710f82054c6bd8d790666250c3ae8cc286c71cc41e783c505d9085610a80490e62071c1e282072ada48e4118434b9c0254b49ab421580ea19dc9f34007838a08940e38e71000e1c4c10a834b08663cfc7918d6f0d423974409892106c510ce0e386b10672359c2608d9f276235340528f46869708540e2834b1e7e10cc3e28f508867071421986fb038a3bf435881c70fa21f3c10386931446071413c8ee088673bf43588225038e1f443e7820708661a4c7708279141910ce77e83c507961b6436e8f4d115e3ae21a5c6e7042b07141a582151e3612cc7954215869639c410a84328b7b01c40504433838a39b41b184b31aed0d8e25493df1cf9085673881c5042a0d8c3e38f5086c7071477e827f1ea208940e38c550cc2172c3d685d10dd63d3210ac34b1ce2001c11281c7042a1f042598f87006e10e434b87cd06c63b2c10086c904d6017c71f890d121649548fb84a50f6a20c49e18c571f161c543bc4363a7360d1c1b18f8b0d8a1d04377890b126612943c285971b2d0dd6135805f25e508561a58e71000e1a5c25984a50dda08940e383c507963c3413f837524f608541b68e471d9630f41a6886e86eb1ba43728ecb11c23e2a052c0490e62071c1e783c5014a4a34178434b9ce2032c1e783c5094a1cc49b182e8819707147364007838a08940e383751e363d0c59486b71b423b8401e85bd1e7e001c6b3804904660c5c065827b1dfa10cc1998f4b06963832065c1c71652368401e85bd1e7e032c7a38225277a243492a866a8197071c0038d672a360abc5948da1007a16f479f869b1dc2089422684d5106222b492a882d121a02bc6ec82e51d720994a7d4007838e2ca46d0803d0b7a3cfc77082250fa21f3413e8125000e4ef47a3844d27ba135475c8831005f1e1c98440078d36071c5948da1007a0894486891324aa20ac412802f08aa02441578573000e01740658e3b03a2057c7878e0c8b7b3b840e38b291b421adc11287d10f9e081c43385bd1ace04944038eb90dba4a8c34985491331201e09287d10f9a098c02f9309103e47dca4b896f1e8d16f60e383cf078a130472293b105d10dd611281c70fa21f3c1038443067216f47918f6f16521adc6d3956d0d263ba401e8ec30d821f546b7804900ea12a41ba94848fab098c092805f29264c222dec2070b7a201cab686b726c612a43ea48079cba137e1328e56805f08940e395cb09be00bc502466b9062135422645bd844a071c2528c5489bf1f44b38434b8d36337c40792550cd650aa0e2caa50fa21f342de896f09be071c0e284db09ba0d2c7b78b291b4d0d2e2de84df038a13740e3896b06962ca44e2434b8b7a137c0e284dd128907162de84df06960714713846d044a071c508896d1dd23444262806f204204d47bd88071b4d28460e28e27089a16f42368225038e0f3c1de87cd12da25ac05c82d714220124919823094231314688496d8fa20f3c1e287cd0e7a1b8c1734945869625ac28a86c7044a071c6f189451b9a1b8c13e827b1a9637449ec94e51bda36fc9b388fc92d70d2c0e382e512d62844756827d12da355a508c34b038e09ac1328d5b12db01bc4b6496b9b2a09946c848078a2a201c6f082e51d86) (q (ReplayFast.packedGroup 6 0x7e2337c3eb06120e3c6ba465f84360b521b1c44d0c2a10a4337865f06c6110447a883b23e212cca85890923fa3abc0aa80b90eaa1c4c05d8ad08cdf0d8c33788f5107647c448484e11d5d19be22686150851197e226865106c62aa447a84b30dd50d8e55485d115a2113430a83630c52193c32cc8f5107635a21b1c44d0cd619bc1b184410cb2197c7338e65130119be2209104889b2aa41f48615089a19bc2e585d30ba22b54566855d0dcd197632e865713011b9e8a1815f0dbf212446a857e8cdf185433785b50dbd19be30a866f0dbf23d436f466f8a62110441d8909017247c475787130a0e35a437544dd87d610c2226caa909ba14c4373866f089a185436f88f523e23abc220883b121202e438985070dd71744557466f8a6217343378aae889b2b3455c861d08991b9e55486150d161a1433e868f096623d42e985eb0dbf18a432646d987fe108a337c619089919ae34586850cfa1a3c2f546659322026c53145b587d2163641d91f125de2422288c5351581137626e84db06e9143e9188eae896720ec8f8950b0af647f2253c75502aa3baa23cc7cd0c7a2602227c6611d0e198432a865b1d122602226c4450882581c28284338e2602e41bad2c91d5d0d8e220910e86bf17d4aac435b8af6115a1a5c0410d5209b4253845686730d7c1ad433582c205745be423d986a057c5ba422580e64eb210ac05b0242125404841c787de361a0a9c4dd1845032e3508510814b1454823408180861152017c057000e3694a734007838e001c9fb83bd0796020401784b129e50206040802f805e39c2040c00701021f4422087cf0d7a4bfc3e38f8d044a071c00393f7066a015c7a084b10f8e4a1426a80a51b460abc7c88f830d320d2a052c0072e5a020436e8e74810300bc00381c71b4659f404087c91ead02063da802f038e001c6d1967d1ece4fdc19a8f630e823afc7728317044a1a6413294fb121a242c495875f0ae652fc24f944d1e7500be00381c71b46015c298802f09724a1405380a900de03940a0403187d2484c757402f805e001c35e81c7014a00c43f08081019624c4003972d0d8208940e38f431e7e383459486dd0066368477087d51d71032e04081c7000e00c49fb8335014a5cb43608da3055e032c7a586990b1a3b8413e86f117ba243a065c207000e1af4ab686ed010200c40e393f706ea032c6de8eac8197001cb9681c727ee020410386bd2ada1bb41ba858d0be211042f487d10bf60f444a48031066a029401786c1044a017c2598091104a244c7794081838e001c052802f1b460abc35e8225040e35cc6b38b29067255b46a38d5b1ade08546ab4031814a001cb9686bd040e00c42268d6680630294003972d00621ba473640318b1a02940e380071b460abcb96803112623cfc7708efd1d721b5c13c805f12fe3d1a018c58d014a00bc003972d0d8208940e386ed2996032c59480811b423b8475c80310fa90206376858d000e5cb436081c71b460abc35e8441044a1f442fd83d10be217a410389490dc202041b181531db21f54758415382a64bd4756415380be47fc77a897f1f15032e0e380071b460abcb968f431dda3b1c370805f12fe3dfa052c0cb0b1a0184003972d014a1f4422087cf0d7a4bfc36e802f044a071c11e94cb02a6144c7bf8b291b5e1bdc0188f24847b1f4400384410f9e1af405292ff0f8e144c7c640cb8fa2001c22087cf0d7a10cc052c0072e5a029411e8ee90dae032a11ec225000e5cb4052823d005e1b040e3844f0dae1b7c7b78ec316520d8c3ea8da6889f11e400386bd038e08943e887cf040e098c2898f730a1e315211ecd6f0dae08f2052c0a5047a1bb4003802f038e4fdc112806106ea50842c680910062113c5948a1e8b1b00bc0e3812b024e3bb45948d9488f3144c76540a58dda00bc003972d038e4fdc11286df014a01841ba84791d8e3ab4594812b06c6533a23cc1c7000e4fdc376837500c25cb436f802f09663974112812b08f24c22259c6ed000e1af411281c700660d8c59491351c2e47fc3f08f0888f30894a104363800e1af411281c700624fc43f08080814b001cb9686df005e1b040e393f71b460abc1128d731ab6355c6bd8b2904ca01b46a391ff0252357c19a887a805f001cb9686bd040e00bc052844d06c6359a226c3cf078a55b4b944363844a00bc1b180a51ade1a5c6ad844d2c82355a226c02f014a001c35e84410fa21f3c219d2ff047902960e380071b461c4c1e783bd05ae029439f896c814b071c0038da30e260f3c1de82d7014a1cfc21940a5838e001c6d18713079e0ef416b844d014a3d1a226c1c7000e368c251948501ca4a12052c713038e001c6d183cf077a0b5c00380a50946071c02b85171bb201bc09a80a0814b071c0038da3250a03940524363838e001c6d18713079e0ef416b802f2e5a0ce436b83630976366c07280a88867145452e43639ace08f62898d768103369c6c88db72d663662017c0072e5a0204371802f096e071c9fb823d08660dd4632853d0866001cb9681c727ee00bc25b80810dc60dd46d18713079e0ef41b182d68867071c0038da30e260f3c1de82d72e5a0204371802f096e3ba4761812b04c60d8a1bac085079e0f441e294cb04fa3f2a11ec5d3005d0206003802f093e12dc38981c71b460f3c1de82d7010204ac1b1827d0479) (ReplayFast.packedGroup 6 0x110c220898103c6260c49841dd888e110c32085bf08261fdc3e68647088a0edc1dd836f0b5e13dc55781dd05ca153c0a044f78cfa006449883f70c46039437584f7048a5a92375c6eb088611048829111090a447a4d6c7cd0d0a19f40158021003226b41da83bb07e629343c98393136a4a5c0d192c30b8a1ee40bb8a79068126b6332802b004228644d687cd0d0a19f401580210032104c3c98393136a4a5c18481a30b8a1ee419f833d2c2e29e61229466949b19940158021135b068453889ac943328641c9802100560684538866b004200ac0d090a69433199401580211432104c0d08a71004200ac0d0866b149929c622184470c821e442df4a4d953642641c18a86943300ac01082ef034626d44ecc6651359274628889a0935b18a44fb89d123de26b24e8ca9b137b25b454349ada58234fc1fe8a70934327dc54d8adb0c0e2072332c40d0ff613743fd80ab081a1fec015802105de068c4c6885f003205d4342837907424e0c4e88a190c5226843328a7f13b229e4526818907c25c324d0c9a1135e26b455c89bc8ccb19943048a6b02ba0c0c9aa905704b2415269fd2c1176a29fa4becd3f12fa1fec54d498d881a1e4c1cb8371076e59ea4bec64712fa155c4578d3f13ee18b454d8999081a03fc1778adb1bd647b42e888f315a2180c325497d93ee009c010811512fa03fc457904292fb22bc69f89f7005600844be840d0ff60bbc0d1898d0312427a69fc9f7133234ee30397089a7318241ed970a9087210c07c473f88821cfc8874d37821e5092637d28b01f115164cc8545155131762468fea98b71f0c3d88a8c98b30e0c84c4c53876207e261ad14302be4532611c8c511f130161d896f297e311bc292481d903a5b0a5eed2b7084528ce0e58a3296fb3a4c6a74b758c962c6e466914295ab178c2ca4a19805600642208447073a1f043da817514312b3620c82ee943316542f191e493a3274430389a5140e286420096e9140526c605789b095730584ae14aaf839218844c04aa58c3a1652531c18b2e192976003946694671f34a9f48db82ea16522c0d64b11b61602518c44b20d1288e3ae9072943f112c8824a11830e414a502c6370386157451896c293d7188407181e692df0fac4b749c58c4257424dac309082631ba4c8d0f71f6e123487d442187c610846e3497f9352377a423c84703a525be184838f067d25b61ee943e92d70c241c7840706d9258631485352579252620595c68e7f110c88e873f090a44c24a2c39f04360d024a1c8cd0ca124c605789b492433f2412e90e0921f5a3492c884491c35234b7b48af8a7a2662456c8f523e2371a43dc413243921be2a1864e90cf18acad448438f563c2a416c1c90c3611e240fcac10e3a291a409c02100324c94053480f881653b2403c2930e091e1e20492e68ef31a8cb8e46ef8576051a352c7a301f11a3e2f181e28cd72a1c332c187031627aa2f5c62d080251f22c8c18920a5143e05789ca896710548f943638ba60d8a21bc6192c0d0d8e55481ff888607fa057c44306c602bc0ffc1ff096610dc7358483089d12ce2218e6d090a1cfc73a44378cba19ac22741ff8882399c8878e650cb902be1b1848108861104377873f015e440c8829107091a3ee4259850f0ca223d441d950b007211042219103086e008400c80a3014e04e4872903f00ce02b43528a33040207fc347450f896602bc220844322060d8c377873f220e12347dc9105090210dc010801912c217ac332813921ca40fc03380ad014e1a942879069007228ca287c01900420d8c2408441015e110c881873f220e12347dc85eb014e298c25980b903a2544c2c8850e8d4b21c44328db12c6e1a3e86a8285218517ae057844103a20c5c2f5815d20d117ae015801902e912ce05784410886440c1b186ef0e7e441c2468fb9220a12040108019202204ec05140af86c61bbc39f848100421de42438485223e3efc3c390fb015e02e409d8909274220ec427906f11ea254c32891fd063a1992057c3630ef2121439f8481090e3efc010801901460d8c39f8779090a405c345867d21d602bc15782bd0e4e44aa057c3630ef21214377873f090e3efc88f8139208a43ac80b8807007a1a2c342867d0d1e02bc41688ad096623d432885ea896747c425991fd0d4a115a403c68b0cfa1354270872522551e1e01080190146029c09d8139051e0a248759017208a432486d82b92e411de61b1848108861bbc888873f222644742498fbb0886008400c87ad0f8e1ee488d90f72232029c3a086c50d36074422182570ef2431414290e721ae1e1c221802100324e84968906b035e42723c3c69b088604e4b8d90408ef3110c015801900860c6ca4f8863125a24e43af943720d51cfe221873f0f86447239fc73f09021a1433e84870f863f243d887bd0f92450489f87052202095c149828d219e4384a838043254247e4a4f473f88821f0c88746ef86c619ac3e186eb8886110437591030912441a375c483091e444a335c4430882443c241911c8cbf124c7f9450f8d161a1433e802b0042006434780270a1e2ad432f895123b2542c6c6815510860fc410d942d2421197e34586850cfa1a3c75795b50e26197c421450f888a1104223861d0b2a142c0aa87130a1e542a226d6c51b190d8e1b1866b089a113e2278e6f1ce2197489446e7882a))) (q (ReplayFast.packedGroup 6 0x2ae63e692328f67052402387b2955f001c55c8aaf1d292ae6003827504d23a321bdc37b29412abe13a825f1d612aa6639871d19852a7673a87c31d112a6e1c19508950f001c5438e951d4e0c746fd4a87a5ca0c6c18f8e0494ff1aac3934a7980e60a349d649f780aa27da538c05f1ee929ae003869d0d323a9a526d1d3113926e6b9a89b8948f09c412c8ec2946b04d42844a338256376a518c007079e17ec1de85e90a0a3572506c7c71d111a863508043057658a2040c04324aa4a04040875d042d281e09d94b69407046c45749f78b1e05ea4e5c04725a126f61e283cb0ede0dbc96a49af829a483c1da81e2885314f421449a587fa0f6c30481d51076401498c49a18712188a4ccc01905ae0b4c059926692fb006420782a5061221347b281cf29623bdc016938d262d24c61e383b9067522be1388d6c81bf006406980de90df006406d93a88e7f42647db81ad20cd08f619a823c8dd70cd483090730636419a345c0190d6e54a233ec01526a51516b4e84371f7e098c86d443784fa09947d9436386f259720eec2f9084d02be17b95e080432354461401986c6006454d802103ba26641ff862b03ba02bc52382f707b2578495c88a30c0623643288ad10ba21512057c66505f202bc0e483f50cfa23fc45288f523e20ffc21b860707ba1f6c4b684230e26281c1c487e5109a280a21bc437250e23fc45289bc815f02bc21b8607134a32e494388ff135e1a16452896c8cfb181c65c466587fe18ac30386648a1f50cc47a44f7821e1054931444187ae0e2421141ff882a55520eec019088207fc57381dd10021cfa222c643088d07fe0ff844188820d8e1b18ae68883110455485cb003213da220c4470bc62aa40ee86470882143c6e0868b0cfa1cb400c880113411106345867d088a11042a485030a0a0394393451187b61b62221cfbd21f206cc83640278a26449a00cc0190dd62b9c013802183ba2bc200cc02100321bac57386010c1237044e54027804e27dc20286eb15ce18b42218019086e193c47991ed2a5e07ca221c0210dd62b9c4be85108043143c0108027881600641f684370d0a0a94915957107423df2010c4370032009c01081150dd62b9c457844323ba155482191230a464442015c4070055207e1c792969027102491c466b81c20b422f5c1870bd51736315886e803302bc00c89ca80570e3ca4c40198b9a0064409802b07de188450681e28b9b1bac2e6854f07de55c440f868b0cfa1c9c01580211262172c0d391510cd6428a498c8130b9a00ac00c89312e2628360bd8921873a5942409c9210ba2204a4ffc40517692486adb85cd0dd658fa32ec921219d096e8a2825b04da09c412c916484b7197412d915e8fe310343f8497dab6e143a409c5cd0dd6153a2e6ca470b9a204c4ff85cd0032009c0778445088225f4b1e49ff817217343758ae72b6e272c30486292bee5b5a4ecc5132275260607d95ee902711044be85068e5320543ed45cd8dd62b9c39485cd103e593c89047298d1619f422180190882009c24089810e5228342628813218e08c41428257013e03cc4ff89d9146246ac818891722fd276621b903523060af44ec4a318d2e006401380f308862b045238999018a40bc8139641204527fe2218441237646b48e291692cd646024ecc437088246bc00c8027146a27fc270809f01e640d2409c44108862834345867d0e52260440f89d9237646b48e287c70f72466440991c894330afc15c918093b31a2c33e872913b128363e1868b0cfa1ca44c089d9903e472a48bc6a1122d2606375851115cd24c600c8027026e03ca409c31b1c5d1bae3ff86ea8fcb0f3c49846eba64a1bac2e9865b0d0a19f4010801901560e743e4839704664e0c3f247f7891212547f446eb8dd619542e988131552110c2208d510fee2602375c5d315521bac3e480aa93a3173c0bd49b18c1a15740b095ae930710440fc47e58dd61f92416c00705a11f9696b8a0c8cbb457412f91708b9b14d429c8a9c8b8f3cc4b614591a29e45641329148896718ac3f2447988064aba227cff113063fea223c10f096510dea8a8447089e14c4a8a882d086e16444e5443788f210da2c8d5150cba2b042c88aa90b9e20b42208ad12a26057c518459193ee20b401580210b9a171ca898ad103462b6c0af85908cbb545431e87cd005600840e5841903f219741d849ad8ff2198a23cc68b0cfa1c4c3928619001211e24d0c81f226d260e242900292fb1a2c33e8726889f545422784469263001c16947f7888611045be43e587ca0af40ea46bf87de10aa223cae703bb00ac01081dd0c8a106422387fb18a5111e0ee86450f9a110c2238a9b0d7e1e442e585bf15520674543896d0a1e228c55788d92dbe2b0235fca9b03ba28cc300864503961f3456d86270d7e19341ee850f11ea2abc30f91f115a21f6c6e3881f109a29aa35fc1dd0832191401580210d7d19961ee92b883bb008401581dd034229c44ec41dd8cca25f420981dd05de13da311d6c323de58ca2d7c3992bb50776332897d03ba13de287862913a2111422080e30c42141429889a083bb111c22187930c8216fc0c08019135a00ac2e2817b0f721f0c3e385cb0cca25f43e686470882077427b86010c52193447991ed0b5e2abc288854f20da449c87c9105224a1bacb8845af8cca26c48ea89f689ef) (q (ReplayFast.packedGroup 6 0x15543028e71225210a41e988f5118247c46f78713135232a44008dc70c8a36dc6754a1f8c022fec20a881b19e635bc66e8a8501c2038c69b810f088e31f46738cf503ea178c17986050a6a310ca68873105da3e241dc886f0292078a300cd6f19ba28c43108ce7143e2d140708c7d0e3a1802518ca311b422d140718ce718fa36cc8e988f49b67206c67986050c5a569a6d0cc7d1ade33746b1c2f707b24e1a518cdc123ba2d146738a1f903633cc3028d6f2e1233724a6c4151ae1206e2e78ceb103632a40b08a30903735bc66e85cf0ba636845a28ce1129a19843fc8cf50c360fcc7459525143e02e48ee8c7d05ee14ec40d494d9ade33746d0894d168a174c670808b0b9e33ac2e48cef0c363f2489f8d910eba429c654818907e63a2c5fd95250c7e358c0fb494d8b9e33ac3068b450ba6338404585c919de1d543dc87c11f924404a118d91129a429c46a81af241926b631e89ac9b4336844e288b102aa0fcc6548a318b92173c6778a3119d5368667385d319c236842e78cea9b43560c63e95b5129a235438e86110c36112c2e48cef145a1574654857f02aa3a2a6c0d66110a321442144d6f9b422fec6b7861b0c42187c6798ce719d618b46ad88f523e256d46e38c7d29fa32a26b7c85f118e33cc6b78b452b6e37046738c7d0c0a1fec67a95b512a223646c04d6f918e33cc29e88c719e6493405c865111e623e48f68955107235ba1cdc409073535be204885f1b422fec3fd8d9d19ea310c6b7960318f9287e6708ceb19ce20242a08a1e9b4f1ed43fe4da5950a371cada8ca918fa370407094e30bc6077c8f981f9020e00626c7c3ef0c3654946c781e29b430fbc5428da51b4233cc30d97032a4a35ac0f14da1881636746218da10d7d369620583ef1b5a47cc8a88cf30bc606046d281e311ee055442081b906f21afa6d2c40b07de2a146d38ceb1b6e18943038db31b4a19226dbd1f329d22a726d9cda719d60fbc30f81e302de493454280d7104633bc6d7c6072875369e1f78a850ae6369c67388ed0e5e208c6778dab8c4e356a6d3c6290c06569a6d2c53519cd36866d08b450a7a0de420480890ca223e447b8839108206ec0c081f903ea178c07d924d017204ba6d0c62906f20fbcadb810f088e339c8a885e30c0a14d40c081e30c9e0554ad888f69b3b0e8435f4d999df6590c5354d95804600746a14d91a3d600549684d8fae0635ac6d64d8987ba56542124a2f87b6030499796d6902b18ac30188151b8d1806300861b0c4233cc67385350c520f74517468b854a0b9c90f868b05a1361e31996c30312157442a88171b0b11bc2d247fd8c7a1ff420687f29b0318acad3484787b6211c2884d7d8c7e07ea40dc08b2afa206c0994d7b85ee55f26bcd1ed23a935de22c8ce09ae70ffc5fcc3d717f135c631f93a3003207e26b7c3272a9a57322c0c3ff171510d630781650b010b360c48434858f0b1c16683d29adb527c3a0885d12661e12131c263292d20be01b849100be20ba066c2bd019935ae059804d0031359e8f98d65876a07926b1c06f026a4e826afc68107260c24341867704a135661a08da30175241e3c98d5880b7016c4834d5d80f649da6adc6030c99355e3e68419241d35462ae86270b49353630c854b0cc523f647e85a12709352e09b9328803300648fa41c78032071a411c0191045351e00c96829a870064b2d4d4180325b8269fc0191e79324600c930a98a700649344c4f80324baa5bec0191d912bc600c961a95cf0064b104adb803232423b2c0190ec92b4600c8f84912f006444b4a3f803228fa369c0190da52ae600c8d8e955f0064a0a479d80321e7254ec0191b0d25c600c8970950f0064a944251803209423cbc0190f2d29ae00c9608946b00649324a0d8032567a16dc01905b526f600c93d092830064989469380321a4a016c019005909ce364805f0d3a09cc01a894127860dfca2b94fa92831b2434e8273279d247e09c928c8fa701d49f2467587264a5a22ac6c52e5d114e22995d908a917ee2c792948797173c0bc43c5ab2e142423240659d121eb4032891f141a2a742fd8aaf0dda001c1de83c507960dbc14c87d31cae19d403793ad067637dc7298e611ae23a1233acd6b2a0219d23e9c7d31d1101965068a9d0bf63a243dc8a6b0f5a2abc72b8e611b863a143648065122a4c3a48fc5fb153a2834744891f000e395c7298e611b861a7403289411469247e5068a9d0bf62abc3768007123e0a747448e571cc226f451ac7ad1d091ca6303862b0e51247e5068a9d0bf62abc3768e89000e0ef41e5806f05324eb419d8c310f722a1a2fdce89141a2a749b186ed077a0f143e6891f085617eca658801000e0f2c1de8a0d1d121ee419e8a9d0cc217242e78d6b18a2313c4d88c30946315744dcc60d2b5d17ee1e28a0d077a10ac48f800707963a243dc833d00e64eb45438007079e17ec1de85e90f9a200433080a700960114168850514622aa473c491f9d12283454e824704922ae41e783c505da247c376800705420f2c1de87b9067a17a421589b9274204d40f281790b9e2b424dcc019078a28341de842b0f9e1f441048693000e0f2c74487b9067a2a749b185fb0bd22a1c56885cf13721ad402580a3146a11924dcc6ed137232fa568ce890f9a200255cc0190f9e1f44104824915721a4a560c04b08c9) (ReplayFast.packedGroup 6 0x81c72882bb1cb5164652185910855261638e8abc8b2306841f583ef002e00a41038a67138e05d42c8472d8052005c0ba8207134628042c8c15d20ca0aec8304435821e0b9a0d0c009034248821eac209040e164219ad15322e60ae481541a183421a3433f83d5066a1a3433f820904b21c9c86e43d5840e1a3433f8727219506861f783eb07aa10d400b801f005205d405385d1034110d61f783eb0742082400b820b004a5a3c21a80ef026a0b9a1eac3ef07d6005c01483d5144e27f44d393110e590f56104820707aa0e8414b472d8d1a19fc0ae872720e10f561f783d513461854346867f040e3abc4a891d91bc6075221ac68d14fe081c80c90fd0156432c6ee87b7144e0c6c89943358e4e43b212ec20b041a0fb4b3a966d07a504662ae8434822b03c400b8029022a186c4e89410822b03c42e987ff264a173c014801702ea19fc348876d0342045433f8017003e120404780a708d204620d0c67f0d221db45098a01066a288a078ca970d1a19fc00b80290d22081c0d0861b14ce173c3b6817b03c60fd407889c50e5a09744c289bb0e3a058451b49bb82c22ab24c2d0cb063e44ca12ed07120e61d7452a871d146d03c600b80290b9e05ec33f86910eda299c0d080f1130a09740b081e91c11068633f801700521a440ba85cf0eda299c0d081610dd705744dd41a1803e00a4839875d1c361fe44838c05034229d450889e28a07082400f8029041a068c75b81a684bb186c00b80290b9e05ec0f183f50b92290c53389950c36078c1de8691005215c40e4868d004a271412e863f2a8909764f189df13ce1c745164119840e3ee47ce93471f8a15ec52b4115802e00a40bd867f0d221db45298a9f02c2288a078c0f1022e082400b801f0052081c3e385cf0ba61f0c0bd80a304ba0a745048a0114160e2470040f18b9e045c07881150c3600942f7868d0cfe005c014817b12ae078c1fa872701e6195428185d308d1045630d85c90392005c01486910b9e198c0bd89570ae2078c1de83f5256617fa078c0f10b9e3014014801702ea0454701907681e303c44e38a6715da2a5a08aca8f1c36295a078c117002e007c012863d0dd6198c2e98619014603c408a81188dd738b4483863d0b9e19fc348876d0dd6045c00b801f1c62151c0518e2b0f6a1ec4b064e31822e38be2e985528dd700a400b8175040e28041d186ea9c5b1a1c33f82571c5a174c3824c05803e00a431f8c049c5b045c00b801f04ae0284104820704b938ae20b87f284bb5c3c91190db04ba4322713c68d0cfe47741fa87252ce9388e17b8a429c43082410693c69c3f0b84af24a838412005c00f820715065a3a70dc9bb1ae62b4a70bc7f9159938563bd8dc89c230ff41ff89f895db35cc5764e0d84120834208819d0f320dda704c75d1c1238344fc8e0f87fe3812706c20920f2007c01487f9120e06844ea905f03160d444f38791212538261fe8e059b8e480c2204e0382be05844d54e0181164d1c3e08fb69bff182c26494aa9bf70ae46f34df787c25a52527c37f0706293a6f8c01700520834103833d06761da40bb4def857640326f6c0ef201d379e513815d134d37366e68dd09bc71c9c6ee4de19e32109a6eecdd921960ae48764dd9857e0af485f4dd58d1a19fc3934a5594aa1d745564dd18412081c86090d304b2438a6e6c209040e4cb48684dc986065a426e1ca3f284936fe29c8b549b7b091494b4db9818a030c5c84db3ae2a2caa6d2cda51f5a42b40d9905c9b4b36947d181b120fd36960d781ad1fc536861768a8705cd23f61a688fc9b335a6c4794d77803600440784d6f8f32360a620d6732a1528c670781f0921f184c06196cc9037183444146018c7e3532183c415274508ee487888080c735bc66e881b19e6018c5a2823b1a762fea11dc81b19e6180451888ff114a35bc66e830719ea0ffc2208ca91e0a33ac30188f523e2563cabe8713047528c640d8cf300c62d143abc60708510c1e47f88a511ea47c44608d6f19ba206c67986072b1e508c38987550476109c1bc8389071a32a4621860107e61c4c322841500c62d14542891d18fa3a5c67386211df6079c6ca8a3f03fa36643a381a700fa316c14f423b80c62d143008d6f19ba0bdc63e83f5243d018e3008d6f19ba018c6758f05195208ec1fa8c7d060e2fec3ab844113d70ffc69b8cf48eaf206c67986071ade3374300889d114647c446c958f2b6a19443898ce70a6214e46bb8506860f18040318ceb1e0a32a46b78cdd07ae26842e28cee847718040318c4119d5018e40d8cf30c52356c47a91f11b8e32a41f9806317f610546d288b119cd018e6b78cdd103633cc3148d5b11ea47c46e38ca907e6180ca1187572b1e1c4c1ee88ff114a23cc8f68601150a070c1fe8f6d03e24d0cb1980fb00c6060c90f838d036231f462195b5057a0acc673889313d6590c1838b7d10d6024c123823b1f29287e301946893530624a344981882a043c0fa46018c022fec40d8cf31ade337431489a9143e31f41ec898101c634dc6738cf50c0a14d4b5849819ade337450f8c7d1352206c679860117f602e45a2853d130233d41ff96e72bc1260629e89812849287e4d4881b19e603848ee8b450aaa14f487449a98c022fec20a80b9103633cc6b78cdd03922a1450f8b450a7a0bdc17c8c7d18860fd48ee82a519ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x271c1fa967505a21c4c05c80ed004a253c462871306f20e345418969141e184476b40f1803e0de415a838914cd007e2dc801f076a0fe4b3a87130061007e2dc82e10416081c30a801f0e263abc4a891d9121202e416883f11bca299a00fc20b04120ba40e8841b01e2005c00f8029040e0b548f080b902ea0db45338909109e254c8fe8755269220042e287ed0fd62ebc0fc8503034e1f141cc81b5054516e6346867f0416081c4e383f52cea0b440768724886b3dc444e42e18416081c33589c7040e0f6c2dc84352c660b8444e4435886a27ca2dcc379040e082c33584350836082400f8029041a1f5c4d18e21266a16e40d147d786f20fc46f84115882e0f4a012c017003e00a41068207004a1f5cac787550c0e184419e8115156919ae1fa866a88af115cb19488180d2525c89c93512259184e30996cc87ab08241ea888122c2097c8c3488184b209c48b54261840e37446e6826d04c242f2431c83b11ea10a2423c3fb0c524aea08ec3db07fa18b469c8425023a3a8a12ec40904b91d3e1ff96b88e4f0f8444046eb8ae25512359c58325f51a4607f8de087ef0f6c30981d2836b271c3048a670412005c0148207036a0e240ae8df7056205d4833906120c60ff41cc8259139d06d653389c71c1a06d46b9856f2e0a2b720dace0d0822299c4e3841b041208343c989bb14960dbc1bb83f706f2060434888ff036a227441d89de836b18241ed82070846109c1d582e1107e05746109355036a09bc50b4691909e277a1b6c9c706da299cb4b86090dd6475c6fb883b07fa0fec47a89e314ea30847068ac686db03c44e38a5f2d2e2b2a08cc75d023103c62e480f0856b0fc41b640f1856a106c07887f90c7a1a443a786b28d23005c01482070b9e05dc34846b39be2005c014820d040e173c3e08b788d231ed43d383408d0f0e446de42b5883603c415a83791be20ed49cf436d841a081c19dc33d094e0cea15ac41b01e2271c3438209002e007c0148691041a009435987a1072637c41da83f106da068c3938a49108e0304064899b056a2b0a393c41b01e2271c1038726908f37b46f883f1002e009415a80f7201d1c9e1ff83db0c2a218a359c41b01e21c9c4e386b307e2106c078884712c62b72423c3ff108d258e544818b18820834103815502be0d0c3b48ad28d67106c07886b3073e1c9c4e383db12c625ccaa78e11130a2924512897713f12616211889b12aa15e431189d492ef0bcc2e3497392e60ffc1ed86150846226c4aa8579145228bc4bb4973951229244cd82c387f60b0c752484787b608341038615144e3b7c4234963883603c4359839f0e4e271c1ed8a7b15ba28e450b861507f6362ca848a2f1562279c15a89888d6700a400f841b01e21c9c0d389c707b6081c3598a7b15ba18541fd8863944e55dc42347bb8c7e07e2359c7bb0d662a223ddc3ff07b6108c44d89550af22a12393c2090726140c1b94457913647b44aa8a1286970e0c50042b5802e00a410386010f8e173c3dc96888103095c1048017003e00a4103802501020d2c54180ef073e05d422b82e30f5e1f1415a829b01461204393907320de418483a90070d4e58c4a5347279bce0bdc4b9815d12c5115e014801702ea081c86790f320ee37ec80e434b8102095c10480170052081c01281170e4e05d43dd90cf21c243cc83b8de70dd600fc15c82bb0ae6407489b80f709f613fc26a9129221e1aa4417834b08ae3f2488088a9052a04d48fb91311b6241223ddc0810e4e1f0cb47839913091ede3e38a4e856b0ad487742e38f6e1eecb4742b581020684014801702ea419437585731bce396c10390bf1cb2397450482570d4e0c7c14589ab10c624b43af8dd50e860fdc8768ddd24420ad448483f905c5261650581a1134603c4504843513da108c44e89c714ce21a641d856e8e4f02041cf903b0d1a19fc6f88727076a082410582e7026a081c52187a59bba295c80c4081802e007c0128081073e5a3c3de8d428103095c1048017003e00a410387a5130a2a0c4ca90f321a243bc85f87af0f8a1a9c878829b21d6028c2408dfd121a242c04091f721ca4d44762909710d2439a4d3c607134d26160d080f1040e261451d8a5f071229fc1cc90e321820aec5364a7f834203c452f8389086a27b2536c68d2d1e29fc87e4985930a299a52bcdd914d926161c4868d0cfe081c3938a572d1e0e645218ddd130a38f4505c3fb13d6282a4c2c207130a038c536cdef2015295e3e487c32201295670283ab2b21294e1819590949f1f0cb474a4b841208342099684948f0c6455447a583421f04b4787b70f4a440471089a2932b06844ca4a378c0e508a513d561084526ee0e589ba94470f6ca9b952a94270c9cb1d95cc942306042d24a0b87fa0fec4ea44358412082c20a843494130f5c1ec8a2693db297c5408f6113da0f5c500c1870c6e28c24fec9550c561fa24efc56f138d27463da8a8c93771f3420c9220934f228c46c84288dd7380c3758a56932b2a5c71189949347293c525838914d91cb61048207229e5bec8bb44df8c0e5b620d0c40903420ef4218872d074206843e284df14411cb60d083bd0855137e104820709be3ba4748825f1d59137e104820709be291c74f4591873a10aa0d0c1a10b22290c4d183eb07de082410383a10e5a1f2496b49a394860684105820d07a6) (q (ReplayFast.packedGroup 6 0xd486f81ad1bb642946da911a807300bc8668153225e41d401f803521be280c80d803926c6446a01cc6c704e21a74904913528b21de2017c0fb20ea1af405680390066406c7e3802f04b2446c28a9127096a249a017c6bd00ae3a0c01740ad8d7a015c74182151f8e02b4017c28500e600bc1158a5c815b08547e386bd01f6054c89790df1b6221ac41582592236145489384b5142a4a14493913509aa406c08d80ad019909663e986e105d5085635e805702a644bc83a8e831d0a047c13e81b3035a43fc852825921be36c44388825042a4c248938481091a119c88d85b12a4509661b0828324a601f49c1822ba2361b8c115423f9e82449a115c5232271063688d8515224d054e3e19140813b16dc852403ba1e200d601d911b006a3f1c04e910d0f5244bc0a99047031a045c09a88af2035063604e910d006a3f1c01d911b0096128c03a80a282a700d47e3803b2236027488687a9225e054c89384a304b236c4501812310da406c43f920905f60aec89a4153806a3f1c01d911b013a44343d4912f0d921a7412c81532e36411a0a9c0351f8e00ec88d809d221a012c25180750272028a04ec0351f8e02748238153224e04e40c64153813a411c01a8fc70076446c12c822b2272540424084af02a644bca35901a8457027482380351f8e00ec88d82590d9e08ac0a9901b008a04d4a28912f095e11ea115c03b223600d47e380750902123c93e912e831b02748238043006a3f1c01d911b04b252443f6912f031a23c442e91f71102063ea4090a4831b0abc15d82b9226a406c27d8f14813b00d47e3803b223601d404e91271c164e74897409d806a3f1c07d803b223608dc3f682ea806b00ec88d8035031e4434115912f0db608fc248912724f652448529047031a047c04e901a847f08ac897818f221a1aa401a805f0076446c12c832f203606348239491224e04ac4fc882f25c244e426a84db055e4e9489a418d823e0632115c18f047e44320c7c03500be00ec88d8259031e44bc34e86c90456525c6d89139208e5404240849d038a449a115c03510d647dc94087b32c6e1de4240901b241244d20c7c03b2236128436d96dd214a06c43e490fe831b00ec88d82590d5206343bc8147226a0abc115823f225e4e940c79139224e1244131423f84b21b2424988b4831f021401d911b041e08dc36d818e8457135427d882f224d063602f8e831d0a217443291f7104a525c11f805b22721b042408491224e277c23b85ab2e2e13e42a7409d80860964a8f80ad031a217201dc6a3013a00ec7e38487221a4dcc83a87c91f8e06cc87f403b813a1a8c36a806d04b208ac88680430906449c01d934f21fe08fc4359281293e167a115c09d09021a8c36a806d04b2012c115811725be4dcc89e90750516217443091f710fe375c9e19047026a01bc80d82b9014e0a5487f838305fd08ae351809d0902012c968934f26e6429487f81af20e90276351820f0e0e3f1c1159127098202748868a15295e44d416a8a57191d027635187071f8e08ac89384c1007611b412c809d06911c1e36a80351152449c38387d5203522a636a806d04b204aca498a708e0f00d43518259295e4434354944d10ba22a43bc92d31ba644d415784d50e551a8e89786a3225e1b5412c8481091a12242428fc7224e443401d87070096028cb1b806f10ba411c8fb8dd68e0f44bc80d86a3090212342428fc7221a00ec02284f5014635dc38394dd0c3e0fd42c781e2916b1ecc8fb850c8f671a749b746a38d3a0964b8f422b84b208acb24912e89774df4714422b84b21454823806f0456406c022944d026a2174454949d221a12ec9049455226a0a543518779057643fc01f821320ea0c6c2c9913c8457096436a806d1eb2529c2cf403b8daa096409d81392036411c15c803b1bae5bf4b90886b09aa44349408d9b11e244ba04ec22b20ea02742cfc7bd227908ae36a806d0f6621ac45a93c30456465223dc47b25a20d2688d934f214a1aa412c82371d0243fc1b988fb069221ac9b48b3f24aa4a042cd859f0e96374c37795190a6e37fa4fcc12b04c729c497e826293e71b0c09584950a2652ec88d805d24be42924f6d139095a12fc013911a93cf41d43d9890c93c7004493b49df816a13b438744f183ee07d42f18d6488cf119c23484f109d6160c2ff49d5802a00440d349cf8092523a4ddc1cd141a52c24dad7050add26ae30e93332c5515d620782a505ce15d493149a39432409a0dfc069037d19fe1c9867e858f001c16349a18c8a355a4cdc4091b3926561eb89a092930fac4a44989839651ba1adc04106b5197e247865e86cf0efc1b3498580be4eba4bbc37f2645098e02f82628b7b011c2de497387da48b24b4c0151b29207e203881e8987130c53c4963872626d2112c2890449253e35496f484330c7c10c425d87820972483c06317491f963fc8906877b0ef43f247ed89524f7a3c7d4e90f1d1f5e02f94f684a3103c128468d87ea5a1a0dfc269037d19fe2078ae68b734054750450387e6351a125c3d7049510760038fd2879f18bc921436d87262aba197c03b1ced0bbe32293b285c33accb3342b5800e0cba151c401263909761e78ab8841710343fd82ee836b0d8417840f197ba193200fc01f152e290c012c209102609743e696a2803f290c105820705c2007c1bc841d01e2) (ReplayFast.packedGroup 6 0x1ac0a986f7225d000e0008fc7004e443401b8153225e1a6c0e291270072000c01dc4a52235000e0358056800300e401d8001226a43c400190df006a4334024820702a644bc364806b004e443470980691c16406c88d9047026a02cc1ac82cf00ea4d6c99b85010a0500060a9912f0006437c364806b0072009c886869b0de624344859255289a446c2548001224d000e01c8153225e000c36381468007000c0358039004e44340a9912f0d36491c26a80ad224e136c7099135203612b488d8515208e51449ad82cf2199000e01c8027221a00f4021901b219a0a1459491350006136c01d400380d6009c8868153225e1a6c01e901b008643341428b29226a1bcc4869255008241d4a70913d000600e421c84511d361c2425684bf2272446c89382e5014902b625f803880d701ac0568fc680d7054c035912e815b02b489a803913da43c412b8153225e3a0c742827d04ca09c413d8fc721be433487f80490f7e0952056c25702a644bc013910d21e209f4132827104f63f1c86f90cd21fe02b480d8577122e047c82340ad80723a0c7428dbb04aa44e40568147895a446a056c0390a2600ee25f91268073054c897803b1f8e00e4035c27d21e100e603590f11226209448591f70072446c013910d00763f1c01b8153225e016c82383450dd2143486f4039804e443401d8fc7006e054c897806105fa24344899255104a20c404884d5022e162c01c406b804e44340a9912f0d364cec37a911b0067054c89786c9006500ee01d90df00e601ac9d69075031a02b488d8153225e009c88682fd121a495466f913d0f724502035d0f1031a054c89780ad22361b1c01d90df004e44341428289219a43fc03582fd28ba279a035c285219a42940358153225e1b1c013910d0d42010c34d8e8105fa2434485925525024b646e9874b2c6e051c23a84d50992157480d82af0c5e4d6c0528452831b054c897818d219a09c4878418d8076437c039804903190336138818d00924332056c03b0065017e18795ce8077054c897803b04ca43c201dc027221a054c897803b25e2411a01dc03b226a054c8978027221a1a6c02f911b00d2449c36481390aa6135427d901b007a491a034c153225e009c886869b0975017e8788153225e009c886869b129601a40c7403b807643340248153225e1b24013910d0d361bcc486890b24aa47dc065901b21e236c4a44904680af009c8868153225e1b2434d937d0de500e62a99126805f14f45ac4027805e015c01c802709723f1a013c02f004e015e9b9912e804f009c86f8057223602b489380cd219a017c03c80a4819b015c88d8a3321e102b62588038804f1f5c05680270072120401786bd066643c44c2901b019a116472a40cd805e163ca694027a1e200e424090ff04fe1bb4042802f004e406c06690df053e1b241398985219a2094a708212819b00e424080572236018471a90cd00be01f410a40278072120401780cd00ae009a066c6ed010a43fc86f829f04e6433410394e1227a1a640df9719214a35ac8234027a236009c89c803905ca411c28a84b1224d017e104802f0d7a033487f805f042b06c4852405f805e01540a4802d0b1e017ca6942139226507489e40cd85061f82013c0390962009a02bc49f007300bc2c9913d00ae00e434c80550b1e2024a5f959721e21354866913505760c6c10988612502246c48686690e3d02b601d90cc80af015c87f405f8e5e4b1a02bc7c7228100e60178257007243fc02b90cd04ee097c7e3822521bd015e35e87e08073095c13f827504d23f1c86689cf21bd00be01790f080674d8c86f402f815a446c0198039219a015c017904702a644bc83a84b900be449c24480cc80bf247c09c828f25a2017a066c153225e00e48668057006600bc823806f0972063496f913d0d3202b488d86c7019a1bca0c6c257014d033601c90cd006612e4017904700de015c48580a7006600e486680ad2236095c142944d21bd02b60198039219a00bc8239075094601bc02b8d5d014e16dc147805fa14a06bc87f403380724334017904702a644bc83a8e831d0a3f1c01980ad031a446c02f8481092a52fc94291270b1213ac2d58d5c80bf437c7e3912f019a3f1c86f805f225e09f410a418d9f8e02b486f805f02a644bc13e9075006612340c68215a24e04aca67418d82a644bc83a80330072433410a91351c3a04940c6421580ae3d02066c6c900be015c4a587d50d2e406c89a84ff059e352a056c153225e41d40198039219a033489a80ad223638740958125224e0636a59901a815b085489c8039219a00bc82390750dd206340569126842b00bc1729046831b12741a240cd805e411c08f8039219a015c83a823f015b144c0d6911b214a06cc92990fe807300bc8238153225e41d401f80350d3a09c486f80391f8e063489a86b5015a2434940963711e2406c157805109fe352c9bd912713e644e2056cfc7225e09c406680ad2235033601a90df225e09c4066418d9f8e00d486f912f04e200fc3bc9281121a02b488d80cd8dd20334a2786c3023f0b9489c40cd89020d12056c48d29ad00e601a90df225e09c401c9281121a0334056911a819b01e4a38403984e258dc478877920360abc89a84ff26b500be01c802f1f8e128c25a818c805f047c01740ad8d3a1b1c378402f82a644bc01790cd20ea))) (q (ReplayFast.packedGroup 6 0x11b629881330b624eac57785310b62198c31f846d0bb7198c31f86250266154c21c843f087617342ed941107de0554ab7857f11a223742c585a303861dec4eb45db933e16260e185888b9b154c21c843f087a07042ed446d826617244f4853b0a66262c55995b708da26fa2d8c5cd0c3618642d881330bc218bc2998ac50ffa1dbc28645e18b9214cc55945cd8c3618642d886350266154c2e48439087e10f446788d50afe17340c097030bc226fc0c4899e8bc3154c21f8439087a176e46788d502be15fa2e6c5530b9214dc0af89be8b63070429989b68aef1cc43b785768b3f060407d88208b1710fc21e8631112916260c484b88aef10fc21d843d0c5e1494afe85a28a1b10fc21d850c8aa7173c567446d880a18e40e0843f087a220c2f0846d12b2213c0c081871bca29f452d802b0ede35fa29bc6310971147e30584e5004215fa28bd5cd0a2e0c9a281c4cd005904ce0998a9889f304cc3ff8a98897310fc21d84b885df5094a8082ee89b7041c03089c482ff4f0429241338266140c2e78acf09b6172456c817f13e9136e2e484f909b62acc3068519916214041f98a5a89b718fc30d84f90ba610e421d8597157e038c4e288b10e5e359c1da822b0216015493b9102893b16940d784228267265c27c8abf0ba62a9c24e89f50b92173c56c84db23ba291417b863f011614ec31781330a3202e41da9524893b174c55383fd0a76127224bc8bd092d146621f843b087a125c45c925911ba149ca3085a48a2b4dfc3af423187ea476c06a81e301ce08c2280c439087e371c3ae92e2893b03fc24e44f98a0213e4577450d85f6537a280c5010a07173c26d45018ff2186c31e87cd0b92135456c95ab02fe27d4637841909ff4db43c78a1b0e1d125e21c843b0116125a26dc4db139113e62e783ff09aa174c21c843f087a172456c8acf09b618c43058e05139229a430d8e8b05c20554731947f0afd136e26d8ace826710e421d8133092e22ec41b445187e656720bfc63308a205fcb61424b8316092a26dc439087e1306307815f0dbe54aa25dc30928b512e617d88df0b4912d636f8d68895f234c2bf44a993f608344e644a18c7e186c331449d887610f431b926d03e511ee21d843d0a6e149a229c633038610fc21e881b08a511b60e1843f087a178442d81f088af0f74b19445391be114621f843b031216920dec089071606f21eac3eb26090b1616282b486db02b40fe43598ca220f4b014267a33e400c133916a8693103c12282e908ae0f1c1bc8a94865f0cbc8da848723850cbe249848d23510bfe6f292cf1b910bee21e843f11050b8e20795d685b7371c4dc89510bb623646ad42cf80f64a7a15cc1c7286202da159d03313450a5631f815303f10a3e2038d612bb609141e3876f2d320ba2145c3ad056e0acc75e81d4851307244d785fe84eb250c6b442738c0a1732134c3d90e9d09964ea935c84c70fd40f24261877e489212fc10f05d509663fd87f084ab09540ae8161176d09565ca815f1975085e18f8ba3042d00ce14289ce802f005c0194251802e26ea11fc0171ad508c600b894c8457005c6b84225802e370a10ac0171abd084e00b8db6841b005c6c74209802e25f2103c0171331071e00b886e81bf005c06f4019802e00620e2c017038d06fe00b88228343005c281418f802e35020c6c01716f9054e00b8af0828f005c33f411f802e2b6a079c0170ec9033600b8ad08197005c44b40ad802e28fa052c01706d9027600b879c8123005c54e4081802e0942035c0170f2d01a600b8a6a80c3005c51a405d802e283202dc01705b5015e00b89bc805b005c3494029802e00b200fc2c70461005e00f87c70412098400b40258bc607e200fc02903420abc00f802480532a5c012801705e6007a012c01707aa1f243964017804a28840148016804b005c0128a968053389c04040259c4e068200bc017004a068200bc9c7152e28841038017005243cc8678057003d00a610682e32a72020200bca21002e00a40ba8a670f6e057483b405785720aec1ba404387e622c2020c60724a2371a01ec53d225100ee1f893e080734bec2ff4035844e3242019c113022200b4578966e804f0a7c02482988007081c155802c800343c40018153225e009c886800109263f1c242911b00ea1204066400382a644bc013910d0002121488d848100661a6c48a8153225e009c886800109263f1c2479127090a446c00190cd00921fb403a8481006a16dc852888121be0a14053403582a644bc013910d0002124c7e3848522361204a03400380021204013910d02a644bc2479127090a446c2498fc700ea281c80d90f102a644bc013910d0002121488d84810d36521c01a82b910c2437c43f86e91b520d148234001a1e2000c86f806b00023f1c013910d006e00f4489882500b6411c03c803902a600ec89384c502561ba4020403b8006437c03580011f8e009c8868037007a244c412805b208e01e40a9912f121a495441884d5250208247418e850076032c377901b219a02cc09b9315009e105451f931b01e60b741fa83d3029e052c34781f8807714c400190df00d600047e38027221a00dc01e8913104a016c8238153225e243492a88311a7a242c96c80391d020b9489c86c30076182c01b80612c3a024428f85190aba0494a5540418122017404e9260807b) (q (ReplayFast.packedGroup 6 0x2a4c550400588da14042b9860715b218ac21c843f087610f4a22864d0a1a23e40aa88bd000a29441f9802512f62a4c2e58a8a804b10e421d88b11cc639a40ef849f29b90016303843f087218ac32688f511a615f43aa88ff114a10f4a2283a90e520ebc5c5850d02aa15cc33980050cda0094332896d06f20e346b68785126a24dc48c887f08f6168c228447b8c0e193447a88c111e6496421c86670ce214dc38f847b1b5223ba228c59f08a225e22d1c9c51cc6534c727446d8b4611b454845a38b8a2b62236c607087e10f431594450752193447a91f10fb223fc45283af171619cc336866708da25b49c0875e8b3f0ffc22089748b13101471c450d887210fc28645198c1a15fa0dfc643087210ec407840b2e2602cc0fc81bf00a216dc88144f9847e07e217dc3fb01e104ce4e4802115de04cc2c441c5887e10f40e1862d288904ce099859f15ca181c0e282fb15b21e444fa8f0b0e6218a429a84f885f70714303851913ea181c17d936d033a29cc314838300490bee4cb936d05f6066c0668a690a022b3a28ccab313d2262c17d85191591167e1e78ad90f22168c78587310a7a194447992590b3d168e0e289f48b3f10ec21e86290a49162e2b6819502ce451a2c4cad904162a620e2c62d038915de1fa81de89e313c42a9c10b020e00a20e2c607038914de303843f087a0bdca2283af257114be9b888f28a53105405681f48a031834280450d8c0615fc46992da89f310ec21e85251192192a272c3ef2cf512a624b84110c3e07d48f981930bde071c15c84b8892f042cafd41c5887e10f40e19444804300844e44025887e10f432681c511e60ea444a40218b2e0f3c313850d004206240c58025095210e421f843d0c0e0f74a2281c5092e398c0d7858f1be512a60c089db14de10440fa8607087210fc21d843d288a398c734849f1ab911b61eb8389038b10fc21e80f1075e5112012c3ef0312060401281e30c3e13e44f24025830206243138439087a009423695b7038a27944f0861f0c0a493405c84a909c907160c08189004a0fbc0c591510a520714ab88a76804b0fbc0b7804d13ca0794205802488db06040c4818b0c4e11b48a889f489cb193461184e488db10ec21e80fb0a5207144c3853d08da1942294c181003a01ec03c852902f625ac53b4529887210ec2c7910289d31c74274450d879e10ec21f86270b4a205c47b84da85f70beca1244db8c0e193225cc061272d114e40081aa85f7042c26d40218266114c17d8529138227bc25c80210a5e263a010c1330a6e2adc30680210bc617a4286850114c114362b994d3087210fc1f9940326421434468857f02aa0d0c0ef83bf078e033ca748c4e8a1b165c28640218c1a04cc21c843f087a370451e871d145a29841f98e8b03ca055405c857f004213a229bc1330a5e263c45883f313622982297c60d0ae6165c0998439087e125c04d858b14c223440b0857e897312e42cb8573026610e421d91031f7212b42ea44b985f618342b98597092e18c421c843f0b1612e4468852e8a530bec29485730b2e125a297c1ad0afd14a63018631087e10f4a22451f80ea5adc96e450d8b16125e0998439087639a424b8e6289f3102c0129410895304cc29a89ee83db25240f642fb88a60bec577449d8726526217dc2fb13e9125e24f85d488db232429342fb85f603e43988a8d0ede10fc21d843d0c5e168c471881924fe14ba17dc7fb0c1a10e421f82fb0afe234c47a8dab079d0bee3068501026610fc21d843d05f6294453083dd0c4e356ca2288f311fe0ebc46e88a509390bee1e7862705f6356a1e7c13315c90bee21f843b087a23cc47f88dd112a22942d283af075206040c581af0846258c53741338266172427c82fb092e0f3c56f89bf0ffa103428643cf892e0bec23681330aa610ec21e83cf139a12a430d952728220fbc05c81550a3e2b14458899d01fe0624410451f887210fc21e851e879f11b41e781328a1b1ed4adc44978a1a154c3078439087e12bc24b450d82be154a24bc50d092e172409982fb15be4ad4398846d119610ec21e85290c6e03eca1289e88a1b125c2e4813305f62b7c95a8731038211b42a9843f087610f440d88cb0a49125e24b86330312154c30781c10971125e17d846d0266125c23681330aa610ec21e8dad0b3e5c0a24bc9fb079f4ad42bb87fc85f704cc2a98439087e16c431883cf0382183c2c588d105f614dc286857f0afa06043bd815502ca1d54b8189d712de274a17dc3cf080a16c431885530c1e070417d885317690f3e2d8863109f217342ed84970b12174c4d98133087a267c3128dad0c02238c07d896510320f3a24bc5db0c32173423681330aa6174c21c843f041a5044adb81550bc227744b3857f092e235a2f0c1330bb61864a0881550b9a16c42a98439087e070c2c588d10afd176e2d881330aa6176c4db820d08a627822edc5cd0b6218c40998553087210fc2f081c30bb622fc46188dd11aa189430d95b328211896099843f0876267c50897028bb711b40998439087a176a2f0c5cd0b6211b40998439087a162c45f85db89ca02e4a9389c88b9b18342a945b18b922b62236c5530c1a04cc3ff85310b92174c2368aa30b622aac2ed85c90ba62a8c318861b0b9a26ca2d8c5c90ba611b4551853102661ff49d5876f0c3626cc0e0862f0a19) (ReplayFast.packedGroup 6 0x22943094343839647749438bc706860be463143438c2a0ac41a183ff014a33321a1c61505620f74212924b113a1d5441d950b02aa332c1f8884d06120d0a3a5c90117910dd61ba889a8e5b08ec164834b043e1ccc5ae91dd0e5a0be41ee8cef178e318c1c18e1f0c2a37dc10d8cca8e5b0b241a5823b043e1cb4399c3ff07f633c2396c2c9069608ec10f91dd07ba109444e91f11076226c4aa8ad71a6633bc5e386352b521fa439a86151bee54ac8fe8eaf0ee61ccc34f86d58ebe24b436a46118f9e4a621bad1ed0e1e1bca195c2a51d99087e20b863d0f9a0a945ae87f90fca540c3fa8789023e1c8c195821f21e50cae0e483f501da35141e9832b05b1087e1ee82f9178e33bc6318383043e387a1a5c23b06ea0b241a58b5d07ba184438fc2f91a66305c6318a9b293633ba308c6110e1f0ffc1fe8c188c23348c1ee8425113625543088d8924962b5c6998c170e2a1c64ae68d7f15361b2c383c7410def1e1447586d486970f743f28129182e0d2c677412987fa04a237ac89b23da1bce7948c168c2725b42208ba1014a2e621bac2c90462105411d86f3054a2d7437a86131a4634cc5e380c31ae60dd466587131db51bd65e38d3307fe500469142318c3608c2379cb5d0ff21f946918cef07060fec4878bc71c5e1282377c7f921e5184e17c82e71a4634cc5e38c63048a030c1ff8cef0706184a002c0051d35003e002800e8dd3001440846e5800a200a36fc00511d11b5600288e68d9f001440246c9800a2032363c00526951b0615381528d530e0c677423b8d5208ec683466da7c6068a2a3d661193508ee164823b0a8e2f1a1aec40907da0a941ae922a8a8f2d742a387ff081218543368c171a665984429883b09ba3794665466d8ffe305c204863d0ffa4e443b78cef0c6e140426e8cca8a8f1ffc30c863f1b5a03ec2e795650cc614c42a38d291a2e32646b4808b01821b021d9c5d31a2d08ee5ae8bc705921b1c60b83b31a664ad43988d2307d218dc07f823a876700141f481c1138610143368845109e47648f6895512a6502c6bf95cd23fa3abc36587090d3e1d043c289351206080c10283b28d8f1ffc4a485cf02f241dc361c15d02be3312360c835025d1af60af92f68d53341c46382c88d470c9ca90812e8b635374404935e862b0fcc29b42c99a622d7429e831507ba2d7430385b105921a8c17b8f4f1a4618a43ab92bb11ea23fc1fd91f1114a018c51b84270eaa0e2434b8cca8d470c541ee8b5d0c0e16c41648c990eae0fd447a88ff23e22294ac7896d0e26018c3518d3307fe108c220837919960ef410446a392da018c15281cb0076332c1c48dc703ba34a463187930fde005c6c146a18712333234ec38d071230da18ac3151a0d0d0e00383428d2f3bec1f9830907265674b1c8969031a02b4b21426985ee09a22d8c31516ba0b240e585b10f9a191420c936d29d22f1c34b85cd0c4a23343ab4697abea32622e6cf65109a069a2d8c1cb100216c474484151a0e1a5c2e6875711ea23fc41d88a50ade25b4677884d19951a5e5c68607175a2f241ee853d0eae1d3ca6888ff05f21cc44528b7f12da4a1c5d045cd87d2181c6408c9b1ae614f43ab8c710e9e23cc47f82f912aa2294612886712da1dbc3438c78862b34c416485cd03da2d7432287cd0c0e102c0e593e90ff6479495f87b10d2e0fb4152967929fa25cc1e983790602543c18a91e3178e318c665808902ba4d547cf82711f491a5e29e8607178e326431495f28d275594347c7c7245517365ae85cd059219fe20593610ce71f1c35f45cd8b9a0fb45e3922f11ea1d5a338d24f11da4c7c06b81530a5119b6752950d192519a617a914a8ccf20ec312cccb0ade2f1a2e6cc990b6316c43158d3285932d7416485cd1a0a305404d83fd199217a69ba84408b9b2d743038c172e1217322f0c3831e6917361648d0682530fec5fb411d934a047408d81291e590b266988c1705922d742e685db87de55ca2e6c5a30c5a1732164cb5d182e102416482a51a6636643ab42c996ba305c2ed83ef0812326435f899b073a318c1648ccb05ea58422edc5db1a66270c5e345db8c5a2d742e6cc990b6357e45e345a38ff655922cfd22f11e9103620687fb2b8d15f61848d74887b0e3c21e431181da4922163d21f05a21a2c18882c683db1fec0f645738ede00ae01596c1103d14de30d952503c60134286c411052a02cc9d1450199664b0219dc3f104360c2419d44f9829e01f40d34433886639ea24fc38b042245521a7c405038647b44aa834f112510f61f583091aea10f223fc30907222a5223dc615108a251c1f28eae88db1814ad3443f876a4ce221ec85312b235fc22d876f030200aa1e7c7ff2add0ebe23080ba87531b941d44005800a0f3c30481c1087e10f41d7944488a32114479894712124bbc327443b8d72118a21cc799005510d63b4896e875f18a41e743a9a4c211fc03d882685c31e543c5802c838b0f6c0c88633146106fe205864309f2203a099c64300d207f2012c4350881008606b80e90051001601089c902660f3c56c86070c5610e421f843b087a071400294450c9a0ea447a91f10fb20094adb8e631cd2127c17092851c9e52d40df8df3063e274a012c6070c9a23e445e8439087600940df89671526172c4ee402582aa143421c843b1cc639a42c7849f130e)))) (q (q (ReplayFast.packedGroup 6 0x1c8c16c80b910c659fa296c609023a10a447a883b27923042265c7b71e710d6e1008609085223d441d967f01720a940cd83f124b61d2a100c03d04022f0c30184ca8403066c1f882a504021d2c1139626840300f45de84cb007a2ef421488f324b218a429e819b0c8e155429f84e3284a1c44172811f21b21a543b3820106b64492293c629099214d4293419b8b96066a265d70916dd0d6e2cb87df0f225094785800101f61cc43a0852b0a5a132c36886c6833700f41ad960b03362d245988afd0a7218a4327838790d223d20cdc35b1b7e00f41ad85bf2c1618b432788ff114a23d441d8f2d0d0a0f5c1bd9633070e066c07d8afb1ade2bd2342c19b15f116fe01e835b0b7e582c314864f11ea20ec0cdd1d70b8a066a2dfd60b15f22bcc314864f11fe22941bd96e286b717141ad45778c12180c5d5435b8a7a0d6a2a8c48522390d6e323803d055e165c2ab912910021f7c3c880010aa213543e187b902f2447c892906d0d321b143a0877f126a4954940835b04324414a5f90c68aa3191c01e8557225220043c880010fbe0abc2cb87c30f721f1c0bc911f224a43e483686c50e820c743bf8935250224ac10c8939218e4a1488245478c5655d229fc801225104868c2904d02423f7223acbe7089e3002235c04b27a9098e32396ef2a39078e3c780d90051066e2358b0102ba2cda0cac53516ad04563e682a5022900f62e2819504c600f48ee86470aaa19043ef85970f2200042e58dbf213e44a43dc87c30f8e449488f90f90e821b143bf8935127e24f4475925510e622dc48888b321b24d8c2df911103c601643d79104832b06041318647032a47742aa819b0b9616dc6df89cb08e9066e32391dd0aaa00f43c8800104c60fd40ef80e70b9616dc6df94dd25a244a48368fbd222244143dc87c7090e4494b8890f8832b00f43c8826307ea07243238acd0832065437f819b0b96316c3e38dbf0aae151c29f816d12821e5c168453f8b6e3c2c0cd819d032a10644fb817b0a7e0a942b695ea8a8f1bfc2bb4475901244447de91050ca2121c4798b491af22c32131c5c504c50a463168f2084c700f43c887df07ea191c2cb85cb04c616dc8ee80010a7a154489491110f721f0c3689125223e1d043bf8935127a23ac92a88b712220164882880929ba077a02cc48505fa0a4423a961d04ae41b402c93ad1f7914fe17291110002447c87c910521b21a6c36f42638b9600f43c887df0c8e165c131936323ba000429e855121b244a484f83510f861f1c3c1911f21f224fc43988b284c7172c01e826301da537432385cb0aa214f43c88773213e441488880010f721f0c3e386d1224a447c87c8741090a23f2131c6410f22098c2df4363833e065c01442db85ca0dda01ec03d0fa60d8c2e282da86c71f4c01e853f0a8e171430383ff0c5632e447988f523e20f7434287d506c603c22a3c5c50a7e1f4c01e86070a8d1a1665c87650d0a23fa2a3c3dd07fe18ac1fa8cb90b021ca407888ff0ede1c4c1bc88a512da1d94aa5819d28b60dcc03c83c7061e151c16b476596862054597453f8c561f4c2e5803d23ba181c5a48b4b0a7e193c47a91f10b8a1d923e9c03d16c2072401e87d7014a181c65c88ff114a23d48f883ff07ba508c3e9958e89770e4c25d47d78c8e00f48ee85cb0b8a1ebc5a58b49169a112c29f8551100246ca3eacb111b8e2c223e9c4230e261d5448e8ae28ecb2d346e38b308bcb0fec3b242638bca098a16dcb5b167605845ad82db16751efe1e38e9c86ef0c241bb47b78e461c84016478f8f1e00a23d9c3ff088104b609682668f5f0fd46a485b88f531ee43e3833e8f3b1e8c3d7833e8f2f001ca39478b9ffa197c62e91a28dff03543c546fb8df61bfc016436d882a0db23cac383071232aa227c16105b50cbe197844e8edb19dc3b6478f92824ffa3c5c0e700d11e266e38d028ea7179c05b456d854a15b22f9d3632a0248e214bc399052d15ae2b587528adb0fd42f9437b87ae0dea2a3c0d50a8d078e1fa85e50ada098c0f180e702f514be316852f0c9d1de667d8dc719591dce7aa91288ecb18a43a7c38301e100f68ee86470aaa00f23a6c6470a862004780474b8c8610548f981f9032a02b2396c2d105aa1aaca9d471f86fe294a387c76f2d320baa37ac01d002205ea379c6d705d51b7e24287e28d93093c91346a189f20b9a309c6092e11151e073802887671e2408f437582c206e20a8c74d02a215c21a5c39328f50d0ea8688cd04e500f6400803c85930ff460b427f8d921b7a10fc83b23d104b613f8fd48253087c11d8b5d059204b4094834316ba0bdc38786f52bc10d0e1ee8c9b06ea184c44d91ed0a8d04a664c83dd05ee0d0c44d91ed0fca04a43794343884a1f94094412d85920d2c10f823b16ba1a8464c812d0686227441d8ea5178d0d0e17b957d1a6504b631f81cb019607ec18380fb02220bdc1a188a1107204b405c84b9199634cc7078d28825b04b404583b28d432d7464c82f70ddd0d2e10f834b0475184e1ff957d08820bdc17c8c7117be11fc61245478a8e2f7a1bacc7915362f7a1a5cb5d1a463d3c64c4343884e55f4350421f96ba0b2411d834b043e1cb41a18b5d07ba1c7c1ee870f06ea10921a1d1dd03960d0c398861307ba34cc1ff86351ae61fa48488ccb12b20de41f8857c8c272f241ff874b12be) (q (ReplayFast.packedGroup 6 0xbcc61c4291881e07241fa82a501c20b1c931419b8c5a002c228846d11ea47c4383862d0c0a027c20781c907ea0a940708611243e0d6c3898da10fb603ec1d28290820b0fd415280e10fde19ac90f835b2b021c943869286818f1c1c04fd2bd1909019e207861f23da2554b4d8a1307720aac12780610f5e079a006c1552b39002e228800b001a204435b400d8c5a019c23683fd0c5a23cc47a88ff23da20ec45291d5088206043df88b910e21e64006947a80cf18b42368bb111ea20ec6c68c84801b0de41c9963307b22e0a005c6b703360a943238451022e181447988f524b220ec8f888a70fbe105c38887910e621cec000878f0c52132429a86ff0a4a03ec368806705ce002c00680b92cfe2dba006c141027a153c04f8ae88017165c1a38783126e20cc082800d0016031c5b748a7833622fc453853f16de23fc45288f510760f6ca958423070617145fa48a7917e066c22888ff114a23d43238801183a229c74487b3093a2d8a45fc19b11771144603449d872608220cdc4510c5a1274236862d11e623d447f91ed10762294960819b07fa475422081810f7e241c4b18b9a833717140cd449d8c5a11b4316860511e623d447f91ed1076229496088bb23aa1efc24e8906917718b447991ed2582181466e849d8f321272453c83b0c0a54ac6f2967f017252c405285c517d51e3e41d8b67258a1e3a24ec40f11e623d447f91ed114e20ec45288bb07fa475422081810f7e12745ce48bb90762ecc6f2922f07e232da45cc3fd08822e6a228c40908a222de339925c916b25845f148b397da22a62278c1291430ab439e489787de5bc498f81c6910337945f6487f9ab6331a438c8f311ea47b441d92c11031205647988f523da20ec960881490d71cc437f445188a22dbc105862d10d621c48f692c1120e0e5cb2e8bcc90e3251cada8b8e90d7082c20482a5179a18b4b4d88f308d91146226845117c61144105886b0c563072228c3e9089a082c204862d10e2327c228969b2c3e0f1c63e8873872e4ce2228c3e90c0a1142438c62d10d70fb4917886a90df23cc47a91ed10764b04436cde5195521ae47a846c90d323d435b46c781721b1a433c961171d10b62e5844b18150f061e0932507de0384335842d2e25218e1f6957090c3082c69345dd8c0a177242dc20b107b00f464f4837ab6a2caa41ad32b03bd20c695e8b22905f56d45f2482b8c522334236482591ea47c4411d5b517c5208647992590dfd207e9608062903b5bac483469587d21a5240dd6eb174d1dae3b581732c5920664838d8d18f920565d38d8d18fd204647a883b17c636345b740c99b722c140648b2c8d6f18a4236450f835e143a296c3f50a59071620081c4803f1adc00f480f8712295237fc5350dfd1e5e29e8dbe86470f8419141958a7a065219bc3370f2d0f5620383d4852b104414a47f588061fd229fc3fd0a7d147e01e81288947128c28f440d87d61032406c2a516311a1e2078686842b103c10a46c7a4560a9420494b107da1b1a002c69f000920161ed8a2690070ff451847f583163852104c3f104111fc6319881c8197072406547ed87f627aa3f0c6070faf0f7407847d58c124ab23e9c15d25ed16361f4858d11e91c1e29a8cfe84ff1c5438c8706818f47f43a080bf92123abc06380bf0e2a1c6413f47bf87b6475c0d796328f5f017c0e3479fab6a31da3c7cb671bca2f9a2eed2bd2b6a1c742ee95428f0b36346f28c688eff0f64a1f421f87e2087a3b9c96d120d1d4e2e28d2e819f057c65740698c86162c3a980db019e154c03481f68ea7190c2c5877309e201a42a987528ee70fcc0b681de8ea747cc1e087531acd1ae60928fb68d1f1abc2ca403d807a1a3cab246418c8250643cf95a08d1f1a3c01e421fa3e2087a2a2c6b90a8909de13b914e8edb1db43e5421faafe087a3b2d48b29fe23823a5c27d04de4562296cd4501da14b237fc6292af1048e954969e82434144090812b02463e6a18dc31b2df11b7e30396ea8d8f0ad416846b9a0424b5a2d9c5e30b6509ae328883d025d099e16b835b0e49017e0cb805e825b099c0968fe704d6459a34cc1b11f391a561f18b9a80f301e4037829e8d0b3abc5b746598cee50f22fed53d05a916fe10d8c7b242116e66bb94b68ab3241c9608c128aa3060421c452d85a21f841adc2d70d6e0b420cfc24f033e4e62191c30302ba0c8a16cc60916e90806420954080b31544898403d807a2d3c02c85cb0c8e08020cdcbb11ad2340a02cc5c5007a2d3c02c85cb03361c44271811f0ece08a415283f10c8e14f42ab90c705b21c8c16942d98f221f7c18b82af0b2e0b640009125220a1d044a7885d12661dfc36287c3223d098e32c8d5a849b335c66a844b19a5047641c88f9085100f601e811d0b96093201ec03d00b3191c400403d8f9a066c20b8f65023a00f42718711023e0fc42e287c700b249c495387230bfa1efa126c6471b7e093202cc3170b2e191c2e285cb04c61564b7782d90f5a1ee43e387c30ca24494882800121f2447c47a87410d8a20ec1ad8929125e24ac96c89332506243402c878522220d342db909e86b724e48eb8b0285b3118c35c85b8823b171408e42018a7a093208ec35b0402182408e819b07e20b6491788f50a5914fe1ff83fb17f914b665c8c1c85b3138c152860907e21c4408f82290a5a) (ReplayFast.packedGroup 6 0x54320f7c6050c9a23d441d8831257a07bc3378af6869f11e43248543069e2c0a324c4790c56181432488f312aa15e44318b450686241a23cc00b02510d761ae84791a1a002c3f685910f0e258464f47ed8c0a16443d7ccf52dd6307223cc35d001618ac23c87af00c6341c2bc877b12ee062c4ad8cb5102e3acc9058d028bd7300c2f58cd88f5f11e41ae800b0f5e1c1c315810f0522027a3d7c6050fd91c3e122870f1b051e1e20580e11b825c4c2f194e9252207e223cc35d00161e1c388806307de181429a84790e62111c4c0930d073a097c2f189d500fa504444b932a8e23043c388478780161644302806308061e1c3bd8b8a8f0f1814b758c168d8f56d464c46258daa2094326459187de55c21aec6c70c4a0d742c88d0c8be3584c2e645918c4e181432688f51076102c5e68de519a20fac2c8435d8c4a1b1c1ae86270c0a193447989550af2337431386050c9a23d441d81cb176237946c68cb5190a21342f8844686bb189c302864d11e625542bc835d0c0a193447a883b050620621aec1cb0f0e111c4c085f106ba219a3c3c6050c4e193447a883b039637946c68447130254d42f8835d18e518960058d330016341c00586248507043c20583ed054a48ac99387870e6e48d49198a87050639ea312c62b08da23d441d89210c491b1e00587af1a663434b65881f183a181432688f5107626a440d881510de0e9436381d4903f5b2c302864d11ea20ec5e68de52a6a3342408cbc7089a32623d7c00b0c0a1ebc3f6cd070daa301a3d7c7af00165b2c29a86050c9223cc4aa85790daa2fec1cb92bd24562f8a3d7c00b0c0a1ebc60b87bfadd633ba3d7c60500165b2c32688f5107654d431241f783ee1d1c09e4711882247cc0fa85e30e211cde087961513011c4624b84a90326071c4ab813d008e078204ac095027d1c362cc88948dab10144d446118eee1b522c6ccf12dd630621a7c58d18410a2e1ff819b07ba4a6c1a7828b1d5d066e44d847b2bc1009605283d10939002e0cd8611004a0f740ca800b00c60e0cb7394a08017009401e86110336002cb00870c804b18440cd800b088a00941ee86290e1a1c94303879101e11c3631481970b8a1c341fe8c0d101e2fa2386c73719860e242eec60701e10ce61c683891865067e1c485dc832f1e6420781c907e60e4c10a830909c60d2c0cf88ab005a065c0a395a52c5e00a419e832d85560cda012c19b088a009438887390ab100960cd86110262002c15280e107ea0b5c389864710020cb43928024865b0a9407083f505ae156438686810cd6001c0e4840f0f32213494383d32472041419683390f96172c9fd40258c0e38f4012838d0706328c9088c3e8e6f0f641eb8c6c8e4b0fec1fe8bf28bc30ff42f046cd8c0e5bac66a419b80161b340cd46ff85ee3252366c00b177e1b34308800b021e552c67387ed0706288c2e28d208d9b18440058bbf1822143e1ed86090c5a0ff432680f10a1e51a2308c00b026233fa2eec38319450eb61ec85e086eb02241c281ba826304c4222800b0c8e2d5c1ba83ef032a15544cd82c118be02247de4375888a066e01e8c9516ae57d45df4131801604c44304183881222da098c00b1822181c315800b191210248f6969b25820f1c4398ce6818b0dfc1ba400b818a002c3888731284a03ec314882108d904be63e862925790476314846d11ea20ec654856f120d031629a812f0306002c302819b018a20f41ec8b6105ee211c67a40c58c0a552c07d883d16c20bdc062811d0261066e09781830c0a18ac32788ff114a066c1d683d904d21b64228c38316890eb60cd812f0c0a18ac32788ff114a23d441d8183007a0eb49e48b8f07ab25b4031412f8306065409743ad807a2caa14ec3d505ba25aa097c183025e11440c1829d025e00f4642803d0016191c1f7899b0aaa0b047de808918510a760c1803d053a0eb4228c0c50bb90eb60c1803d053a0eb45c38343190d0eb642d803d06862e3a14ecb2b257a18ac06485dc851f49e481b41ef95ee3794590419bac02002a0c2c395051d060e222800a801f18a4236819b11fe0fec1c18ed08017002c01e8647001e060c2a185550e56448438e8be2801f003c302862d0306150c32788f324b21c4439880ff0dfd060e0058195030504be01e86470aaa04ba007c00b001e06142a18b12830b003c60e800b007a181431588250c9d003e00581950016061401e8b610c0a18b4007864e830b18b4302864f11e647b4b3081838c8e002c2aa803d025f1cac6d991208163091414e400f8a8618b447c883911ea2304479925923da18145758c9f09923ca407f968d0a4e03141d681ef025e1b3427380b1030a060c04387371246003a216c40f2609066e95e8c7e80171adc2288611033610b4005455987ea038490f87830e4910b629a88ff114a23d446088f323da018c1c194a1085a0f645f1442d8b8a07441fa80e1243e1c4c31486050ab210b4ac947918706018a3c1c3f5054a03841ad466b854a19aa308c6110d6d153e5e78be50d0e153a30fc0fb10d5184647a91f10336002c30882af104518460e48be3014a0414459454f8f662f5a228c19b117507ce084810d0051066e316846d033618b400588f323da207a0cdc62d08da066c1fe862d001623cc47f91ed114a47540f98441030203ec14887990b5e0d2c63995e1058f))) (q (ReplayFast.packedGroup 6 0x181429a85ea801f181400786270c9a23d441d82688403168c00141f78c0a189c32688f510760802064c00301921f3424e4105a3e220ec955409d8f9a0fc443b82a708260c240e582a90452089c04e81531e160b6c41340c98006181406481f704e6189c32688f323da2d3c148810501f6043c6f5847484e7002c5ae8cb1020a113c68041f787ea59ea007c6051056003a064c60503ee189c32688f5107609a4064800283ef000c00581f684d332d42b78bb0840322045b741f78d6e181447a883b001e03261f6967a801f2eb46f28cb080070324001800f0a86194447a88ff1076229410081f704e60e0c40c41f784020324007800b022e04a42a1865111fe22940ee88f523e2189c30287f104d20724001840f03ee0c241f988ab105e09cc1bc866f0ada0aac2168007028e0cf20fbc0c9000607dc0648003001e150c32888ff114a0804139c42705ee327a100c0c9001e150c32888ff114a09a40e887730192003c00581170252150c32888ff114a077447992590c0a1fc4134800304020d74633420197aa203430f928683ef0e24668400f84d2000c0648605001609cc0fb800f1a66189c32688f311ee23fc8f688dd10822294b61820105722cb43bf8b468573105408781f523e63acc0c08a1b0bc60684745807100fa05540dc8379071a0e0c6228ced1aa211bcb3b8ce284032f943bf8bfc801f080429a800e84030f641eb8c7483ef181415c83a703ee04a45a3862707061f5a0fbc3f501c208044d48c1d29c637040ef85e302ce154c0fb420181c20fd4678858d0706538c0ef896d02aa059c44f820109e10ae61d3879505710e9e1fc83fb0a7e2d1c152810f01c21cdc173866b050a04f215cc6050572189c3eb42b996ba333442b880f1a5509fe0878447092e26042f185ef03260ae40d042738016032400182690c0a34cc313864d11e647b4b618b610e223072134c003019209a42a1865111ea20ec9e48bcc84d3000c5e680030192002c1348d330c0a189c32688f51076000c6c68c9e84d3181413982691a66189c32688f311fe47b444688a52d86153c5828b71174e0a9420a810f07060fec0c582e7294208dc1d342698f2a09a4313864d11ea20ec13f83fb10da2e9a13fc64d11fe229422080f107b62e72134c73304d109ce139827f0c0a189c32688f323da5b0c47a91f1061215d45b8898907ba1f6c38983bc8aeb1814313854f8c9a4b1447a454787e20a94416898884ff0c245ae8bc90a1e30644c4810f0ae909ce13986050c4e193447a883b04fd1446292944507ab11cc238855f017d09fe668856f179909ce3028ccd179220ac6f24269999a37dc5e44003819218140058003022e150c09485470ef61a4c064800304e623fc45281dd11ea20ec9e4800b022e04a430285430a8e1dec3b7826904fe0f545c2868716e507761c681dc800709fc064860507aa1aa42c0877b0a9e14440318605197223fc45285810ede0ffc00195e105e61a1c58e400386120fcc0e486050b021dbc36a8b07072610447478193033222ac0a3833d2b3a309c00183368a23181465c88f5107616043bd85111646363457d45118c0a32e447f88a511ea20ec2c0876f07fe1444af08d8d05e61a1c57a45118c0a32e447f88a50b021dbc57b8511071a1a1c58a454f8192181435485810ef60f5413f854f0d27018c3028cb911ea47c4ada827f01920f543028cb911fe22942c0876f07fe1a4c1c686871851153e3028cb911ea20ec2c0877b1032181465c88ff114a23d441d85810ede0ffc2a795e11b1a0bcc3438b808a9f0c243028cb911fe22941ff92ad0e6223d42c0876f0daa0f7436c8379071a1a1c2a78b7303fe0ee46ba46a987aa032400587190ee232641ec86a90db11c6613f80c90016181465c88f523e216043b786872b6a0ffc3158c25071a1f5a1eac27f0192002c3bb860507aa16043bd80630e4d0f56302874d07aa18ac3028cef07061c6444e88a311b2193c2da8bc68eef191c064841b10024c0c13f46c18d823a3a3b8c6050e9b228c46c8cb88e4f181465c88ff114a1c9c1c687188e4f181465c88f50b021dec1ff862b23e20f7451b87db01e21d54389837912fe5afc5bb471987fe1a4e1ee84228ce7228c46c846c84ff032420d86050016191c13f85810ee21ddc4008605197223fc45287b311ea47c42c0876f07fe18ac32383dd0e521f6453280f10e2a1c643aa8379071a1b3c3e58c3912521c0c652875e84ff14d431586050a8e193ca6886cb11ea23fc8f888a50f6629641ee896d0fb609fc3ec456d86120e449f681531ac10d762b68017101907be995946502f503261ae80c90e9a2d3a064c35d03de0322337d2bd185518960c481ba8193002c064812916c2164433786250c0a1eba337c6050c4e193447b8841068633d2312cc67081636721a1c18b06e903260058b610a860d0c064862517922e4431392bc8c4b34cc61088f5107624221a1cb610a86181428f86270c9653f447a883b179a1c9c66841ef86ba0d0c0f7434f8ef623921a1c6470686150c1a7840b0ce63c021a7c693001604a4302862b0c490d0e302862b0c9a23d48f88837001604a4302862b0c9a23cc4aa857910c6018a0f7c35d069e18ac302864d11ea47c40f785430b6a56d457b41ef86ba11e4302862b0c9a23cc4aa8579069e07bc1a192bd171d192632688f51076) (q (ReplayFast.packedGroup 6 0x45490f830f01a90ae60948cc10122113c68e42a985ee5aba116c03b27d20416303800b000600ec04e8d2309ca0ae204ec003177e181c005800300760aa4691943b05b608b447a809d19fe23d48f88eaf1076242447f88a5192a0af42138793071a1a1c62f409d861202741f88104845b181c00580031a4650ec47a883b04590b6e303800b00060aa469182b9a87623cc8f68c112d8633fa154c00b0006348c148838f06120fac303943b11ea35d45df42918c0e002c0018d23287623d441d8607177e08b66f28cc28077000c01d8d26840318ac201877b04e617645c540c5880a031201dc6070522000c0058d23287623cc4aa8579007608040318003287623fc45288f523e218ac67f83ff07ba16040788a370f661dbc1bc8755045a330a100c03b0016000c691943b11e625542bc80630b2200ee00580030522348ca1d88f312aa15e447a82a919ce47c467f8bbf07ba35cc1008a37198632543aa803a8553002c0018d23287623cc4aa857919ce000c0058d23287623d441d862b177e098c6f2950b1a42330c0aa84348523181c001828f0daa3042147c0030016348a139c57903160d3a116c3f3039210441848e8f2b3a309c19e832d02a508061ff862b257232e439488f510760f920fbc2ab0051077e1c9857c83ab0e0c53141958bbe23ca0bfc15d2ce504be1f5956e820f11bc66940f5831606245f740db83161dec9054091892e12a40838091097201841db80db038e054cac540e7849e4cc2062c77b059902fe3ae944880770fc40e5841107260c24ace8c27067a0aa4953833700d61b02007c8410685000e062800b0006003c01d80f501ce04bc32281d1088e065432385550c0a50ec47a91f111e6496431387732b6a563c51b85ad0f262cac34f8f0b099207743988c290a4a0e64122868708de02fc5548389233904be32284470251039e005800f01ea1814073943b11e647b4b6188b4823b1cc417140e78d6e23d48f886c681ab039c06a815306d903d601d800f01ea003c00187df0c8e15540ca91290f8e1f0c3dc87ad21f2447c8928001071a0e0c3a086c50f0223ac488845481eb03841fa86050c5211b447a91f1243e1c4cac740c797c60bcc5e9405b87ea038402d40c58c5219ca04fc3912b3900ee01d88670076003c001800b1022027c3028c2111ea20ec1fb815707ba23fc452943f1b1a23cc92c86270a6a31f43c98f0b0e6220ecb3f8d8d23e20704ac784d914820314441409f9022308447a883b1b1a143c5f1404188321a84413403b801e000c005809f0c0a189c32688f323da5b0c47f88a511ea47c451b875500820fc4063803b245e1dca063d22f16dd010631386050c9a23fc452896d11e647b4b61925903ee04743c98f0b0e62031c5cd8535008213245e1852508de17445dd40c78c0a189c32688f523e2563c41d88f324b207042da91d72cfe37940ab84d914ca1442062c3d50a4900ee0e5803b0726027463d409f8f9a04a404f81cb08320a94087882705ce01f42e68290813f2f1c2878c16801f1814005800f022e150c062809f0252189c32588f523e256d4642409f8006027c00780c50ff607b408b80f50a86191c2aa828e818b000c0078117013e181428f85430c4e192c4799259018a31ba05fc7c7017d031639881170a3e189c93f968c817f189c2cc94451dfe3aec62d87e31ea5027e0078117013e11e460386050a86189c32588f323da5a0204fc1170006150c32387fb1e01003e00780030016031c062809f025e02fc1f98605025e189c32688f523e223cc92c864508322c94a1294e9099214d407d81070a56063439881df1e1603e406d8c910f3902fe30286270c9a23d48f895b50c0a189c32688f523e220ec47988dd24b228ac5c381c11d5e542c48485b509b2055ca22855f03aa02fc0bf85a8817f11cc23880be83ab06042cd882701f6149a04fc0c5018e003c00186050016027c1f98d070c4e193447a91f103aa0c241c989630f2621ec33e807d26621a1cb1141d58c0a0ae204fc6050402189c32688f5107647c4af689a9074a5b448f8883b0c0a0754977809e818b0314063416f82aa05bc0b481b903020db2097c9611901031e139800f025e08b406342b98f3e56d4b758bd8818f189c0634273801604bc683822d8bb6000a097c00f0c0a002c09782730006191420c800b26da53a439587fb27d24c948f283b1226e275411681490f4e4d2455442918cce21a2097c00f0c0a002c09782739a0e189c32688f510761e145d84201975a1134640412f801e002c00188110c4e18140fb864d11e647b46f580fb2dd6070c92c84c90a6a225409787fb0e561e4c1cb929d131a360c398867d268208b429285992342456c89a8a47212903263618b9902c22f02007c0c9001e03141008273169d016e9b6942513aa016c0ef427381c2072400182a5082e1e0c2ac92110da61a047be42018192003c06280030f9a18140058201167a5bac58581cb083219149b694e90b990806001800b040209a69b6841903961f34152810f0be1084e3e389d084030fc430287070ca223d410096eb0f1d08069178b9e818b1034001400f8192000c302800b0402003c1fa82690c4e193447b884104e62cf4598818b2dd603145858b4d0832191410942738c0a09cc66e96eb180d09a60078b5d04d209ce07083f526da215c4ea883484d3) (ReplayFast.packedGroup 6 0x994a8d8da30a9216ca04bcc6102be2e0203fc037073e0de400c8949023601fc04b90f307e604cc31082c11d1604a47e48333219e09bc2f8407f89020e7c744841503960abc15292071eca00f415a83310652433c83b913f0432217443291f72506337c887845d015a14a40f1920500fe13e432e911d1b9e438204bc019006e0e7c20a90f301de09d43e4811321e610540e591310a8a09c416e82b5219d00de00c8279006e010c066811b048e025cb3b40378c8e00dc08784450826175201bc25709aa046c24087032262172c09485050a7a44a425884bf094a443c7e480372239046e32385570f2e44a2077d1f303ea41243218a1b13aa04a4077901d0236141213dc7bd068109e600c8e890d3209e408780430c3d09e600c8e890d3243cc8808949082a09ec1f981330c423bec1608e8b025214d47e4815503ea09e40c0866e8d3310540e582a507e2481c7b2864b0222044c05680352c4d192e20a961503e909ee879910104ea09b613d826d04f244c48678d9f1f91187e20a91f303ea190cb0a83b90c3d17c631386070c9a23fc45288f312aa312c32584270bd70bdc614425f821e105412f82e70dae228213bc2770e96541213bd18704ee3f722e6c0df0b15097617582e70dae097229ac3f30222044c0c68534897b0f1c1dc829c896f0f1c1dc8c26853b1ab449d425b8dae48fcaa9873d097a12dc32940198c8e006418483932c72033412d88010c8a509443d82e50409096e1c98309082a072c1f588ab028e25bc613833d258e001c14e81f480331a6c3228d37284a032c0fd8019073e1f142f5854504e9006634d8c5b0d36191406585f104b617c4a1281110c8a07ec065936d082a19cc2e68221044a00646488341067e0a141dc82e90fd60c4c08f45cda84a0a7c1728c6e84b71f3469b936d0c8a07ec2e69425082a17ac13a825b1086532439c86a10d320282350c8e10eca51d437d84e313a9173620a81cb007a173213ac2750a7a2c722f8c7670ec61e8c2f8469b8f8e191cb2888008d33408450e46938e7e1a4c0d786988d273e9c0d990528ce70e7c43c8ea9008e4b1a337cc4b0c0e50ec47b88410f2206e2110c22114391416313850483ef57ac0fb83c7184d09d65c0827518c107de0fb95ea8cd71674a2245dfa78a177c1754041878e0c2402046679b5630845e1464b962e15e458f461f93aa3124302c3c70d4117c608f8f0a8bd70b949e98f5c8bbf0b9c91a92330dc209722eec10f082a072c15283f109ee03947a2868a8bb30a941f8925a8a7f01fc29f458b85564ffa099c4150b163bec05696430265171e33d86770f4116feaf483408b6b189c47988dd2416304a17ec3eb2cf500de34d82fd006e52f22cdcbfb040230722ccd5b7025105060a2814100de029a2c8c2630b1b1714609457d81ca0b522bac539181507161c081c48adb147444a455f90a25a022aac1df11e9030e2d080008007000c66140c181860304636455388de2a4a2a7c53d1671150e14f802725a1102e20586be8a7f0ea4a148f0a8a6b3244b11452b9762341cb838d028a4f2c6c6ad45118446556a12dd48b04b63b8c81045059606098c5ac41bf81b62d62098c1310c4250440df81e489ff340c278c5c51a0d13968f8883b07d22424a8587db017205543898d588217042c6464479907647c423c44d98326507a265c62904c512a615393fe894f132c016449d82d61ea223cc3e505b511d683b857b221d11ce2d0911c88e3189c1fd83dd0c0e1d3a0a7c3fd0b8d0266122840f07321e4c3cd8d832bb60b8cb42811f021204340a787010052026414f446d8c42370222ac1492601113633b92331ef9036e31880da87ef104424b81f507ee050221acd930a0d107e9a2945f0279104e2a494f887f3152422e850487ef064c06f430d878e0c346d0420588265a9a101c203040a224a1eac62f2bb905fe20c95030f2605fa1d3c7e502fd0e4631784c90a662fc21c7c40f048a0e6403594cc865b0be4196434f80ba0b52196c381083d0bee10d92110b7e129c49842dfa5124eea0cfc19f08ed0ae61f98e8b02ce071c0f2429187b25b4a147d3892b5108b693a834524dd067e6ae86e126c60baa0bfc7f901f2385c30d817e832b1fe4aef417f8c8a10643e684fe820b065432540d586fe02760bf8de4801f0a3c303800f013a50ec47f88a5000625b467f409d80060274673400f801e103401d400f801604140948627013a000c00780d5194632b430383dd033d03560948ce703160dfc06a837b114623646d740d58252181c06a8b4b287623dc420969f0ba233da007c291007607b400581050252027401d8003034a0ce419687fb045a0dfc85783a10c0e5baca1d8b0f17a2003c47b422d97e62d0430380ff2bcd067e0cf82fa820b00ec69b8104842f1a9c10b4105813a002c0d2803b000608b41968339020a0ae4392819f05bd0ce60c5818917e50cb665186df17d10b7e31383d70bb90ae63668bfe845b33946078cc107c6061c1bf862d100633f4082c7fb214d035667e8cad136233ea04ec03b013a041406a83f30f9a21dc3c9887b05be3c2a06ac22d020a027401d800300160ae41968607287623d447f91f1114a1de469b80d4865b02446d788f511fe47c44528cff01ab035416dc6072b1d035606a833907120d7455440d58e26109c06a86ff1b65035632281c907ea))))) (q (q (q (ReplayFast.packedGroup 6 0x191c005813328a6059c0028efb07e607240e8802b0c0e5bac483840f06120e4c4558147000e0cf41558029049e56b443d867503023714400876f00d61ec4096934d0446319a099c00501a6002c01585990312181c36a89a928765bac1d288f311ea018c46e91f11aaa0bf43ec8d2f0eaa381c2b9896e8057034c00281d1032e181c40e400581a60fcc0e4800b000a3acca29860702aa301c60983dd005618a460b84db08e223d403188d3081e0c241c9920d0eaa001c155818d049e56b433a81810ede16d2015c00b032e17945fd400581a63bec0058be30c0e001460b943b11e62374015840d0b3500161f38607001656dc58989f1073a082c2e28197183a304c5fd862b1ab61ca420188f511f223dc389871b0e2e4ab45c591f110ea210436584df000a1d54486853d031e0d341a8813303b62f4c3788885048e1f0c8b241db86b2022417a82bf050104ce3238132831f065c5fd95b716260dd41cd8bd282670e744b495b71df618840108d43099e14242e585568057189c204839d07e607241848d551156304c0a3896f000e25a401582ab00521dbca3195ac81a704cc06981db0c0e063c5e38bb107fa26a20c7c6070a1e14ac683876918421b54b7588f51a1a063c66e41db801604cc06986290c8e181c5b78c0717c6305c13184711842304c5fd88f50ed20e4c41d91f109ca1a1412283e510f64c1a069c13303b618b40f18b8f17620f9c069879906961a1c0c08b81071a200a0f1c62d0b2e143c13184fe83b7002c5b785c50996304a0c7c3930f261a1c27241738f261a1a099c00b081a0fac099813f0c0e05cc5e68d3318425bac47a81df19e905ce30386d5178e10f43df413f96de305c61085550b3504ce005840d021218b40998bcd04c61d4a099c00b081a04242028607026604fa0b5c5c5192d04feb7594690aa2241a099c00b081a042421e85c50c5a098c30396eb19d504265b78c1d0c561642077c0631a0610040c38a1e81a718b428783fd120e0eb45c740978aee5bac66e40958a92025203fc2ab0212133c06980b680db0434186404189ae029a00fc6530e7900669768bc4800f0c2421680070679002e00c801f0082002c20a81cb07e20a947a2806d021e09a427b82e70d161b8c06e80d11e3a0a9420a82e70ed201fc6ef8247192101fe0e580a5082a0a9417386e30ed257acb0a926b003a0db48f085ed0bc60cdc2e895f080db002c0e580a507e20a943b4841500da0444089807f056a0b4404b87ef031d025e98d817313aa01440fc85ed15a901fe089811100fe1fbc6a1407f87e20a94b55925b012d01b60e580a500fe0e7c036407f8016072c052876900fd010600f85dd003200f420a8769039602940208219012f0fc41528415039601fc0888113015a314ca0f8007288501fe152841503ea192c3028dde8083187423081730aca16544ea94d8806f0ffc3ea401f801e04cc69b80410f9200640998041072617142e8839f003e09944c0401f803204cc0208393082a171408785d10c8e2484400876900fe0e7c0e580970a62007c13b8539006d007e30e83250666007c6d1835f0b29025e00c813300820e4c20a85c5021e177c2e88647124220041cf809701de46fc8009185238e123413e803681df13d419780ef006d025e099810f027901fe30e846102e62754b238594806f00dc6284041803204cc2e28043021e1da420a864703c609b403f88270082286c0fb809701f2076c08f851110f2561494840978c8a1f3420a8769021e078c2e2861d03960854014849d0ad205ac1dc96650ba2165443c8467012e04fa10ad5851f12144408f87eb0ec107deb0a83b9097a5aa40fb833f23d601f40aa948b0c0e2e0431483e903a757dc0e9407f882a1da408781e304da171430e89211002085403f83c70616181417381fd048e17bc01480df016d01fe20a8769021e078c13685c500fe05ac2e88341067e0ee417382ed2546092203fc10f00fe561412d407f882a072c455833f067a0cdc1558029012601fa136c10f06121364b1c825b8b9a00a210ac25b03fe0f1c1dc821484b7096c12441e38c3a11840b9876b096e078c2ca85671b4104ce099800e849350d43e5421592760a742e38d1e82670064099821504331f1c12442158032191c10a821909b2089412fc801049108663238019042a18743b48219076e0ee412f8249100208949ed89a10ad205ac26688790a4200b212fc64b015a15a40b585be8433006432382150492200410c82248493174408d42198616127210ac76908c205ccaff85d10aae503a0f1c46102e657fc05d4133873a175a050c5d10f2d01fe7c4807f0e79006600c800e812f10541738b19104e0a143a3834080ff092437e829e80db0a943254037987a080462b4019806e19142238019006e2a3420a81db01f2047c3d88acd0b5a1914879942526da032c0fd913105ca275433980a1086e09d201bc0190396191c01b80a5061212ec1c982152c7201fc930911d00da043c4c084470326178c2f780df0b16054c1fc85d480db0e4c88083470236120404b8257048a1a1c38190e10f4e44c40369409227d025e04b826d21e5025e3148c6104c62e0203fc309082a072c1f986971156051a01bc019006e0e7c03f89810086177422289d5258e41dc04b80ef888a111c4c090f301de44c4414825e81df09f41388fc9219e) (q (ReplayFast.packedGroup 6 0x2f0c31689952c66228c46c80f30c9d014e06c882701ca054c23080bb00a60b5201ec11f071200f49b6818102de182404e416f818e05bc09485c5025905be0638647007a5094088800f26da060408f83890c4e05bc0c6847109b6241c47b88ff0f2609b40a994411082229439d81bb084e07b4581808b03d617445c441ed88c203ac3db810482df0e2433388f710820ad40dc412d889e2f0a01ec11f007a182428789b50562147c16e8b12807b047c063812d02521714227803d16d504b64ca8b6e823f020430380fd0ade20ec47a812c81fb02045d880c7823e34dc07e838902de171431480c705921f82063c11f01fa0e243038995056611c4a1d88ff114a2fec2138099018d05be2278c1301fa0e2431683fd0fc1047e124820b01fa0f5c0b78389089e07b412d800f0c0e191ca1d847111ea018c8f8879304da1f643ed87550e26510408f822483db07b4170416f889e2d6412d80fd0492082c1c4844f16b2003c303864507ae0c5c323943b11ea23dc8f888410fb21f6c389816f044a17440508d930aae431c109831a8567181c31383d7001e0e24a1d8d4501da1f8447a81550756221c8f883210fb6083cb29420b841603f412482b316260e2416e82e1934e109a16ec2f717c50ace07e899504b509268ee800e841703f4454803d8c0e0ff401e880f16b103f610580fd1a6e03f412480811a0e0204303943b11ee210460396eb19ba0264625838b0c4a023c15942498102181c124864d11ea47c43c440fd81fa082e2e282dc81fb03f404086470252082c0078b4f0c0e0f8c3ab88f511f247c445e87db0e26089422484590aa633e2112c18d020a03a4170816904490b8655285d10bea155cb1e40fd85ba17140408129169e03f460342dd8102088e2278d0284170204111812882f705340bd41ed96b20bdc64b40f38a722f1c2e18bba810f15d42e18c168103168c00281ed0c0e021c69b800f041618a43fd95b717da2e6c66586951352098c2008cc703a632a430e81552cf64e4494e8793072e0edc2f6873901e651043e5868f010107b631486070c9a021c00795b70416113c3fd80051a6e23cc47a91ed107615bc5e38b6f17862e3c755890701320e5c5c09547093d021e2d182dd010e07b41608005010e2ce216ec087041604a4002854f0212194447991ed2d022fb2160c005173657d4639408785820b7432287fb041616b48f280f902521dbc39889b50a7a241c32888f311ba189c1bf818b2c8a021a160c2c105bb176c3fd820b2a6604a40d289b5214e06245b742d7872a56ecad142c1841607b409489b516050afeadb800e856b05845e141e580420792091c1230851079e9a2953103cd021e0c58627010d0ace2e88cf88487212442081bc820b17448dc40fd8c0e157a043c429020a23cc47b80fd111a237442083570b4e16a41a181bb0ac2021c12142ab88ee55ac341876c812b0fa40c481c10aba057c8a192f7108a47b446e83d5012a37aa14fc3b72da90a762ae8391089612bc46540cf8506033a142d2772a4601ec0fa428382ba05845d541058c4e0412140c3a9151909e6a03927704ef01ec09e426984d2111c2f785e3130201fc24b95710326054c1dc80df08c207fc920850a84eb043c1fb427388de45f2136c645040909a669b88630505040e68196971969040628e810302022254374859d0e8a158a005c6b100150996318827284330e6410c413187de04c212ec67b071d02fe30680be842f03742ec40d981b212a201fc03f042d096e2e2812884a70acc8634235a46608d20b2c3e10c0605940e9c62d03a50926313862d1805088e1118d0281e318ac0784227928e59740314223915a36aa078c3ff01e1086620b8793274d08561da8be083ef182423c41eb85ee2c0a0f1d5cd0e620d220edc2c718e5063e8f689550a2d06360c680f31e15063607986a4823f117c08f413f8a62050a099c00518e504b62148b4e8213001459c40ef8a361c32073c8f312aa15e403140d3887e077a04bc02103cd02560f5851b0b4900f629e852e805746442d0919c80170a1c12e4005800a003c015806d007a1f341f8800b012a0c244268e8712c621ec07387a8812b0014007802b00da477404a406d8f9a105c7b283f101ca01b4a588114812b002c002803d034a147ca7e802b0f9a105c7b2800f07e20a9404b80b901d625c439d8095031238948538f450da61ee43e387b712490256303943b11ea20ec04a967f08e22d9204bc41707e20a94a58921105ae0d6c1688115083a0c3411383372af61a4a04ad22f16cd01b61f882a501ca01fc2ec82d706b601b4014402b800a53f432388012606191c00294fd1002002c069802b0b2e06240d290a68057034c002800f07e20a9428f80e505ae1c4c04a802b1d66025a015c095000a003c1f882a501ca0b5c390871305a20d6c908807f01a6191ca7e8801012e18846a2852d005653ac08440978c0e143cb758ba707ba1ca204ac00507e2034ca7e80971d66025204bc00501a653f4077809681a7002c2cd80050a3e04b475980d2825b001400783f1054a039416b872106b6484403f864729fa200406986211a8a14b4346802b021306342ea810d09c60b8425387cb04a61bca069c00507e2002c084813e812b181c31696eb0c9a167c5cf402b80fe514c071818d021a0252003c40f049e0dda002c00f01a6) (ReplayFast.packedGroup 6 0x17c315864d11ea20ec2b78017025901fe314806b8c120e1c326406187ae0e240784053802e2ec2017c09d002f014c15f8005002e09240d4860700c200bc31583ff0b024ab407892b90ede1cc41bc838303b60b8c654406180a60afc043405380d600bc0298061002e04cc17b866480c3014c035802f07fe01fc0408017000a147c1008ca90fde00f401d8d4502d202b404b8061054a1054127853d05e2194439889fd11e501ae03f802f0132020401e803b010e14f432888f7108201aa04cc081002e001401e803b166204c407e812904022cba03fc02f0c5602641ff805300fe23fc45280af11ea47c400b800518e600f401d83f5054a03b4ab382da8133001400b8081082a014c06c862b007a00ec310807f11e6255404383ef0262504429e924f11da04a405c932b040207d407d826b011232a40c28c38810f001400b8cb48103181c00b800500a603646c08005002e2fb203fc017000a21fa029c017021100be00b800501b1005e02980170712106c01e803b0c8e00bc040880100fe02643d988a311b202842cb80870ca1028600b80990f66228c46c803d0076106c1c4802f0102191c400807f00a636bc60b4099807a00ec00b841b071200bc0408647100201fc0298c1c80ff038c03f80911162271488084b92b0a586204bc1112c85020604085c5005d020600b812901021ecc45188d90ca2028401740818c4e005c1c4803d16c20acc26d82a9193d00be0298017005e017c31587b3114623646ad8081088a304a040c01700be18ac1c483d721221cc4017841b000a00f401d86471002020420a810f03ea22c44e2910102920ee437a81b5034d020602f862b002e1ecc45188d91ab6014c609402f80be18ac00b87b3114623646ad802f0ca1017e22780de80a7005c1eb862d0bc2018c01e803b00a6038c00b838907ae58cc44d89550c5a025cad4876f21221cc41fe80811c3203ecb21880303021b2425c4053802e0e241eb96331136255431680972b521dbc848873101020ff470c80fb100606042f0899503d2106c01e803b0252014cb2181e90d92017c10a84b8812f020400b899501e5020600b838901020f5cb1988a311b2226c0c78650810318b400b838907ae58cc45188d91ab6037a035c3ef0c42504420588ed263e05541bc95410a51005e22780d7002e020401e803b00d6166409885890b1901ae04c803d0076005c035859901d2171404b40e9802e0204073c3970c0e18ac326965d11e501ae00b808101ae00f401d83e30e521c4c18886070c56193447a91f10fb223dc42088f312aa47b41f782bf0c4200144ff809701fa17440738c0b020606040c28bd303ce02a403540e7807a00ec00b80810c56181c32688f523e20f8c39487130622035c47991ed13fe025c07e83970fb223dc420895507de0afc310800517b6022c0818181030a079c5e980a9071606f418f8fcc812f0e5c22783ef081200f401d8621000a304ca08842f11da1eb40f7405f92aa47b4310832708b657346bf80fb03021cc43b796430d92018402f809681af005c15f80810c5600f401d80d70c0e0f8c326872911ea1c4c8f883110fb21d6c3ac80e9026203f4073812881d318ac303864d11e62554595871713262c4c36a96eb2b9a35fc39a86f681af005c15f844f16b101ae1c5808904223f343e38fd0802f088c27880810c56041c08b8647007a00ec1f187290e26181c111832b100225dc36a8c070a7a337400b8d0b020a131c26684cf08be1184275806b02a63da485d866b2399005e01e803b01ae03a405c862b0c0e1934479895502a632141ac8c4b048a16bc91d80172cc60982083c223169e17442788647007a200430380810b2e25dc36a8c07082a0244083828522390266040897700c50206303803d01320afc0858081023e08ec098853d0c52193c47991ed183a581467a411f8c0e00f4a1d88f7108233d41a1899b18cd020604080988217026415f844f0102042c11d85c501bd042e2278607007a00ec06f80fd0abe3072081c08b02460c740db4081857e020207ec3ef0ce103ce2e2803d1a65037e01e8d2e81b300f4668409d807a2f3204cc03d1a1902065b0803d800a00f2029c90717f62d143098cdc807b00f404e80531a6e2fb2029c03d00a631cc04e862901020f7430383fd0a1e17844838099058e4ae2029c03d013a003c314808108da2e6c287826317da331c0298ca908e2031e2e28cca80a70a9420b810f05ce209c9ed836706d61d840c687b700a50276040803d07ba181c59c809d18e6000c17b80c717da153c3148429257623fc1fd88a503ba109c61c83790582074431089070f26576c10c819903260edc0f240c7807a34ec59c409d807a2ce404083dd0c0e147c313809d173619243098cc317da153c32788f5107647c448491d705b628dc05c81550e261d549b6942508e20b640888ca9198e0ebc0a9409d8a3e189c01e86070102153c32788f523e20b6c00187130655020601e8081196900f601e800f013a18244da856f109e254c06383891bee0ac41d59355041e113c7578713057615f40b58c98818f02744da808109e20c5c081409d807a003c06380fd07120274087807f104e0604303844f178606342e28bc7287611c447a88f7120e47c4420810b0326054c16d81b901be118438989aa813b031c5b780c701fa0f5c1c48607089e))) (q (ReplayFast.packedGroup 6 0x5260c38189168a10e45ae413382662d8422d91ed1136115c1c6847f163904ce3f2803682631f945a2412d8b9200da08cd64b1092222419141098e8214543c040e18c7a10641d394e90199034e1c983091136034c44e40c587ba0ffc318838d05f2288c0189091100a04248ef40959932017c2e985cf191e325c08c8be3012a2e3c02f80c502aa058404c80e0818b18cc0c4855d012a2e3c0628c852d86215440b85a51082214c46981b7090e1462062c05f0ffe0fbcaae956f193e031463e40958c66183c04a411980be18fc2e78c970ba6323c64c8119171e19fc642812d193e0e9c20c87e526da316c10982ef29d231f49488383138a36444c8412d8aba383c1328021062a018a08cc05f0b9e325c2e98c8f02be046401083e92a1621144248955108204b41bc81311656022c0db818103165c0c63e8c850fca3a3c64f876f0c6256a2098d54f00bd04b602f863f2e1a06040c5898318f9046602f85c90b9e326408c8c96824f0574121950a82471ffc4a4411f8ff6005a08ed0671f6e478ca36411b8b922d72086c6770955007e935801e81f306240c58bfa81cf37d46a781ad1c49036e1bf83030eba1f7201ac3f107a6314c01a80dd00f102ce01d8097020603f400781c5007901e61db94c08043014c2e7807917da014c010954f1671008606d805300f22fb466380e719a202cc665855d041a32d41328ca90a6e0fd4639863f082207e40c9818129d20ffc30d860d1e9e0bdc0578cc31b12226c39780210e26237414a81e10176015499f8cbe81b7331c0738cd10166332c029807917da18fc5cd815f01f22ce46b488451092174c46e8841197e036c0458ca9036e1044a2340f980a601e4aa78bec81cf02cc665860d00a601e45f6863f0f9a10643fc80f90e624db4a74811b07622ce40a486010ba604346618cbf01ce2e6a08dc11700f22fb402987f901f216b420c87cd016618fc9b694e9076205240868b9b02be174c6c88cbf01163e72086c63f0c36128414489df26bd042e31981890d79042638487410d3e184203cc079196a0ff40708b9b0166332c0298bb510a620eca95956280f301e4055810b02123342085cda700a5042602985c90f6a0e5c66580010ef632a2001c0032b89026e001809a820f000c570410580063452081c0031a6104060018d2481fb000c67940f380063462070c003199e172466580f301c23344a4a8ca901fa570465a40fd81c233442028bb510b2257407e8d7e81e7000c0708cd1080a333c0798ccb176a21644ae87ff1afe32d407ec76f01f903ce0798b3901c2334403c8cb507ba2a6c654879926d603f60708cd107ba2a6c65480f3167247b442c889b12ba115c0ee95cd06f2047461c40f38006333c0798cb50ffe03cc42f8cb481e7000c667861b1b8231cc0708cd107b203cc54d8ca881e702cc6658003199e186c6e08c7307b203846688405176a188c42c838d12ba078c61c40e18006333c07081951995038600180e1198e333caae8cb50ff20ff416680f18ede037a070c0030b9e333a059c0030b92333a03cc0030ffe333a02ec05d06ba0e64070880d262a01dc03c87b10b5d0176406824500ba0b2c14b80b3026a5a2a02ed287101a0914152840f01e20434128805d061e04541e9923325260ef2078c0b31aee5a8498d968b040e087494986ab053503a61528cdb243d039e0af829c805b1f3c3e8802c81b31fe406c80df882e540a06cc3b32ba5035e87186b9201d031e03a847c817718bc2ae8d8481430cd415d82bd203d027635888068133186c745409780062f2a043c63107fe070430a819b23da255422d83271afe57342ce856c8103000c229407f89ea5372035cfd722de049c8124061800606aa02fc0031939015e23b86db0555014e0018cce807b000c632403b8006306a01bc00316bd00be0018d2c802f000c69a400f80063422002c2a507e2151c01a82d08007001400b8003001e00bc01e805707d200ec3158037088a149c6638ccb040209a46544037807618ac00b83e900ae000c0178527196a331c01b873109ee31cc02980c680af00bc5f6803b0c56005c304802f0daa098c66585c5198d014e610866503ee23d2001c02f007618ac00b8053000657e46394003802e015c303805f005e00f43238801007618ac00b83e90006193439488f50e2620ec8f8950b121247f40aa80b90eaa02ec22c811a80bf005c01d862b005e098c6634053805e2ce200bc02f002e2e6a01dc0d9005f017c315806b00be00bc029803b002e241c1008061088a2dba030c017178d00be029802f0c0e207431681c30c120f840b281d30c9a058c0ac806111e500be017860907c205740e9405380be18ac035805280c325548f68405064e116cae68d7f04060402029c03b001e00f4323805300c2025c13a84450a9209a42ea406180a6039c02f405380be014c303806080bf01fc017403b810218ac035805f04b600ec04086070c56193447989550af2241a040c05f010200ba01dc05f007602064da825a80af147c1f6859f184100ee02f825b0102017c01788630c0e18ac32680870daa025c01e803b072e23cc46e895500ae551c00b80990cd22e3a04cc0171701015e1cb862b081e09148f381850ede06041b484b30b4e1cc42ad82e9055a174402b8542812f005c5b74087802e2c0a040c05f007a191c12f405f8c0e) (q (ReplayFast.packedGroup 6 0x19c8338fb7008e4d04b3481748113025c04d802102ba045c03382570716022408e406782e2019c1cb800f0156005c1c980211ae6025c0489601005e26c40814067872e003c1bc80ab032600dc01d845711360f7400b862302060e4c0108d731c1e025c033802e832702ac00b803b0c720e5c0078379073200f417c8690815702ac1cb800e815702ac0b8c0370f8e0182055c37907ba02ac01d8171031f06040c6c637100505c64b18021015600ec1bc815987ba188c4078103021b171401740aba6da0f7420d837903020d940ce8361151a040c0ac8021073226c401e802f0122025c30a965717f20ac40ae965910920eac1378ca6804f1ffc0134041a4e649d2013c40908620ee4055816f0ba60e840138041021a152c3da85cf0ffa1134231416b8b9e1192086c40908620ee405583a10ba605bc3da85cf0ffa0514028844d08d101060258040804f02ac1d0840908620ee4ab2816f004e18642a58d4d0b6626b4086801f1ef9009e05583a1081210c41dc816f004e11343da9502804f5594204872b01560e842e9802708620ee426e925d2a9e05bc11785c90f92173c0cf816b02e23b9c09a818c8203040419c8ce4831b1e9404a417183ae03520b5c1a504aa302482940278812137492e83ca8007218c013803d2a6a05ac013839700061ec43d69177233e09f41388fe728be45520b7c003072e4f32013d5bd05ae0e5412280032a6a1024215922b077256fc3d58299004e08d20b5c37901561eb4001c397081e1afc05580030ffe025a001c003015605ac3ff8259002d05ae05587ff00064c341dc81ff081e0edc1b8818102d618d401d84050fa505aea9a80208007000c05540a181425892029c56b0626068a001c40f2a6a4c341db83ed06de0914172841f0ffe00f4029838b000643020b4c05d0e3a30a20b2c40f2b0d033e0678283172504b6010815d0259058e8c59191090e3f8a0afc3d9149a108a0acc87b1001054e25694068293163c22a41198cfa4d7206ac0d50f16197c3fb410b9b96039a080c339030e303a06ac78b01aa12442418ff481ab3fb424591a481a3179ca0940c58c32353495885ef2b3102de15380d1016e1344133405d8202009467f805d07d60e743ff922c80bb040402e802519fe0604b818c11031255a202ec02519fe04043ff805d1a4e03146088639080a00840128cff02021f4c5df83ef08b62154447956900ba349c0128cff0fea55bc67340c5804204040128cff0cfe2efcb2b884911aa173c690875d017e0464691960119cd017602e8021004a33fc08080c52e060604aae8bbf0c2a042c06a8ce68217009467f93e9018b04040128cff2aba2efc3fe876f182201740109657108a223415187e519cd0176012840d19fd009602e8d27004a2efc08080c51822186c6be8307022206840108e0f2abd031602e8d2702a6348c0a480372d862654a4a91ed0042339c44d847f03ba317a02ec101004a2efc1ee81531a461f941d38ce7182218cc2f0402582a60404691802500ba30441fe810b2abd00966918149006e04043fc8d2707fe35cc30a8021145e32541f88025245e52a4673405d9a46052401b8abb02b2349c1ff8d730c2a00840628a2f18be32541cf821f05f6256402e857919cd056669181010fca2a34673876f07f6062c0ac80210c2a0bfa0acc1010fca339c0a4803707060b0c64a83db1a46062cb868d210ed231040aa894518be0d0c385813082a7172408041498202052460885c90b9e174c6918d211b0e34420a4d54f020104ce6b9802082630fec196412d856a008205dc3ff051d00de01b8131113a47c405d80211b8e054a05dc131113a47c441d889b12aa02ec5a783dd13260c5c0998b2b106e2d5c0a48b0303821854484950b23fa3abc15b869f07ca1c5c0968b6107fe18d440587e70fd21d0c36586cf1252057c3af412d825a2c4c01b87f91c2e174c1408b5d04e62d520a4c037025a2c4c31f80ca826704c444e812d162600dc1f88133168a0c540ef8b02826704b45898037026608c4581413381762d3c1fd813307e204c444e883b1136255401b803112121c4c05c8e99045254ac5ac85c516ba15e406c8b6082670fc4098889d23e220ec05d8b4f02662c0ca8591fd03be05543aa8b45128a0e0458e4133825a2c4c01b831508a104c605d8b4f006e04c45b087e512da2d12098c0bb169e0f741ff842308a202ec5a783dd07fe108c1bc812d162600dc220838d00422c7418a84bb16062d7431886870ede1f9c4ac8955043e066c595411b913611ec21340bb826200840968b13006e5c0c0c085cf16b2046c5a2960116ba02fc46888dd0ba602ea08dc131004200dc0968b130b9e2d643ae867f16060c8c4458899017e046a098c12d1626048c01b412d826604b45ae8131132a2d3a098c12d16ba18cc099803702922d843fe876f0a0204c20a4c12d16ba04cc202814916061854b744149825a2d74099803712ee2d141f783ce826704cc01040bb81762d52099c149072604cc0c0818916ba1e64a3d414983d200dc5a2814916c21fe409681a502b105260a48b4f07ba2a6a0acc15916b904ce0a48133169d05660c490a68293052401b87ff03d204bc2e481a4829310345b084050c720e7401b87ff0292116c096885516ba205c0ac8b032b72555c2038171037e2d120acc03725ee057c0a9c5cf16b1) (ReplayFast.packedGroup 6 0x18fcb008ce11a22032c1c185c1197e108468940bb817a2eec0e48065018202ec05e8bbb07ba2a6c6058231000503060608cbe817b02f4060802107e2086c1cf843305f502f605e80d319c20f74076813118a903b644e800300da034c670889b12aa15e409485c1107603866b48d1281a7030401083f107ba01b41ff839303be0cec44e8c55242e1092060c0c118160ffc220889b23da598405e40c187fe000c5fc82311775026e4ca809a817b01b401b40bb909a338205bc5cf000502ce67081a518123162036c3dd0062302c54d8ce1015601b468b8c55132a11fc01040ab8b92000a04dc5c1025101a61ff806902bd01b61c6863907ba115c2f0862319c204140368bbb1ae6034c65e406d871a01b404d812880db560c1c68c8f07b20bcc0a78d16807718e41ee85e119c200ec1c6806d022e02ac094406d80760e34036403b87ba07442028623025200ec65e815f0086343a036c0371a2e0f7431c85e119c2062431193590e620d24618804300d902ae0328405176a47b444d81c91af602ac635847f183d02ae4268020813710145da91ed1136115a04bc12f19c20694b2640918b9e344a036c38319c201b4044c7e51a3501b61c6958300da307c0348c4c80db0e0c23f8ce080d30de4ada8291128e5974670406795f249e45cb406181822cd200dc4770d061a0493b801b003a1baa02fc3851941016e02d85c902521f9467087f9151a4774070876f0042486c125405b87ba17240948c0b0fca33841c1814f01b2486c07682a507ea0d6a012c5c90252173c3fc817f004a302c5028d12807b1f94670403b9772560c645403587fe057a018d54f000500be0368417042e1f347b281f324c61ce42ac82a505ce0fc405b802f048e05940018027006201f44138bb1046e2e044838b6f070218dc01a8859258100d64488195178e06443fc80f106ad00c600182170f9a105c7b281f3054a01b41f880b7005e135c93180e9017202ac26480310c2a242442588c5027e139a018c71305a608a406c402f84a200d200bd36d00ee5092007c28d05d5000e00180fd005e00ec0c38401001e00c400b86370fa6217c04b4017806200f402f83df000603f4017803b030e10040e1800f06fe0c0c20487fb002e4d6422d873110a6215444783532aa2202a01ec03d001e047c00180fd005e00ec0c38401001e00c41bf830326b2116c3988855111e0d4c11b8812807b000c07e802f0076061c200800f00620c5c03080370c6e1f4c04b83c124b900be01e802f0ff6003a01ec02f00c234dc01b402f802e003c018800301fa25dc081867f00ce025a007c031000603f40178037001e00f400b8977088a040a01ec02f006e34dc007c031001e0f5c00180fd06fe00ec0c3818c805f000c07e8031001e0dfc1fd8441113e210438f802f0b8a040c0c585d12d3e03ca018c0211242008400783dd00d2040c044800301fa062c1c183fb020e25b402d889b113a025c01e88dd0382185451188052d9a00c401787550e261a7c48e805f056e1c5c2e8880b01e60c14317846f0ebe16a4494877d0d9d01a6007800301fa25b400180fd113647b40348ec1007501a600180fd001e0e0c1fd809b006e01a404b8a230219016e2cb809b006e0f7400180fd070625b4311889d007647c4021805b00ba56d402f403d807a000c07e818b0042026c01b800f07ba0e0c04b970d0c2a02243e6859707f6041c4b68031100a5b34059889b113a1a7c446883b2a16056c0ab80910eea1df43af89290d9e1c5c38a805f015701b402e40918042000c07e838307f6041c1ab835504720c0418289890ebe017c49480bd0dc9022600180fd001e0e0c00b877b0c6202ea033d6970219000e0338037010200ec001800f07fa03bc2f4802080cf03bc0108003001e0f5c040803b01560e240c74003800600dc030808100761fec00b80670112575401e406787de101c033842a8103019c04081090c8a0244223803682130674320954a8123045c07780210102024400783890c8a019c0818205101e00bc2e880f30aae4fbc29d8904812305bc33f810e8103042401b80810121043e01b8091ac020242040c1090cfe020401b4109802e03bc0b78711001e00846b9809681df026c01b80ef012e056413f803a81df03bc0ac803a81df026c01b8615038205bc007830900ce072ca2d8103021e029402f810907fe005c4b1879302e600f429f82f3071a18bc8b6811b209603bc8ba4109813600dc0b7800f03960c24033945b014a017c30a8317068e04740ae87df12c61e4c0b9803d0a7e0bcc1c6916d2496362451191750da21a7c084415d821e0c24033945b020610440078017100218c43f495a90e1e1dbc01e9297071a4f14827411d92b2255408e4159813600dc0b7800f0612019c1fe8171012e05640ae96c3002e040c22d879903020d2a0b8c09b006e05bc00783fd07ba355401781970206188c166838d0ede1a1c01e415d813600dc0b7800f07fa258c0c0830900ce056431b81f082b3214c8f6811d9aea066c1f8805e815705bc055803b0042003c1c48158815700840b7800f01561c4404b40ab9ae6005c08788268123024404b808b01e6026c01096970ba200ba048c0970136008408180910712003cb078959107e01843fd80170c62022401e8097013600840ae8185030206da048c089007a025c04d802102ba)))) (q (q (ReplayFast.packedGroup 6 0x341c03f8d330b9e34a4707802080ff557430d8dc11a0e326406d802100863acc9c78e8b02da04fc0b3805d0e561c7487682f318c607cc6fc8093048e0bac2a6807f27de034a06dd55d1a0e186c6e08c9907b2173c4d687e51a52152c67781610c1a017438e80da82b700c460b41599f7203bc7df41519f4a03547d0414f82a2053c07880ef1fc905468c58fe301fa465a0a7cfdf018246320a3d0b501e242ca09fc61b057104ce00181330cee174c4f184688267174c23b412f8f9209ea052c54b138a038c052412b8256032c0708ff082573fec07891a881a73f0488480d32229049e7e4910f01a64472082c38d020904967e1911701da034c896910b0b9e597a08fc12f1f7904561da92968227443c89480cb22390446a6e8ac10289035e06b8111220e032c889411181de0354881410da1ee43d406690fa81ff465c8c580cd232103ae96587ca81af444488280cd223d02b680080d3237d029630c866301a24ac492b805502110206047911c80f702ac04a4067876a4e52002c12b03960014052807b01020be4033812700410206040800480f7001404081cb000a1f940958231014a312c63381331701019e09582311761010618c908c800b029c0a7815101163edc00280fb0081001603380b7000a022c0a880ad05f201ec1ee8c3516f502b667d8c4717520fa40824041829e0104046c08b1f7901ee05b811e80cf0e8c001814f0082354c002806701163d247de80990b9203ec11f81011f4d019e3e384a080835bfc002c003000a0234020812b02a2053c06b83a328ee13cc3e485c91aba048a002c08d000a045c020853102a2053c05c84f5262a01ec09187b1024a019c3e48fb6811b010400280ff02a2053c7c984f51f3240f481f80fd0f924112033c0ff022e051cb76400582560a940a8814f0c7e0234088811300ce03ac002408d882a58540fe4067825605440a781110226019c002c0050746035a033c0ad008204ac20a863f0c3213b427d83bd241d010609582a50c3205440a781171aa602340e58111082a044c0208067021a02ac0948089011e4642086c0eb054a0e8c16283f123c232443918115027e0432033c067000a0e8a09fd5532caa48e2086c03d0b9e11a2046c14f022e26b42e48129034a04fc17c808d021a3e9a0abd0f721f203847db415182a2055c0a88c4a82af0e1466e415185f20e0c621405f80be30ec1bf8c2e80bf0e2c02f414f822e02a20a3c2f9011a301c3518d0c827f319c621949517a503fe09f80ff180d04fe17c80ff17a504c67f780cb1ff104768d891bd01a63ffa05ac0b5023904be88f80fd2209048e0918fb91f7e03347dd4079808a012403c412b82560be417a8c84825717ac62541258ff2037a091c123220e034c889412381da03f4881411f9a060be4630411d89da134a08dc54d00050466a038d5d0285043e08c8370821b33740c38c068213173c2e99596820f19f4b5d866c820b016c61a40078932001a081c49b000d03f62498006811b023400340fb8a82001a079c533000d03c6248800681df123c00340ed891a001a070c48b000d0356244800681a7121c00340cd890a001a065c483000d030624a800680db0c2403640bd8d12097205dc5bb02a100b60168d3e81670e341c48383185902be68180212d2e2ec2050c2af086a0282053c5d30005026e2e7865b0caa531a045c08b000d022629d800680d71864001406780d602247cb406180c2019a04bc015003a029a043c087000d024660381891a0d01660038059221d023e2378006808310549398041033e0d14a88408982560494814408782c6578c7ef848b231101b61c996da80d30e4c0a3834080b7023c003403d898a035400340258896001e00380b7007a00940708bba807b016c65f8003108a47b4034803d0246302a034c05b000602ac65e812300061ffc65e83eb073a4c94ab78c511812025a01eceab13fe00f202dc0030156212446a85cf1a2e02fc689403d8112338201dc7ff0005001e0038cf8804b001c0c18cf8800f01b420b80030c7a001c0f481950fca1fe43f987b50165001e0038d1b1816000c01282af2a9e486c3774025991e021c08b800300da00ec5dd80250006045c02d403b8076302c001806d010e045c0488129013601a444d91ed1d5600f2034c069197d026e1f896c3245e214a048c1950005021e036803b0006021c0488b0d2b062f6a048c003010e1f341fe8c8f2b060f740489633088250fc1bc8b3304123382048c0032b060ff444d91ed176a0654094406980d2000a043cbbb000600dc647802f197e5a5c048406986f600f201dc03b00d101b60038d1a80d32eec0038d1b00060f6caa781950fca173c0948ce103aa344a01dc0030462323a003c06d006e001c6f480bd000e02ec1ff8bdb2c6a02ba003c0c11816001c6b1800701760f74b308a9b23da2164670889b12ba07740f18c1e800f03043b780bb00da0ffc0018b27161a18d40e18007177618540cd8087051647b44aa812919c20c9c22d87e90c7603ec28e81810e62489c44a936306f9001e0368b0d01762c9c0348b5101362ccc1ee8a9b19c23bec0018eb3019a1cbc01d8363000d026e03680031c1e026c5a940c180da00dc05ec0bb191e000c1ff80af113a20ec7528bbb00da47c444d895505ee3d3c05e81290af2338418a80211b8e024205ec3ff0006) (q (ReplayFast.packedGroup 6 0x4d9405b814500a211a433d92fb29ba023c0a1806500ee1be427e81930332482401e408f8b6e5af433b808e81b75ce406b40d3823e051c07e80c1216103167f18fe101aa3f9205ac67d0322063a041c08301fd01fe03f80cb01e23eea059c0090281020e04180cb01de464a04ed0f5019643da048c33f06820fc46cf408f801205942344083a31a03548c4407580d6063a039c18d032e52d42c784f509d601cc0ed4013831a065c2328463002619ec33c86b309a6076a039c055029a255cb564067a4ee11dc00e93ea80b7016c096805382a23e8a027c11d026203c407091a6805f00bc00480ab0232044a017c009016e00bc08840458dae1aac06c926a805f002403581b90156046405b8165021211a4062803d008a04d40179233001244740279128805f48cc01782ea807b002401e86af012500f600480b7007a48cc029405d81da03547d140538012060409280530a2644a2029c00900a6444201ed4bf0d6200f2029c009007a02dca6e80e500f6014c06091c122f60aec8ab40539fb23fdc15d8fce809f035428991ce806b07545d0402f80e6505a007c09120dd002601a80db0236002405b8ac08013002409e800f01b6046c01a9285009e014c172802f05aa045c0ad90ed2032432c457912a80a70b9414d404f806a036c08d8074806b00bc0078009023605740418127006a1b5c04e82d500a500d6007802f0236002406d805d02ba020c027402f81b61cac08d80db006a003c32c926b01be105c047800901d200bc0be929300421ad40598389021a048c9ec813900cd02ce9b180b2811f036c02e81a1099200c460386370386003c398811b0a6202ac683808f0a4a232c05b805d1a06182c2ae88828107002408d816c80eb02dc952400f801e01d406d811b250a002405a804b02be00c404180d30e561e92069c1a1190a30a45f183dd0536091431b85e118f9020e0418055002a036c08d9285042e0d3c010803504824d2205ac0db023605ac03a40838236036c008816a80eb020c007811b00ea057402c40758012046c03a40838236036c0418659001e017405a8009023602ac13c40b5801205fc08d812301a604e405a901309c2440a05ac0cd02c240fa048d06b019a41a2027c17f223a0334887400f801e1b74027813905d5013e00786db01b6046c02740838cee02dc23140538f4a01ea026c0ab0121003e08d80db03060134007804f82ba02dc9528126801f04e4007404d8236060c38286af009a0bac08d87b1001200c409e8ae9081e0bb41e387c90156043a026c11b027205740934009832e063408d8009016a1a0402680ab08ed01360ae813b032a046c09340098156039c004813702ba013402780b70f624bec34186890ea2037c39e82eb00fa06a4029404d823604ec07396e5001217e42fb8137016e1f243de869301ba01340a6817702e607643a881c7067a4a8c04140e7801217e42fb81950276046c09185ab01cd013e2fc85f7009d039e23b92770d06007405b857081bb02dc05585f90bee026c97d8692809f1614900400983b6002438981db0012039c06e804f1cb6394415d807a81cf02dc0ee81db07760f340e781c901b603dc16981cd005204ec0bb80e703ae01f40ef823307860f240e580ab0f625a140d241df8f920eec1e4887c83bb076c1dd83cd039e072406d80f705a607341e881950d6208a435d88db2a2e075e08d81db032a04ec0858122832b036c08d892729ba4a1402892090cf2065405a81970b06075c0edc1750bfd075e0e483bb079a1be416996ce83a3427c0e8909c83ab062c0c38b6c83a700945f941d18196426a08fcfad1f5203bc7d740c78cb21cac04e872c806b196408f846b01561f0c0638034823f0744056815d016e1f0c80a811e83a3057432c822d03a21f0c01a41d182ca4f520e2d405059e050a020c31b00810226044803682d301ac0e7921882b74b5c0b4400382b6000a092c125000504fe09f8002804f009c0014035806a000a052c0a50005042608480028137026c00141c1a4ae000a0b5c16b00050316062800281a3034400141bf8f76000a04cc0990005036606c800281bf037c00141bd8b62000a0ddc50d000506e64d68002836f128400141b5852a000a0d5c22b000506a61838002834f549400141a183ae000a0cfd583000506769c9800283374d7c00141998cae000a0cbc6550005065630b8002832718f400141918c7e000a0c7c6630005063632d8002830b186c00141838db64d8c1a282ea803f000c30c86d7003d06060b2803c82ff44ac80b84e1220d05ee724850682eb000c2e9806482e717fc2c3817a8243048401b4171ab1a000a0b7ce2f000505b63708075a4ea01d413b41678f1a53320b2c04b02c904ae2ae84c0815b02b401b40938256024a0b2c0510289058e64193a082c3148c88580cd2259057e02d8fb11f7e09c47da40b3854a17cc173406fa13a4284066909a805b4a9c016400582be000c00285d30115001608b806f0cfe00147da405f8166017a0afc031006d0576330800280df01bc03885bd29aa4d7a037c63f281a07e403783b529b5056e30c93d6827f554c9df87b101bd036e2a5800281a7442489580cd222902b607d805c812702b48d9407f9f72038488140358cc2035a013c15b0c36370464c807f1a66009c68380930086017401a86c705220de41134093804e) (ReplayFast.packedGroup 6 0x32434e803a80431f0c3d88003014e02dc0c4818b0096304c0958b6506e6130c0494001800a001c01e87b10026000c05b802100960004747817880431f0c05380ab0041001601e87c3014e02ac0028021805e04a2002c0a7016e06240c580250002074c6094001807a029c00180530f86024c01e80070f861ec43de80530026067405380b700020a4c013802f076e058c0568091218e00140104001812e06fcac48001077e1684048805f21ed009e01e87c3014e00bc01e82930e02001c02980a7015616e405685fd018e094c04a40258312001c006803d0f62014c009800306e600940c88982804b1f0c05380b7182600945b483dd020a024c1468bd0800f00f43e187b10f7a014c0098003014e02ac05b81b7004e06246098007004a04041b9829f012626c4261959d17d1001e01e87c300a606dc05b80ab004e062460987b10026000c053800702021834020400780061ec40558027009605543e181b7016e0624609855d0dda029c305857f11ae22f4003808501e6040a025c0430b4246240d790808087463c0d79082808315743768373053e01042bf88d7117a001c2618170800f021c02781b10b42001a020c15502e1003601e87c30f621ef437680530026067405380ab016e01040db8027031203d46098bff053e1574012860b0086235c05f857f001a2f9a021c8bd118a010c58580fb0116040a021c19f034e2f6405c84c909d1009e01381288083014c001819d014e02ac05b804119fa340401280f322090106053801300a600f4020804b033a02dc021404b8f7a000c0ce80a7016e05540d780cf010e02441df81be8087062c0c88983049a335c66a8b9f0aba182c25a4041833a013201ec0530006029c06b4039835e01ba009c053002500560ba818d032e057405580b700ed004e00180a701560054038803925a202a46c889cb296e012433e8411033600f406b87bd0f62004c14680ad06de431c0218079008201848044043816e04b201ec0a70152000c05b80830076004c096403ba0fe41ec065907c8073000c05380d7006f1f0c00bc0a7005d005600180a7002a05140a1823f00fe110a00ac0a7015a023401b40138f621ef4097809f050e0452002c0412335000e036805d014e02ac05b8003001205740398129000a004c00b80150f6200c60008473214d005e5608692802b000c0ba818d032e057403680ab016e13ac2ff8017002a15c4ae487490f95005e001817500da065c0c684eb0bfe02dc05580a7000a004c039800908d219ec2b8801d01461a4a009c175031a065c33e846908ca19ec2758038800b000c0ba818d032e057403680a7015602dc002841103f2005c00984eb00ed005e0ba818d032e029c05b92a50d5e13ac2ff92fb0d0602f438240058006065c05380ab016e0014018965e800b000c0cb80ab0062000c0c6815d014e02ac05b846923f611943e584eb0b8e26849b680170761000e055803b00060644002803193aa1b9a002c0b70156029c036803b007a000c0c8800500620174a5f819d23f60d040fd80a300b60a8402f403d83220194a5f80550b26202423495970cf600f4a6284fc807b01ac9eb81ab076a5ad40d38178800700ec0c88005014e02dc0014005814e02dc3e180752549000e001804b032210440fc94bf01620012001d59708ca06d40dd8002806300c401dc0a7016e023c0c281bd0372477402884692b2e00ec052804301c61eb491980b305c6018c03d802106fe028201dc0b7014e023c02884690cf6597c0c281bd00ca01b402e80ab025202d43d6819901760074051803b23a202ba01dc05d014e02dc028965f23f602ac0368065037a11a433d80bb12d200740c284ef007605cc01e40bb80a206144ab857109f902d605b80a7011e014423486790cee06140dc805d0e7a44744ec912880a3014402a819a811f023c0558129014e017405b94bf016a1f0c3d680af0cfa069400292d1016102be00080af0b42022488840b5811e02ac094805d014e0202057d09d2142035484f408f814e00bc05380b702220594acb91fb297e15f4032806d033a066403d87a509fa5ab41a08021025a48dc057406d80da2bfc05581cb034a38946fa81af1cbd01f600481291c4a030c735406d839a0f0c1e481cb0156023c0d1807d00da0dba047c3c307920dc4036c7ad1d0d017605580b7026500fe02e806d216e417485890c721721d042bd803e80db04b4065905880bb04b482d4053801205ba01ec0530079016e062805b232203048c9405b81da03848cb405380a636940d681b301c242aa029c03d018a36940d78faf01aa3eaa002c0ab000900f6029805d21120384845403b80a213bc23486f90cf600e2002c0b701b600ec03694bf000a023c21d87b923f601ac05a4019815a110a002c005016e036cb9c803b00da00f49b2805a800b02dc03280db007601b401e9365039206f4002819b0cfa0064234867b25f613f40cc812080db52fc0a485fb07e601b202dc05b047a5bb4029408f87260d0203bc5ff240202ec3e5405d80a601740609086807702ac06e808f01a21ee406e808f01a201dc06d9365016e52fc4ea81a508ca565c00287c7007605ec0a4834100be055a06ec0db016e01ac4ea8464811f01dc06d80b713aa0f1203bc0db016e0144a6e84690cf64bec03280ab00ee13f40c881a480ef072c0d2403d81b6))) (q (ReplayFast.packedGroup 5 0x29c0559277002211dc33b846900021f2400a4005a4ee004400d81cf039207340858c830051000e00480ab0252029c00087c70101000605380ab016e000c00080050012001c00680150016133400b812302c6003c0098d9125a20124034812c802702dc053800d000a00240038003002e048c0b18012802f02ac053800d016e054cb9c927719061a4a00ace731cca033407e8e6b02a6353a005c007000200140cb806b014e02ac05b81db002a002c0338013800e000c053810d0072003a006c00d000200140ae81c9000e002400180a7015602dc00584ed034e0fcc02b802302450036002815d000e000c05380ab016e026402b8058801700140cb800100d6076c003817502ba02ac05b800c800f1ec400380ab014e0014b72800902ba000c005812701520b8c6c8400b800a02ac05387b12dca0024094815d0061001e05580a700020014b7287b102ea065c004806b00061b5c09f8045000e48d439e84cd0a16004c0ed816903960f0c0e483bb00fa48540058e7b020d004e000806b0006029c00280450dae001c39e84cd0a1648d4055800902ea02dc2fc92fb0ae2026c00e94b70d25001e053813f0e020362002c0070f86005c05380030156001cb7287c3000a024c00380010006029c055807125a2364405494b70cfa104414687010dfa07040b38502800b02ac05380072dca1ec400180190252004c002809d0055004e00180070026029c00c80a90f6202dc01080230526095c05581292dca1ef400f803f035e022484385a1211d007e00180070026029c00c80a900021f0c38080d9003e0a340db82df05d5008e37a93a08043001c00980a7003202a414682930f7a088463d96b527760b9a00cc037000d004e00380a701565b9400187c30125001e0538003000e036c01180d2800f000c05380ab02a6035a000c003014e02ac0008019000e00840c6801302a6008e0a781b102b23ef2010c001014e02acab581750032001c05380ab0002365c05b80210396064400d402186e603e46778187182d006605397390001004e05380ab00024a7ca0280b7030a063464181c50031001e0558007014e5b9400040078002000c05380ab016e001c0698197031a05d4712801a801b026c0a695c901d5001e00080ab02a5000605380530026000c00081d0800b42b485580cb2151000601e87c30f621ef402980130006029c05580b7001a001c00280010042024c042802506e600d4013817919064eb4023958905261bf401181cd02960c4cb5a802d0e5603dc04a91b7205a0af48bc402787b6010c01381af2109009e8b18c3506a233a2012c0a700061f0c0558093016e00cc14684c3025e) (q (ReplayFast.packedGroup 2 0x2dc0029129226203bc060910f09463f22002c00300021f1c3e480a7225244c406a911c8007029c00087c900065ce405b80ab02a649dc00884770cee11a4006801d031a065c0ba800500ce001c0ed84ed12ae320c00481290f821b9c3e3800a801b428484d80fd1f4d002e0c48c1308ea44fa003c0b70006) (ReplayFast.packedGroup 0 0x300021f1c3e480a70156)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41362 : (runProg 6 (evenMask 217) (s41362,get4 s41362 0) p41362).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 39] [12] 0 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 39] [12] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 51] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h39 h56 h62 h64 h76 h80 h87 h88 h103 h108 h120 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s41362 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3314 u120 120) u126 126),(R Z6862 u64 64),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4262,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1565 29),Z5261,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2329,(R Z6186 u88 88),Z2329,Z2329⟩⟩,⟨⟨(R u65 Z130 65),Z3551,Z7248,(R u65 Z130 65)⟩,⟨Z1010,Z4494,Z1010,Z1010⟩,⟨Z1818,Z5458,Z1818,Z1818⟩,⟨(R u113 Z2511 113),(R (R Z6341 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u39 Z315 39),Z3765,(R (R (R Z7443 u16 16) u64 64) u80 80),(R u39 Z315 39)⟩,⟨Z1254,Z4761,Z1254,Z1254⟩,⟨Z1970,Z5732,Z1970,Z1970⟩,⟨(R u124 Z2669 124),Z6502,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z512,Z4012,(R Z7662 u88 88),Z512⟩,⟨Z1418,(R (R Z5084 u56 56) u120 120),Z1418,Z1418⟩,⟨(R Z2159 u44 44),Z6032,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3021 u60 60),Z6680,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3352,Z6951,(R u65 Z27 65)⟩,⟨Z923,(R (R Z4298 u56 56) u120 120),Z923,Z923⟩,⟨(R Z1628 u64 64),Z5318,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u109 Z2364 109),Z6228,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨(R Z188 u76 76),Z3617,(R (R Z7301 u16 16) u80 80),(R Z188 u76 76)⟩,⟨(R Z1041 u88 88),Z4563,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1847,Z5587,Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z6382,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z360,Z3818,(R (R Z7463 u16 16) u80 80),Z360⟩,⟨Z1328,Z4800,Z1328,Z1328⟩,⟨(R u39 Z1995 39),(R (R Z5798 u56 56) u120 120),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨Z2770,Z6546,Z2770,Z2770⟩⟩,⟨⟨(R Z559 u76 76),Z4124,(R Z7732 u64 64),(R Z559 u76 76)⟩,⟨(R u124 Z1457 124),Z5132,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨Z3051,Z6755,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3434,(R (R Z7073 u16 16) u80 80),(R u1 Z44 1)⟩,⟨Z960,(R (R Z4353 u56 56) u120 120),Z960,Z960⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5358,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2420 109),Z6272,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z261,Z3672,(R (R Z7400 u16 16) u80 80),Z261⟩,⟨Z1116,(R (R Z4608 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1863,Z5619,Z1863,Z1863⟩,⟨Z2575,Z6426,Z2575,Z2575⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3861,(R (R (R Z7488 u16 16) u64 64) u80 80),(R (R Z403 u80 80) u88 88)⟩,⟨Z1357,Z4840,Z1357,Z1357⟩,⟨Z2043,Z5942,Z2043,Z2043⟩,⟨(R u49 Z2895 49),Z6582,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4171,Z7782,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1490 93),Z5172,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u108 Z2269 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R (R Z6788 u16 16) u80 80),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3491,(R (R Z7188 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z994,Z4451,Z994,Z994⟩,⟨Z1756,(R (R Z5399 u56 56) u120 120),Z1756,Z1756⟩,⟨(R u108 Z2478 108),(R (R Z6308 u16 16) u80 80),(R u108 Z2478 108),(R u108 Z2478 108)⟩⟩,⟨⟨Z287,Z3719,(R (R (R Z7422 u16 16) u64 64) u80 80),Z287⟩,⟨(R u87 Z1190 87),(R (R Z4693 u56 56) u120 120),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1943,(R (R Z5668 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R Z6460 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u12 Z475 12),Z3954,(R (R Z7577 u64 64) u88 88),(R u12 Z475 12)⟩,⟨Z1394,(R (R Z4900 u56 56) u120 120),Z1394,Z1394⟩,⟨(R u45 Z2096 45),Z5990,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u124 Z2975 124),Z6618,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z719 u80 80),Z4219,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1506 29),Z5217,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6148,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3228,Z6830,Z3228,Z3228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3320,Z6909,(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4270,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 (R u87 Z1581 87) 93),Z5271,(R u93 (R u87 Z1581 87) 93),(R u93 (R u87 Z1581 87) 93)⟩,⟨(R u45 Z2333 45),Z6196,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u12 Z158 12),Z3566,Z7259,(R u12 Z158 12)⟩,⟨Z1023,Z4510,Z1023,Z1023⟩,⟨Z1824,Z5464,Z1824,Z1824⟩,⟨(R u113 Z2515 113),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3774,(R (R Z7448 u16 16) u80 80),(R u87 Z329 87)⟩,⟨(R u93 Z1281 93),Z4771,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1974,(R (R Z5743 u56 56) u120 120),Z1974,Z1974⟩,⟨(R u49 Z2682 49),Z6516,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u12 Z519 12),Z4026,Z7688,(R u12 Z519 12)⟩,⟨(R u12 Z1425 12),Z5092,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u108 Z2173 108),Z6040,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u124 Z3026 124),Z6694,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3363,Z6984,(R u65 Z31 65)⟩,⟨Z927,Z4322,Z927,Z927⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5323 u56 56) u120 120),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6238,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩⟩,⟨⟨(R Z192 u76 76),Z3632,Z7343,(R Z192 u76 76)⟩,⟨(R u93 Z1077 93),(R (R Z4576 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R (R Z5594 u56 56) u120 120),Z1851,Z1851⟩,⟨(R u49 Z2532 49),Z6394,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z369,Z3842,(R (R (R Z7467 u16 16) u64 64) u80 80),Z369⟩,⟨Z1337,Z4804,Z1337,Z1337⟩,⟨(R u39 Z2000 39),(R (R Z5839 u56 56) u120 120),(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R Z2783 u120 120),Z6554,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z563 u76 76),Z4132,(R Z7740 u64 64),(R Z563 u76 76)⟩,⟨(R u29 Z1471 29),Z5139,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2214 u44 44),Z6082,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u124 Z3082 124),Z6769,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3454,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R u87 Z969 87),Z4366,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1712,Z5368,Z1712,Z1712⟩,⟨(R (R Z2456 u44 44) u64 64),Z6284,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩⟩,⟨⟨Z267,Z3680,(R (R Z7405 u16 16) u80 80),Z267⟩,⟨Z1131,Z4651,Z1131,Z1131⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5638,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3874,(R Z7500 u64 64),(R u65 Z434 65)⟩,⟨Z1368,Z4849,Z1368,Z1368⟩,⟨Z2069,Z5958,Z2069,Z2069⟩,⟨(R u113 Z2927 113),Z6590,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4175 u56 56) u120 120),Z7809,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z5182,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6120,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨(R u124 (R u108 Z3098 108) 124),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3498,(R (R Z7192 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z998,(R (R Z4455 u56 56) u120 120),Z998,Z998⟩,⟨Z1762,Z5432,Z1762,Z1762⟩,⟨(R u49 Z2495 49),(R (R Z6313 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z291,Z3735,(R (R (R Z7426 u16 16) u80 80) u88 88),Z291⟩,⟨(R (R u87 Z1196 87) u88 88),Z4706,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z1949,Z5687,Z1949,Z1949⟩,⟨(R u113 Z2617 113),(R Z6472 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z492,Z3986,Z7607,Z492⟩,⟨Z1402,Z5064,Z1402,Z1402⟩,⟨(R u109 Z2116 109),Z5998,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2988 124),(R Z6625 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z724,Z4231,Z724,Z724⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5238,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2316 109),Z6158,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6839,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3327,(R (R Z6936 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z894,Z4280,Z894,Z894⟩,⟨(R u93 Z1591 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6204,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩⟩,⟨⟨Z164,Z3578,(R Z7271 u64 64),Z164⟩,⟨Z1030,Z4527,Z1030,Z1030⟩,⟨Z1831,Z5474,Z1831,Z1831⟩,⟨(R u113 Z2519 113),(R Z6356 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3797,(R (R Z7453 u16 16) u80 80),(R u87 Z340 87)⟩,⟨(R u93 Z1293 93),Z4777,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z1982 39),(R (R Z5757 u56 56) u120 120),(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2731,Z6524,Z2731,Z2731⟩⟩,⟨⟨Z531,Z4032,Z7697,Z531⟩,⟨Z1441,Z5101,Z1441,Z1441⟩,⟨(R u108 Z2178 108),Z6052,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u124 Z3031 124),(R Z6708 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,Z7010,(R u1 Z36 1)⟩,⟨Z932,Z4333,Z932,Z932⟩,⟨(R (R Z1656 u80 80) u88 88),Z5342,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u45 Z2394 45),(R Z6248 u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z218,Z3641,Z7354,Z218⟩,⟨Z1096,Z4598,Z1096,Z1096⟩,⟨(R u108 Z1855 108),Z5602,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2552 113),Z6408,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3849,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z377 u16 16)⟩,⟨Z1345,Z4827,Z1345,Z1345⟩,⟨Z2030,(R (R Z5853 u56 56) u120 120),Z2030,Z2030⟩,⟨Z2787,Z6562,Z2787,Z2787⟩⟩,⟨⟨(R u12 Z573 12),Z4148,Z7746,(R u12 Z573 12)⟩,⟨(R u29 Z1477 29),(R (R Z5144 u56 56) u120 120),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u108 Z2220 108),Z6090,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u124 (R u108 Z3086 108) 124),(R (R Z6779 u16 16) u80 80),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3460,(R Z7151 u64 64),(R u65 Z68 65)⟩,⟨(R u87 Z980 87),Z4427,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1733,Z5376,Z1733,Z1733⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z6294 u16 16) u80 80),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z276,Z3707,(R (R (R Z7411 u16 16) u80 80) u88 88),Z276⟩,⟨(R Z1142 u88 88),(R (R Z4660 u56 56) u120 120),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z5649 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2589 49),Z6442,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3878,Z7516,(R u65 Z447 65)⟩,⟨Z1380,Z4859,Z1380,Z1380⟩,⟨(R Z2078 u103 103),(R (R Z5972 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u113 Z2939 113),(R Z6600 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z671,Z4192,Z671,Z671⟩,⟨(R u93 Z1498 93),Z5199,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6128,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3505,(R (R Z7197 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z1002,Z4472,Z1002,Z1002⟩,⟨(R u39 Z1782 39),Z5437,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2500 49),(R (R Z6320 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z295,Z3756,(R (R (R Z7432 u16 16) u80 80) u88 88),Z295⟩,⟨(R u87 Z1200 87),(R (R Z4720 u56 56) u120 120),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1961,Z5697,Z1961,Z1961⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6480 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z504,Z3992,(R Z7637 u88 88),Z504⟩,⟨Z1409,Z5072,Z1409,Z1409⟩,⟨Z2133,Z6010,Z2133,Z2133⟩,⟨Z3011,Z6658,Z3011,Z3011⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4237 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1531 93),Z5248,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2320 109),Z6172,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,(R Z6847 u64 64),Z3259,Z3259⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R (R Z6941 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z908,Z4292,Z908,Z908⟩,⟨(R u93 Z1595 93),Z5302,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u109 Z2357 109),Z6218,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z179,Z3613,(R (R Z7296 u16 16) u80 80),Z179⟩,⟨(R Z1037 u88 88),(R (R Z4539 u56 56) u120 120),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1842 u44 44),(R (R Z5495 u56 56) u120 120),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u49 Z2524 49),Z6366,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z354,Z3811,(R (R Z7458 u16 16) u80 80),Z354⟩,⟨Z1321,Z4789,Z1321,Z1321⟩,⟨(R u39 Z1989 39),(R (R Z5779 u56 56) u120 120),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u62 Z2751 62),Z6534,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z555,(R (R Z4036 u56 56) u120 120),Z7707,Z555⟩,⟨(R u124 Z1448 124),Z5121,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2203,Z6060,Z2203,Z2203⟩,⟨(R u124 Z3035 124),(R (R Z6733 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3395,(R (R Z7068 u16 16) u80 80),(R u1 Z40 1)⟩,⟨Z944,Z4346,Z944,Z944⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5348 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2398 45),Z6258,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z247,Z3652,Z7375,Z247⟩,⟨Z1107,Z4604,Z1107,Z1107⟩,⟨(R u108 Z1859 108),Z5608,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2556 113),Z6416,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z386,Z3854,(R (R Z7484 u16 16) u80 80),Z386⟩,⟨Z1353,(R (R Z4834 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u39 Z2035 39),Z5890,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u87 Z2828 87),Z6570,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4156,Z7770,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u93 Z1486 93),Z5151,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u108 Z2225 108),(R Z6100 u64 64),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u124 (R u108 Z3090 108) 124),(R (R Z6783 u16 16) u80 80),(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩⟩,⟨⟨⟨Z88,Z3465,Z7178,Z88⟩,⟨Z990,Z4445,Z990,Z990⟩,⟨Z1749,Z5383,Z1749,Z1749⟩,⟨Z2469,(R (R (R Z6301 u16 16) u80 80) u88 88),Z2469,Z2469⟩⟩,⟨⟨Z283,Z3713,(R (R Z7415 u16 16) u80 80),Z283⟩,⟨Z1146,(R (R Z4679 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1934,Z5657,Z1934,Z1934⟩,⟨(R u113 Z2603 113),(R Z6452 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z465,Z3882,(R Z7556 u64 64),Z465⟩,⟨Z1385,(R (R Z4885 u56 56) u120 120),Z1385,Z1385⟩,⟨(R Z2082 u120 120),(R Z5982 u88 88),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 Z2953 62),Z6610,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z714,Z4208,Z714,Z714⟩,⟨(R u29 Z1502 29),Z5211,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2298 45),Z6136,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R Z6820 u88 88),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3531,Z7224,(R u65 Z126 65)⟩,⟨Z1006,Z4488,Z1006,Z1006⟩,⟨(R Z1813 u103 103),Z5448,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2507 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z299,Z3761,(R (R Z7436 u16 16) u80 80),Z299⟩,⟨Z1218,Z4755,Z1218,Z1218⟩,⟨Z1965,(R (R Z5713 u56 56) u120 120),Z1965,Z1965⟩,⟨(R (R Z2654 u56 56) u60 60),Z6496,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨(R Z508 u76 76),Z4003,(R (R Z7651 u64 64) u88 88),(R Z508 u76 76)⟩,⟨Z1413,Z5078,Z1413,Z1413⟩,⟨Z2146,Z6020,Z2146,Z2146⟩,⟨Z3017,Z6668,Z3017,Z3017⟩⟩,⟨⟨(R Z773 u80 80),Z4250,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1553,Z5253,Z1553,Z1553⟩,⟨(R u109 Z2324 109),Z6178,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3296 124),Z6854,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3317,(R Z6873 u64 64),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4264,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1566 29),Z5262,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u45 Z2330 45),(R Z6188 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z139,Z3555,Z7255,Z139⟩,⟨Z1017,Z4496,Z1017,Z1017⟩,⟨Z1819,Z5459,Z1819,Z1819⟩,⟨(R u113 Z2512 113),(R (R Z6342 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u39 Z318 39),Z3767,(R (R Z7444 u16 16) u80 80),(R u39 Z318 39)⟩,⟨(R u29 Z1255 29),(R (R Z4764 u56 56) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1971,(R (R Z5734 u56 56) u120 120),Z1971,Z1971⟩,⟨(R u124 Z2674 124),Z6504,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u12 Z513 12),Z4016,(R Z7663 u88 88),(R u12 Z513 12)⟩,⟨(R u12 Z1419 12),Z5089,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u108 Z2164 108),Z6034,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3022 u60 60),(R Z6688 u64 64),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3353,Z6963,(R u65 Z28 65)⟩,⟨Z924,(R (R Z4300 u56 56) u120 120),Z924,Z924⟩,⟨(R (R Z1629 u16 16) u64 64),Z5320,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R Z2381 u126 126),(R Z6232 u64 64),(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨(R Z189 u76 76),Z3618,(R (R Z7302 u16 16) u80 80),(R Z189 u76 76)⟩,⟨Z1042,Z4567,Z1042,Z1042⟩,⟨Z1848,Z5589,Z1848,Z1848⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z363,Z3821,(R (R Z7464 u16 16) u80 80),Z363⟩,⟨Z1330,Z4801,Z1330,Z1330⟩,⟨(R u39 Z1996 39),(R (R Z5803 u56 56) u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2779,Z6548,Z2779,Z2779⟩⟩,⟨⟨(R Z560 u76 76),Z4126,Z7733,(R Z560 u76 76)⟩,⟨(R Z1460 u76 76),Z5133,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2210 u44 44),Z6070,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z3079 124),Z6756,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3437,(R (R Z7074 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R Z962 u23 23),(R (R Z4354 u56 56) u120 120),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5359 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2421 109),Z6276,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z262,Z3674,(R (R Z7401 u16 16) u80 80),Z262⟩,⟨Z1119,Z4618,Z1119,Z1119⟩,⟨(R u108 Z1864 108),(R (R Z5621 u56 56) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u49 Z2576 49),Z6428,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3866,(R Z7489 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1358,Z4842,Z1358,Z1358⟩,⟨Z2045,Z5946,Z2045,Z2045⟩,⟨(R u49 Z2902 49),Z6584,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4172,(R Z7786 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1491 93),(R (R Z5174 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u108 Z2270 108),(R (R Z6112 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u124 (R u108 Z3095 108) 124),(R (R Z6789 u16 16) u80 80),(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3493,(R (R Z7189 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z995,Z4452,Z995,Z995⟩,⟨Z1759,(R (R Z5404 u56 56) u120 120),Z1759,Z1759⟩,⟨(R Z2485 u80 80),(R (R Z6309 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z288,Z3721,(R (R (R Z7423 u16 16) u80 80) u88 88),Z288⟩,⟨(R u87 Z1192 87),(R (R Z4694 u56 56) u120 120),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1945,Z5671,Z1945,Z1945⟩,⟨(R u113 Z2614 113),(R Z6462 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z476,Z3978,Z7578,Z476⟩,⟨Z1395,Z5060,Z1395,Z1395⟩,⟨Z2107,Z5992,Z2107,Z2107⟩,⟨(R u124 Z2976 124),Z6620,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z720 u80 80),Z4226,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5218 u56 56) u120 120),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2313 109),Z6152,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3229,Z6831,Z3229,Z3229⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3321,(R (R Z6932 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4274,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1582 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2334 45),Z6198,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u12 Z159 12),Z3569,Z7266,(R u12 Z159 12)⟩,⟨Z1024,Z4515,Z1024,Z1024⟩,⟨Z1825,Z5467,Z1825,Z1825⟩,⟨(R u113 Z2516 113),Z6350,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z331,Z3793,(R (R Z7449 u16 16) u80 80),Z331⟩,⟨(R u93 Z1286 93),Z4773,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1975,Z5746,Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z6518,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u12 Z522 12),Z4027,Z7689,(R u12 Z522 12)⟩,⟨(R u12 Z1427 12),Z5093,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u108 Z2175 108),(R (R Z6042 u16 16) u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u124 Z3028 124),Z6696,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,Z6987,(R u65 Z32 65)⟩,⟨Z929,Z4325,Z929,Z929⟩,⟨(R (R Z1653 u80 80) u88 88),Z5326,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u45 Z2385 45),Z6242,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨(R Z193 u76 76),Z3633,Z7344,(R Z193 u76 76)⟩,⟨(R u93 (R u87 Z1082 87) 93),Z4587,(R u93 (R u87 Z1082 87) 93),(R u93 (R u87 Z1082 87) 93)⟩,⟨(R u108 Z1852 108),Z5597,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2549 113),(R Z6402 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z372,Z3843,(R (R Z7474 u16 16) u80 80),Z372⟩,⟨Z1341,(R (R Z4809 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u39 Z2001 39),Z5842,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R (R Z2784 u120 120) u126 126),Z6556,(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨Z564,Z4138,Z7742,Z564⟩,⟨(R u29 Z1473 29),Z5141,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u108 Z2217 108),Z6084,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u124 Z3083 124),Z6770,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3455,(R Z7107 u88 88),(R u65 Z65 65)⟩,⟨Z970,Z4422,Z970,Z970⟩,⟨Z1723,(R (R Z5369 u56 56) u120 120),Z1723,Z1723⟩,⟨(R (R Z2457 u16 16) u44 44),Z6288,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩⟩,⟨⟨Z268,Z3682,(R (R Z7406 u16 16) u80 80),Z268⟩,⟨Z1138,Z4654,Z1138,Z1138⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5639 u56 56) u120 120),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u49 Z2586 49),Z6436,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R Z7501 u88 88),(R u65 Z440 65)⟩,⟨Z1369,Z4850,Z1369,Z1369⟩,⟨Z2071,Z5960,Z2071,Z2071⟩,⟨(R u113 Z2928 113),Z6592,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4176 u56 56) u120 120),(R Z7811 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5183 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z6122 u88 88),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨(R u124 Z3100 124),(R Z6794 u88 88),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,(R (R Z7193 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z999,(R (R Z4456 u56 56) u120 120),Z999,Z999⟩,⟨Z1763,Z5433,Z1763,Z1763⟩,⟨(R u49 Z2496 49),(R (R Z6314 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z292,Z3737,(R (R (R Z7428 u16 16) u80 80) u88 88),Z292⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z4717 u56 56) u120 120),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z1951,(R (R Z5689 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2626,(R Z6474 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z495,Z3988,(R Z7622 u64 64),Z495⟩,⟨Z1406,Z5066,Z1406,Z1406⟩,⟨(R u109 Z2121 109),Z6000,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2992,(R Z6628 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z741,Z4232,Z741,Z741⟩,⟨(R u93 Z1527 93),Z5240,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2317 109),Z6162,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3242,Z6840,Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3328,(R (R Z6937 u16 16) u80 80),(R u65 Z20 65)⟩,⟨Z905,Z4286,Z905,Z905⟩,⟨(R u93 Z1592 93),(R (R Z5294 u56 56) u120 120),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2338 45),Z6210,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z173,Z3589,Z7290,Z173⟩,⟨Z1031,Z4534,Z1031,Z1031⟩,⟨Z1834,Z5475,Z1834,Z1834⟩,⟨(R u113 Z2521 113),Z6358,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z343 87),Z3799,(R (R Z7455 u16 16) u80 80),(R u87 Z343 87)⟩,⟨(R u93 Z1299 93),(R (R Z4780 u56 56) u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z1983 39),(R (R Z5770 u56 56) u120 120),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2734,Z6528,Z2734,Z2734⟩⟩,⟨⟨Z550,(R (R Z4033 u56 56) u120 120),Z7699,Z550⟩,⟨(R u124 Z1443 124),Z5116,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2182,(R Z6054 u88 88),Z2182,Z2182⟩,⟨(R u124 Z3032 124),(R (R Z6716 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3385,Z7011,(R u1 Z37 1)⟩,⟨Z933,Z4334,Z933,Z933⟩,⟨(R (R Z1657 u80 80) u88 88),Z5343,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u45 Z2395 45),Z6252,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3642,Z7356,(R u65 Z221 65)⟩,⟨Z1099,Z4599,Z1099,Z1099⟩,⟨Z1856,Z5603,Z1856,Z1856⟩,⟨(R u113 Z2553 113),Z6410,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3850,(R (R Z7480 u16 16) u80 80),(R Z379 u16 16)⟩,⟨Z1347,Z4828,Z1347,Z1347⟩,⟨(R u39 Z2031 39),(R (R Z5859 u56 56) u120 120),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u39 Z2801 39),Z6564,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u12 Z579 12),Z4151,(R Z7747 u64 64),(R u12 Z579 12)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5147,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u108 Z2222 108),Z6092,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u124 Z3087 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3462,(R (R Z7173 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u87 Z981 87),Z4430,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1735,Z5377,Z1735,Z1735⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z6296 u16 16) u80 80),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z277,Z3708,(R (R Z7412 u16 16) u80 80),Z277⟩,⟨(R Z1143 u88 88),Z4670,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1920 u103 103),Z5653,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2590 49),Z6444,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z455,Z3879,Z7517,Z455⟩,⟨Z1381,Z4861,Z1381,Z1381⟩,⟨(R (R Z2079 u103 103) u120 120),Z5974,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z2942,Z6605,Z2942,Z2942⟩⟩,⟨⟨(R Z694 u16 16),Z4203,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1499 93),(R (R Z5204 u56 56) u120 120),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6130,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨(R u62 Z3175 62),(R Z6806 u88 88),(R u62 Z3175 62),(R u62 Z3175 62)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3506,(R (R Z7199 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z1003,Z4479,Z1003,Z1003⟩,⟨(R u39 Z1783 39),(R (R Z5439 u56 56) u120 120),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2502 49),(R (R Z6326 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z296,Z3758,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z296⟩,⟨Z1212,Z4751,Z1212,Z1212⟩,⟨Z1962,(R (R Z5698 u56 56) u120 120),Z1962,Z1962⟩,⟨(R Z2651 u56 56),(R Z6484 u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z505,Z3998,(R Z7638 u88 88),Z505⟩,⟨Z1410,Z5073,Z1410,Z1410⟩,⟨Z2136,Z6012,Z2136,Z2136⟩,⟨Z3012,Z6660,Z3012,Z3012⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4238 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1532 93),Z5249,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2321 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,Z6848,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z6944 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z920,Z4294,Z920,Z920⟩,⟨Z1606,(R (R Z5303 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u109 Z2359 109),Z6220,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z180,Z3614,(R (R Z7297 u16 16) u80 80),Z180⟩,⟨(R Z1038 u88 88),(R (R Z4540 u56 56) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R Z1844 u44 44),Z5498,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u49 Z2525 49),Z6368,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z356,Z3813,(R (R Z7459 u16 16) u80 80),Z356⟩,⟨Z1322,Z4790,Z1322,Z1322⟩,⟨(R u39 Z1990 39),(R (R Z5785 u56 56) u120 120),(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u62 Z2752 62),Z6536,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z556,Z4046,Z7709,Z556⟩,⟨Z1450,(R (R Z5123 u56 56) u120 120),Z1450,Z1450⟩,⟨Z2204,Z6062,Z2204,Z2204⟩,⟨Z3038,(R Z6747 u64 64),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3397,(R (R (R Z7070 u16 16) u80 80) u88 88),(R u1 Z41 1)⟩,⟨(R Z957 u23 23),Z4350,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5352,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2409 109),Z6260,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z251,Z3654,(R Z7376 u64 64),Z251⟩,⟨Z1108,(R (R Z4605 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1860,Z5610,Z1860,Z1860⟩,⟨(R u113 Z2557 113),Z6417,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z392,Z3855,(R (R (R Z7485 u16 16) u64 64) u80 80),Z392⟩,⟨Z1354,Z4837,Z1354,Z1354⟩,⟨(R u39 Z2037 39),(R (R Z5894 u16 16) u80 80),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u87 Z2831 87),Z6572,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4162,Z7771,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u93 Z1487 93),(R (R Z5153 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2231,Z6102,Z2231,Z2231⟩,⟨(R u124 Z3091 124),(R (R Z6784 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3467,Z7179,(R u1 Z89 1)⟩,⟨Z991,Z4447,Z991,Z991⟩,⟨Z1750,Z5384,Z1750,Z1750⟩,⟨(R u108 Z2472 108),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z284,Z3715,(R (R Z7417 u16 16) u80 80),Z284⟩,⟨(R Z1147 u88 88),(R (R Z4680 u56 56) u120 120),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,Z5658,Z1936,Z1936⟩,⟨(R u113 Z2604 113),(R Z6454 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u12 Z470 12),Z3883,(R Z7566 u64 64),(R u12 Z470 12)⟩,⟨Z1388,Z4888,Z1388,Z1388⟩,⟨Z2083,(R Z5984 u88 88),Z2083,Z2083⟩,⟨(R u62 Z2964 62),Z6612,(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z715,Z4211,Z715,Z715⟩,⟨(R u29 Z1503 29),Z5212,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2302 45),Z6138,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R Z6823 u88 88),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3545,Z7238,(R u65 Z127 65)⟩,⟨Z1007,Z4490,Z1007,Z1007⟩,⟨(R Z1814 u103 103),Z5449,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2508 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z300,Z3762,(R (R Z7438 u16 16) u80 80),Z300⟩,⟨(R (R Z1224 u23 23) u56 56),Z4756,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1966,Z5718,Z1966,Z1966⟩,⟨(R u124 Z2662 124),Z6498,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z509 u76 76),Z4007,(R Z7654 u88 88),(R Z509 u76 76)⟩,⟨Z1414,Z5079,Z1414,Z1414⟩,⟨Z2156,Z6024,Z2156,Z2156⟩,⟨Z3018,(R Z6672 u64 64),Z3018,Z3018⟩⟩,⟨⟨(R Z774 u80 80),Z4251,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1554 29),(R (R Z5254 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2325 109),Z6180,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3297 124),(R Z6855 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3318,(R (R Z6886 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4265,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1569 29),Z5263,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u45 Z2331 45),Z6192,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z141,Z3563,(R Z7256 u64 64),Z141⟩,⟨Z1018,(R (R Z4498 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1821,(R (R Z5460 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u113 Z2513 113),(R (R Z6344 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z321 u23 23),Z3771,(R (R Z7445 u16 16) u80 80),(R Z321 u23 23)⟩,⟨(R u29 Z1267 29),Z4767,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1972,Z5738,Z1972,Z1972⟩,⟨(R Z2677 u120 120),Z6510,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u12 Z517 12),Z4022,(R (R Z7666 u64 64) u88 88),(R u12 Z517 12)⟩,⟨(R u12 Z1421 12),Z5090,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u108 Z2165 108),Z6036,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3023 u60 60),Z6690,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3357,(R Z6971 u88 88),(R u65 Z29 65)⟩,⟨Z925,Z4310,Z925,Z925⟩,⟨(R (R Z1630 u16 16) u64 64),Z5321,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2382,(R (R Z6234 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z190,Z3619,(R (R Z7305 u16 16) u80 80),Z190⟩,⟨(R u93 (R u87 Z1070 87) 93),(R (R Z4573 u56 56) u120 120),(R u93 (R u87 Z1070 87) 93),(R u93 (R u87 Z1070 87) 93)⟩,⟨(R u108 Z1849 108),Z5592,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2530 49),Z6390,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z365,Z3823,(R (R Z7465 u16 16) u80 80),Z365⟩,⟨Z1335,Z4802,Z1335,Z1335⟩,⟨(R u39 Z1998 39),(R (R Z5807 u56 56) u120 120),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6550,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z561 u76 76),Z4128,Z7735,(R Z561 u76 76)⟩,⟨(R u29 Z1468 29),(R (R Z5134 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2211 u44 44),Z6078,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u124 Z3080 124),Z6758,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3451,(R (R Z7076 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u87 Z967 87),(R (R Z4355 u56 56) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5362,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2424 109),Z6278,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z263,Z3675,(R (R Z7402 u16 16) u80 80),Z263⟩,⟨Z1127,Z4619,Z1127,Z1127⟩,⟨Z1867,Z5632,Z1867,Z1867⟩,⟨(R u49 Z2577 49),Z6430,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3868,Z7490,(R (R Z405 u80 80) u88 88)⟩,⟨Z1359,(R (R Z4845 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2048,Z5954,Z2048,Z2048⟩,⟨(R u49 Z2907 49),Z6586,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4173 u56 56) u120 120),Z7803,(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1492 93),Z5178,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6114,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨(R u124 Z3096 124),(R (R Z6790 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3495,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u1 Z100 1)⟩,⟨Z996,(R (R Z4453 u56 56) u120 120),Z996,Z996⟩,⟨Z1760,(R (R Z5408 u56 56) u120 120),Z1760,Z1760⟩,⟨(R u49 Z2490 49),(R (R Z6310 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z289,Z3722,(R (R (R Z7424 u16 16) u80 80) u88 88),Z289⟩,⟨(R u87 Z1193 87),(R (R Z4695 u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1946,Z5674,Z1946,Z1946⟩,⟨(R u113 Z2615 113),(R Z6464 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z478,Z3979,Z7582,Z478⟩,⟨Z1396,Z5061,Z1396,Z1396⟩,⟨(R u109 Z2110 109),Z5994,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z2986 124),Z6622,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z721 u80 80),Z4227,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1508 29),Z5221,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2314 109),Z6154,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6833,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3325,(R (R (R Z6934 u16 16) u80 80) u88 88),(R u1 Z13 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4276,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1583 93),Z5278,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6200,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩⟩,⟨⟨Z160,Z3572,Z7269,Z160⟩,⟨Z1025,Z4516,Z1025,Z1025⟩,⟨Z1828,Z5468,Z1828,Z1828⟩,⟨(R u113 Z2517 113),Z6352,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3794,(R (R Z7451 u16 16) u80 80),(R u87 Z332 87)⟩,⟨(R u93 Z1287 93),Z4774,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1976,(R (R Z5749 u56 56) u120 120),Z1976,Z1976⟩,⟨(R u113 Z2708 113),Z6520,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z524,Z4028,Z7691,Z524⟩,⟨(R u12 Z1430 12),Z5096,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u108 Z2176 108),Z6046,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u124 Z3029 124),(R Z6700 u64 64),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,(R Z7000 u64 64),(R u65 Z34 65)⟩,⟨Z930,Z4330,Z930,Z930⟩,⟨(R Z1654 u88 88),Z5340,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u45 Z2386 45),Z6244,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3635,Z7345,(R u1 Z195 1)⟩,⟨(R u93 (R u87 Z1083 87) 93),Z4594,(R u93 (R u87 Z1083 87) 93),(R u93 (R u87 Z1083 87) 93)⟩,⟨(R u108 Z1853 108),Z5599,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u113 Z2550 113),(R Z6404 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3847,(R (R Z7475 u16 16) u80 80),(R Z374 u16 16)⟩,⟨Z1342,Z4812,Z1342,Z1342⟩,⟨(R u39 Z2002 39),(R (R Z5843 u56 56) u120 120),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R Z2785 u126 126),Z6558,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u12 Z567 12),Z4140,Z7743,(R u12 Z567 12)⟩,⟨(R u29 Z1474 29),Z5142,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u108 Z2218 108),Z6086,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z6771,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3456,(R (R Z7117 u64 64) u88 88),(R u65 Z66 65)⟩,⟨Z971,Z4424,Z971,Z971⟩,⟨Z1729,Z5373,Z1729,Z1729⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6292 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z270,Z3684,(R (R Z7409 u16 16) u80 80),Z270⟩,⟨Z1139,Z4656,Z1139,Z1139⟩,⟨(R u109 Z1905 109),Z5642,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2587 49),Z6438,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R Z7506 u88 88),(R u65 Z441 65)⟩,⟨Z1370,Z4852,Z1370,Z1370⟩,⟨Z2074,Z5968,Z2074,Z2074⟩,⟨(R u113 Z2933 113),Z6596,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4187,(R Z7817 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5189 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u108 Z2279 108),(R Z6124 u88 88),(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6795,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3501,(R (R Z7194 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1000,Z4470,Z1000,Z1000⟩,⟨Z1765,Z5434,Z1765,Z1765⟩,⟨(R u49 Z2497 49),(R (R Z6316 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z293,Z3738,(R (R (R Z7429 u16 16) u80 80) u88 88),Z293⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z4718 u56 56) u120 120),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z1954,Z5692,Z1954,Z1954⟩,⟨Z2628,(R Z6476 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z502,Z3990,(R Z7634 u88 88),Z502⟩,⟨Z1407,Z5067,Z1407,Z1407⟩,⟨(R u109 Z2122 109),Z6006,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2997 u126 126),Z6654,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z745 u16 16),Z4234,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1528 93),(R (R Z5243 u56 56) u120 120),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2318 109),Z6164,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3245,Z6842,Z3245,Z3245⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R (R Z6938 u16 16) u80 80),(R u65 Z21 65)⟩,⟨Z906,Z4288,Z906,Z906⟩,⟨(R u93 (R u87 Z1593 87) 93),Z5298,(R u93 (R u87 Z1593 87) 93),(R u93 (R u87 Z1593 87) 93)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z6212,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩⟩,⟨⟨Z174,Z3591,(R Z7292 u64 64),Z174⟩,⟨Z1035,Z4536,Z1035,Z1035⟩,⟨Z1837,(R (R Z5477 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2522,Z6360,Z2522,Z2522⟩⟩,⟨⟨(R Z348 u103 103),Z3800,(R (R Z7456 u16 16) u80 80),(R Z348 u103 103)⟩,⟨Z1304,Z4784,Z1304,Z1304⟩,⟨(R u39 Z1984 39),Z5774,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u62 Z2742 62),(R Z6530 u64 64),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨Z551,(R (R Z4034 u56 56) u120 120),(R Z7704 u64 64),Z551⟩,⟨Z1444,Z5117,Z1444,Z1444⟩,⟨Z2187,(R Z6056 u88 88),Z2187,Z2187⟩,⟨(R u124 Z3033 124),Z6718,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3393,Z7012,(R u1 Z38 1)⟩,⟨Z934,Z4336,Z934,Z934⟩,⟨(R (R Z1658 u80 80) u88 88),Z5345,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u45 (R u39 Z2396 39) 45),Z6254,(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3644,Z7371,(R u65 Z227 65)⟩,⟨Z1102,Z4602,Z1102,Z1102⟩,⟨Z1857,(R (R Z5604 u56 56) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2554 113),Z6412,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z380,Z3852,(R (R Z7481 u16 16) u80 80),Z380⟩,⟨Z1348,Z4829,Z1348,Z1348⟩,⟨(R u39 Z2032 39),(R (R Z5865 u56 56) u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u39 Z2804 39),(R Z6566 u64 64),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4152,(R Z7758 u64 64),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1484 93),Z5148,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u108 Z2223 108),Z6094,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u124 (R u108 Z3088 108) 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3463,Z7175,(R u65 Z70 65)⟩,⟨Z986,Z4434,Z986,Z986⟩,⟨Z1736,(R (R Z5378 u56 56) u120 120),Z1736,Z1736⟩,⟨(R u108 Z2466 108),(R (R Z6298 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z281,Z3710,(R (R Z7413 u16 16) u80 80),Z281⟩,⟨(R Z1144 u88 88),Z4676,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1924,Z5654,Z1924,Z1924⟩,⟨(R u49 Z2591 49),(R Z6448 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z459,Z3880,(R Z7521 u64 64),Z459⟩,⟨Z1383,(R (R Z4864 u56 56) u120 120),Z1383,Z1383⟩,⟨(R (R Z2080 u103 103) u120 120),Z5978,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z2946,Z6606,Z2946,Z2946⟩⟩,⟨⟨(R Z695 u16 16),Z4206,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1500,Z5207,Z1500,Z1500⟩,⟨(R u108 (R Z2290 u76 76) 108),Z6132,(R u108 (R Z2290 u76 76) 108),(R u108 (R Z2290 u76 76) 108)⟩,⟨(R u62 Z3176 62),(R Z6817 u64 64),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3512,(R (R Z7200 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z1004,Z4486,Z1004,Z1004⟩,⟨Z1789,Z5442,Z1789,Z1789⟩,⟨(R u49 Z2505 49),(R (R Z6328 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z297,Z3759,(R (R Z7434 u16 16) u80 80),Z297⟩,⟨Z1213,Z4752,Z1213,Z1213⟩,⟨Z1963,(R (R Z5704 u56 56) u120 120),Z1963,Z1963⟩,⟨(R Z2652 u60 60),(R Z6488 u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R Z506 u76 76),Z3999,(R Z7641 u88 88),(R Z506 u76 76)⟩,⟨Z1411,Z5075,Z1411,Z1411⟩,⟨Z2144,Z6014,Z2144,Z2144⟩,⟨Z3015,Z6662,Z3015,Z3015⟩⟩,⟨⟨(R Z771 u80 80),(R (R Z4239 u56 56) u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1534 93),Z5251,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2322 109),(R (R Z6174 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,Z6850,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R (R (R Z6945 u16 16) u64 64) u80 80),(R u65 Z25 65)⟩,⟨Z921,Z4296,Z921,Z921⟩,⟨Z1617,(R (R Z5309 u56 56) u120 120),Z1617,Z1617⟩,⟨(R u109 Z2360 109),Z6222,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z183,Z3615,(R (R Z7298 u16 16) u80 80),Z183⟩,⟨Z1039,Z4556,Z1039,Z1039⟩,⟨Z1845,(R (R Z5499 u56 56) u120 120),Z1845,Z1845⟩,⟨(R u49 Z2526 49),Z6378,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z357,Z3816,(R (R (R Z7460 u16 16) u64 64) u80 80),Z357⟩,⟨Z1323,(R (R Z4795 u56 56) u120 120),Z1323,Z1323⟩,⟨(R u39 Z1993 39),Z5796,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u62 Z2754 62),Z6538,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z557,Z4047,Z7710,Z557⟩,⟨(R u124 Z1452 124),Z5126,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2205,Z6064,Z2205,Z2205⟩,⟨Z3043,(R (R Z6749 u16 16) u80 80),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R (R Z7071 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R Z958 u23 23),Z4351,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5353,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2411 109),Z6262,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z255,Z3656,(R (R Z7398 u16 16) u80 80),Z255⟩,⟨Z1111,(R (R Z4606 u56 56) u120 120),Z1111,Z1111⟩,⟨(R u108 Z1861 108),Z5611,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2558 113),Z6418,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3856,(R (R Z7486 u16 16) u80 80),(R (R Z400 u80 80) u88 88)⟩,⟨Z1355,Z4838,Z1355,Z1355⟩,⟨(R u39 Z2039 39),Z5902,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6578,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4164,Z7774,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1488 93),Z5158,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2235,Z6106,Z2235,Z2235⟩,⟨(R u124 (R u108 Z3092 108) 124),(R (R Z6785 u16 16) u80 80),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3488,Z7180,(R u1 Z90 1)⟩,⟨Z992,Z4449,Z992,Z992⟩,⟨Z1751,Z5385,Z1751,Z1751⟩,⟨(R u108 Z2473 108),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨Z285,Z3716,(R (R Z7418 u16 16) u80 80),Z285⟩,⟨(R u87 Z1186 87),Z4690,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1937,(R (R Z5659 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u113 Z2605 113),(R Z6456 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u12 Z471 12),Z3885,(R Z7567 u88 88),(R u12 Z471 12)⟩,⟨Z1389,(R (R Z4890 u56 56) u120 120),Z1389,Z1389⟩,⟨(R u45 Z2084 45),Z5986,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u62 Z2965 62),Z6614,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z717,Z4215,Z717,Z717⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5213,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u45 Z2303 45),Z6140,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R Z6828 u64 64) u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3546,Z7239,(R u65 Z128 65)⟩,⟨Z1008,Z4491,Z1008,Z1008⟩,⟨Z1815,(R (R Z5450 u56 56) u120 120),Z1815,Z1815⟩,⟨(R u113 Z2509 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u39 Z304 39),Z3763,(R (R Z7439 u16 16) u80 80),(R u39 Z304 39)⟩,⟨(R (R Z1225 u23 23) u56 56),Z4757,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z1968,Z5719,Z1968,Z1968⟩,⟨(R u124 Z2663 124),Z6500,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z510,Z4008,(R (R Z7659 u64 64) u88 88),Z510⟩,⟨Z1415,Z5081,Z1415,Z1415⟩,⟨(R Z2157 u44 44),(R Z6028 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3019,Z6674,Z3019,Z3019⟩⟩,⟨⟨Z776,Z4254,Z776,Z776⟩,⟨(R u29 Z1556 29),Z5257,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2326 109),Z6182,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3300,Z6857,Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3319,(R (R Z6902 u16 16) u80 80),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4268,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5264 u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6194,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩⟩,⟨⟨(R u12 Z152 12),Z3564,Z7257,(R u12 Z152 12)⟩,⟨Z1019,(R (R Z4500 u56 56) u120 120),Z1019,Z1019⟩,⟨Z1822,Z5463,Z1822,Z1822⟩,⟨(R u113 Z2514 113),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z328,Z3773,(R (R Z7447 u16 16) u80 80),Z328⟩,⟨Z1278,Z4769,Z1278,Z1278⟩,⟨Z1973,(R (R Z5739 u56 56) u120 120),Z1973,Z1973⟩,⟨Z2681,Z6512,Z2681,Z2681⟩⟩,⟨⟨(R u12 Z518 12),Z4023,(R (R Z7677 u64 64) u88 88),(R u12 Z518 12)⟩,⟨Z1424,Z5091,Z1424,Z1424⟩,⟨(R u108 Z2166 108),Z6038,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3024 u60 60),Z6692,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,(R Z6974 u88 88),(R u65 Z30 65)⟩,⟨Z926,Z4318,Z926,Z926⟩,⟨(R (R Z1631 u16 16) u64 64),Z5322,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u45 Z2383 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R Z191 u76 76),Z3620,(R (R (R Z7306 u16 16) u64 64) u80 80),(R Z191 u76 76)⟩,⟨(R u93 Z1076 93),(R (R Z4575 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z5593,Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z6392,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z366,Z3830,(R (R Z7466 u16 16) u80 80),Z366⟩,⟨Z1336,Z4803,Z1336,Z1336⟩,⟨(R u39 Z1999 39),(R (R Z5813 u56 56) u120 120),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R (R Z2782 u120 120) u126 126),Z6552,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z562 u76 76),Z4130,Z7739,(R Z562 u76 76)⟩,⟨(R u29 Z1469 29),Z5137,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2212 u44 44),Z6080,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R Z6764 u16 16) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3452,(R (R Z7080 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u87 Z968 87),(R (R Z4356 u56 56) u120 120),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5364,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2435,Z6280,Z2435,Z2435⟩⟩,⟨⟨Z265,Z3679,(R (R Z7403 u16 16) u80 80),Z265⟩,⟨Z1128,Z4650,Z1128,Z1128⟩,⟨Z1871,(R (R Z5634 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2578 49),Z6432,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3873,Z7495,(R u1 Z408 1)⟩,⟨Z1360,Z4848,Z1360,Z1360⟩,⟨Z2067,Z5956,Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z6588,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z4174 u56 56) u120 120),(R Z7807 u64 64),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1493 93),(R (R Z5179 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u108 Z2273 108),Z6118,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u124 (R u108 Z3097 108) 124),(R (R Z6791 u16 16) u80 80),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3496,(R (R Z7191 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z997,(R (R Z4454 u56 56) u120 120),Z997,Z997⟩,⟨Z1761,(R (R Z5414 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u49 Z2493 49),(R (R Z6312 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z290,Z3733,(R (R (R Z7425 u16 16) u80 80) u88 88),Z290⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z4696 u56 56) u120 120),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z1948,(R (R Z5676 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u113 Z2616 113),(R Z6470 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z491,Z3983,(R Z7587 u64 64),Z491⟩,⟨Z1400,Z5062,Z1400,Z1400⟩,⟨(R u109 Z2115 109),Z5996,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2987 124),Z6624,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z722,Z4230,Z722,Z722⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5236,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2315 109),Z6156,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6838 u64 64),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3326,(R (R Z6935 u16 16) u80 80),(R u1 Z18 1)⟩,⟨Z883,Z4278,Z883,Z883⟩,⟨(R u93 (R u87 Z1590 87) 93),Z5279,(R u93 (R u87 Z1590 87) 93),(R u93 (R u87 Z1590 87) 93)⟩,⟨(R u45 Z2336 45),Z6202,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u12 Z161 12),Z3575,Z7270,(R u12 Z161 12)⟩,⟨Z1029,Z4526,Z1029,Z1029⟩,⟨Z1830,(R (R Z5469 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2518 113),(R Z6354 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3795,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u87 Z334 87)⟩,⟨(R u93 Z1292 93),Z4775,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u39 Z1978 39),Z5755,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u113 Z2719 113),Z6522,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z525,Z4031,Z7695,Z525⟩,⟨Z1440,(R (R Z5098 u56 56) u120 120),Z1440,Z1440⟩,⟨(R u108 Z2177 108),Z6050,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u124 Z3030 124),Z6704,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z7001,Z35⟩,⟨Z931,Z4332,Z931,Z931⟩,⟨(R Z1655 u80 80),Z5341,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z6246 u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3639,(R Z7352 u64 64),(R u1 Z201 1)⟩,⟨Z1095,Z4596,Z1095,Z1095⟩,⟨Z1854,Z5601,Z1854,Z1854⟩,⟨(R u113 Z2551 113),Z6406,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3848,(R (R Z7477 u16 16) u80 80),(R Z375 u16 16)⟩,⟨Z1344,Z4826,Z1344,Z1344⟩,⟨(R u39 Z2003 39),(R (R Z5849 u56 56) u120 120),(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R (R Z2786 u120 120) u126 126),Z6560,(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨(R u12 Z568 12),Z4144,Z7744,(R u12 Z568 12)⟩,⟨(R u29 Z1475 29),Z5143,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u108 Z2219 108),Z6088,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u124 Z3085 124),Z6773,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3458,(R Z7127 u64 64),(R u65 Z67 65)⟩,⟨(R u87 Z979 87),Z4426,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1730,Z5375,Z1730,Z1730⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6293 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z275,Z3706,(R (R (R Z7410 u16 16) u64 64) u80 80),Z275⟩,⟨Z1140,(R (R Z4659 u56 56) u120 120),Z1140,Z1140⟩,⟨(R u109 Z1906 109),(R (R Z5643 u56 56) u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2588 49),Z6440,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3877,(R (R Z7511 u64 64) u88 88),(R u65 Z446 65)⟩,⟨Z1376,(R (R Z4855 u56 56) u120 120),Z1376,Z1376⟩,⟨(R (R Z2077 u103 103) u120 120),(R (R Z5970 u16 16) u80 80),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R u113 Z2934 113),(R Z6598 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4190,(R Z7839 u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),Z5193,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6126,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6797,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3503,(R (R Z7196 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z1001,Z4471,Z1001,Z1001⟩,⟨(R u39 Z1770 39),Z5436,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2499 49),(R (R Z6318 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z294,Z3741,(R (R (R Z7431 u16 16) u80 80) u88 88),Z294⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z4719 u56 56) u120 120),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z1957,(R (R Z5694 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6478 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z503,Z3991,(R Z7635 u88 88),Z503⟩,⟨Z1408,(R (R Z5069 u56 56) u120 120),Z1408,Z1408⟩,⟨(R u109 Z2128 109),Z6008,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2999,Z6656,Z2999,Z2999⟩⟩,⟨⟨(R Z746 u16 16),Z4235,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1529 93),Z5247,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2319 109),Z6170,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3254,Z6846,Z3254,Z3254⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R (R Z6940 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z907,Z4290,Z907,Z907⟩,⟨(R u93 (R u87 Z1594 87) 93),(R (R Z5299 u56 56) u120 120),(R u93 (R u87 Z1594 87) 93),(R u93 (R u87 Z1594 87) 93)⟩,⟨(R u109 Z2356 109),Z6216,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z177,Z3595,(R (R (R Z7295 u16 16) u80 80) u88 88),Z177⟩,⟨(R Z1036 u88 88),(R (R Z4538 u56 56) u120 120),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1840 u44 44),(R (R Z5490 u56 56) u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2523 49),Z6362,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z353,Z3810,(R (R Z7457 u16 16) u80 80),Z353⟩,⟨Z1307,Z4787,Z1307,Z1307⟩,⟨(R u39 Z1987 39),(R (R Z5775 u56 56) u120 120),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u62 Z2743 62),(R Z6532 u64 64),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z554,(R (R Z4035 u56 56) u120 120),Z7706,Z554⟩,⟨(R u124 Z1446 124),Z5118,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2189,Z6058,Z2189,Z2189⟩,⟨(R u124 Z3034 124),Z6720,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3394,(R Z7015 u64 64),(R u1 Z39 1)⟩,⟨Z936,Z4342,Z936,Z936⟩,⟨Z1659,Z5346,Z1659,Z1659⟩,⟨(R u45 (R u39 Z2397 39) 45),Z6256,(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩⟩,⟨⟨Z244,Z3649,Z7374,Z244⟩,⟨Z1105,Z4603,Z1105,Z1105⟩,⟨(R u108 Z1858 108),Z5607,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2555 113),Z6414,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z383,Z3853,(R (R (R Z7482 u16 16) u64 64) u80 80),Z383⟩,⟨Z1350,Z4831,Z1350,Z1350⟩,⟨(R u39 Z2034 39),Z5886,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6568 u64 64),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4155,(R Z7762 u64 64),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1485 93),Z5150,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u108 Z2224 108),Z6096,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u124 Z3089 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3464,(R Z7176 u88 88),(R u65 Z71 65)⟩,⟨Z989,Z4442,Z989,Z989⟩,⟨Z1737,Z5381,Z1737,Z1737⟩,⟨(R u108 Z2467 108),(R (R Z6300 u16 16) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨Z282,Z3712,(R (R Z7414 u16 16) u80 80),Z282⟩,⟨(R Z1145 u88 88),(R (R Z4677 u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1931,Z5656,Z1931,Z1931⟩,⟨(R u113 Z2602 113),(R Z6450 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u12 Z460 12),Z3881,Z7533,(R u12 Z460 12)⟩,⟨Z1384,(R (R Z4872 u56 56) u120 120),Z1384,Z1384⟩,⟨(R (R Z2081 u103 103) u120 120),Z5980,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u62 Z2952 62),Z6608,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z696,Z4207,Z696,Z696⟩,⟨(R u29 Z1501 29),Z5209,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2297 45),Z6134,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z6818 u88 88),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3528,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z125 65)⟩,⟨Z1005,Z4487,Z1005,Z1005⟩,⟨(R Z1812 u103 103),Z5443,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2506 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z298,Z3760,(R (R Z7435 u16 16) u80 80),Z298⟩,⟨Z1215,Z4753,Z1215,Z1215⟩,⟨Z1964,Z5708,Z1964,Z1964⟩,⟨(R (R Z2653 u56 56) u60 60),Z6494,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨(R Z507 u76 76),Z4002,(R (R Z7642 u64 64) u88 88),(R Z507 u76 76)⟩,⟨Z1412,Z5076,Z1412,Z1412⟩,⟨Z2145,Z6016,Z2145,Z2145⟩,⟨Z3016,Z6664,Z3016,Z3016⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4240 u56 56) u120 120),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1552 u126 126),Z5252,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2323 109),(R (R Z6176 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,Z6851,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3351,Z6948,(R u65 Z26 65)⟩,⟨Z922,(R (R Z4297 u56 56) u120 120),Z922,Z922⟩,⟨(R Z1627 u16 16),Z5317,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2362 109),Z6224,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z186,Z3616,(R (R Z7299 u16 16) u80 80),Z186⟩,⟨(R Z1040 u88 88),Z4562,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u108 Z1846 108),(R (R Z5505 u56 56) u120 120),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2527 49),Z6380,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z359,Z3817,(R (R Z7462 u16 16) u80 80),Z359⟩,⟨Z1327,Z4798,Z1327,Z1327⟩,⟨(R u39 Z1994 39),Z5797,(R u39 Z1994 39),(R u39 Z1994 39)⟩,⟨(R Z2757 u56 56),Z6540,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z558,Z4123,(R Z7722 u64 64),Z558⟩,⟨(R u124 Z1454 124),Z5127,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2207,Z6066,Z2207,Z2207⟩,⟨Z3044,(R Z6752 u88 88),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3433,(R (R Z7072 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R Z959 u23 23),Z4352,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5354,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2412 109),Z6270,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z256,Z3671,(R (R (R Z7399 u16 16) u80 80) u88 88),Z256⟩,⟨Z1114,(R (R Z4607 u56 56) u120 120),Z1114,Z1114⟩,⟨(R u108 Z1862 108),(R (R Z5613 u56 56) u120 120),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2574,Z6420,Z2574,Z2574⟩⟩,⟨⟨(R Z402 u88 88),Z3857,(R (R (R Z7487 u16 16) u64 64) u80 80),(R Z402 u88 88)⟩,⟨Z1356,Z4839,Z1356,Z1356⟩,⟨Z2041,Z5930,Z2041,Z2041⟩,⟨Z2893,Z6580,Z2893,Z2893⟩⟩,⟨⟨Z618,Z4167,(R Z7775 u64 64),Z618⟩,⟨(R u93 Z1489 93),(R (R Z5161 u56 56) u120 120),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,Z6108,Z2241,Z2241⟩,⟨(R u124 Z3093 124),(R (R Z6787 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3489,Z7185,(R u1 Z91 1)⟩,⟨Z993,Z4450,Z993,Z993⟩,⟨Z1755,(R (R Z5386 u56 56) u120 120),Z1755,Z1755⟩,⟨Z2475,(R (R Z6306 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨Z286,Z3718,(R (R Z7421 u16 16) u80 80),Z286⟩,⟨(R u87 Z1187 87),Z4691,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1940,Z5666,Z1940,Z1940⟩,⟨(R u113 Z2612 113),(R Z6458 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u12 Z472 12),Z3886,(R Z7572 u88 88),(R u12 Z472 12)⟩,⟨Z1391,(R (R Z4894 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u45 Z2095 45),Z5988,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R Z2970 u60 60),Z6616,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z718 u80 80),Z4218,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1505 29),Z5216,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2306 45),Z6146,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3211,Z6829,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3547,Z7240,(R u65 Z129 65)⟩,⟨Z1009,Z4492,Z1009,Z1009⟩,⟨(R Z1817 u103 103),Z5453,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2510 113),(R (R Z6340 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u39 Z309 39),Z3764,(R (R Z7442 u16 16) u80 80),(R u39 Z309 39)⟩,⟨(R Z1227 u56 56),Z4758,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1969,(R (R Z5721 u56 56) u120 120),Z1969,Z1969⟩,⟨(R u124 Z2668 124),Z6501,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z511 u76 76),Z4010,(R Z7661 u88 88),(R Z511 u76 76)⟩,⟨(R u12 Z1416 12),Z5082,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R Z2158 u44 44),Z6030,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R Z3020 u60 60),Z6676,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4256,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),Z5259,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2328 109),Z6184,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3309 124),Z6861,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41362 ok41362)
