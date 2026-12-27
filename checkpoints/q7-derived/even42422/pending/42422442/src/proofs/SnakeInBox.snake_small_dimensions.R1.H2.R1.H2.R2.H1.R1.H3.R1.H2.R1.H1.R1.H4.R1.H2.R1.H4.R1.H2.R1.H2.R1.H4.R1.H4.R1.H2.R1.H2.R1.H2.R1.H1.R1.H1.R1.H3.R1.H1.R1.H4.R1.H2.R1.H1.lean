import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s27924 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 57349) (lf 57349)) (node (lf 1026919682161262724) (lf 711654508132024348) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 954873085387358340) (lf 10403102742) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315693637) (lf 8707691955289546227748) (lf 7315693637) (lf 7315693637))) (node (node (lf 40133852274697) (lf 107212853313564) (lf 40133852274697) (lf 40133852274697)) (node (lf 1062944631225090188) (lf 7084369466302363254814) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7315497029) (lf 7969624018563054534664) (lf 7315497029) (lf 7315497029)) (lf 1080994218402152620)) (node (node (lf 11745353871) (lf 819734300642705424) (lf 11745353871) (lf 11745353871)) (node (lf 134702591025331) (lf 100067235512366) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002018649834406036) (lf 101164599672846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 135805928128694)) (node (node (lf 963857191810515078) (lf 810733698323546136) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564843) (lf 116561118134336) (lf 1564843) (lf 1564843)) (node (lf 6510321741) (lf 140748495257636) (lf 6510321741) (lf 6510321741)) (lf 3309861))) (node (node (node (lf 1597579) (lf 3244397) (lf 1597579) (lf 1597579)) (node (lf 7046750245) (lf 95667980976156) (lf 7046750245) (lf 7046750245)) (node (lf 14430036103) (lf 14496235547) (lf 14430036103) (lf 14430036103)) (node (lf 1892455) (lf 1062950674377408560) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 11544059948) (lf 11476770955) (lf 11476770955)) (node (lf 131404458746023) (lf 109961766567966) (lf 131404458746023) (lf 131404458746023)) (node (lf 130856783495310) (lf 135249057988616) (lf 130856783495310) (lf 130856783495310)) (lf 1974385)) (node (node (lf 79724123619464) (lf 6420178585559972954128) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424633258023) (lf 8264961099116549947444) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415255) (lf 9445705821332718682126) (lf 135804250415255) (lf 135804250415255)) (lf 8657969217)) (node (node (lf 10330573028832560988168) (lf 819749693805658136) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 532543) (lf 14227767372) (lf 532543) (lf 532543)) (node (lf 6376054815) (lf 16509747248) (lf 6376054815) (lf 6376054815)) (lf 3424565))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 7046897673) (lf 109961632350236) (lf 7046897673) (lf 7046897673)) (node (lf 57730333745221) (lf 91269867372582) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 8560262128882793775160) (lf 16577781927) (lf 16577781927))) (node (node (lf 95117487743115) (lf 13087801408) (lf 95117487743115) (lf 95117487743115)) (node (lf 62126769446959) (lf 8855220876281263800364) (lf 62126769446959) (lf 62126769446959)) (node (lf 5839167571) (lf 1044909887320358920) (lf 5839167571) (lf 5839167571)) (lf 1153054011731837160)) (node (node (lf 46731190542357) (lf 783705505100316688) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 123157382692916) (lf 135801968320663) (lf 135801968320663)) (node (lf 48933972287513) (lf 9445705824631253565460) (lf 48933972287513) (lf 48933972287513)) (lf 3514795)) (node (node (lf 120956816408716) (lf 1080962874132037656) (lf 120956816408716) (lf 120956816408716)) (node (lf 11806208975238779568176) (lf 10402988040) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1153045214564942040) (lf 118760544075846) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3547567))) (node (node (node (lf 2617434119) (lf 86865915133976) (lf 2617434119) (lf 2617434119)) (node (lf 59926672416805) (lf 7379472335485979164702) (lf 59926672416805) (lf 59926672416805)) (node (lf 1044953874296258756) (lf 882806692436803640) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 15906726059)) (node (node (lf 9961448981879765196810) (lf 14227767363) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 92487031301390908245950482) (lf 954857684640301100) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 91268860657676) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 1675403390463279156)) (node (node (lf 17044108140563) (lf 105562780467216) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362543129) (lf 116560447045686) (lf 4362543129) (lf 4362543129)) (node (lf 761931) (lf 7231952421693516349462) (lf 761931) (lf 761931)) (lf 3424537)) (node (node (lf 1351843) (lf 117653516156952) (lf 1351843) (lf 1351843)) (node (lf 1614019) (lf 828747552983023628) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 135255903092846) (lf 1925349) (lf 1925349)) (lf 3244369)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 86871887822876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1630279) (lf 882790749182656534) (lf 1630279) (lf 1630279)) (node (lf 6778560549) (lf 9445777891021384646692) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499205) (lf 13087506460) (lf 110510650499205) (lf 110510650499205)) (node (lf 61026184060967) (lf 7896026205547059920926) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827939107644646129676) (lf 666607514862911496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7584210991)) (node (node (lf 26939175854093) (lf 954842291477086224) (lf 26939175854093) (lf 26939175854093)) (node (lf 101716973625493) (lf 105564793733166) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106488855) (lf 7231862345302922264590) (lf 48934106488855) (lf 48934106488855)) (lf 17248985309)) (node (node (lf 13745439023113) (lf 963856087935844376) (lf 13745439023113) (lf 13745439023113)) (node (lf 1400987) (lf 123158187999296) (lf 1400987) (lf 1400987)) (node (lf 6241755165) (lf 118758396592166) (lf 6241755165) (lf 6241755165)) (lf 3457321))) (node (node (node (lf 1089541) (lf 3457393) (lf 1089541) (lf 1089541)) (node (lf 3825524745) (lf 98966515908636) (lf 3825524745) (lf 3825524745)) (node (lf 48933166964805) (lf 16510050422) (lf 48933166964805) (lf 48933166964805)) (node (lf 7986864231) (lf 1153030364848504880) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624500363) (lf 107214061273134) (lf 13624500363) (lf 13624500363)) (node (lf 1071952929991475342) (lf 10603823134) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5167980561) (lf 7969732104954111623176) (lf 5167980561) (lf 5167980561)) (lf 7584211049)) (node (node (lf 1204243) (lf 711647911062257680) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855654) (lf 105565196386356) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571222) (lf 101165002326036) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248952513)) (node (node (lf 1286299) (lf 1080958476085461016) (lf 1286299) (lf 1286299)) (node (lf 4228243487) (lf 8855401042256591503444) (lf 4228243487) (lf 4228243487)) (node (lf 15101321375) (lf 118759604551736) (lf 15101321375) (lf 15101321375)) (lf 3424567))) (node (node (node (lf 11074117765) (lf 3408255) (lf 11074117765) (lf 11074117765)) (node (lf 3154485291) (lf 10469605404) (lf 3154485291) (lf 3154485291)) (node (lf 5973286921) (lf 972868789379727398) (lf 5973286921) (lf 5973286921)) (node (lf 7047258185) (lf 8781695115361749106744) (lf 7047258185) (lf 7047258185))) (node (node (lf 95118293082253) (lf 13422362659) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703085) (lf 7896017206044386557996) (lf 7583703085) (lf 7583703085)) (node (lf 16309199059) (lf 8560117987306438590472) (lf 16309199059) (lf 16309199059)) (lf 140753663541480)) (node (node (lf 117108525670547) (lf 95667175669776) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076626847213796245654) (lf 8855301946572114755638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709622509781) (lf 101165136543766) (lf 123709622509781) (lf 123709622509781)) (lf 3227913)) (node (node (lf 10551960982613777399830) (lf 1008906378532012056) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11806492703664705568816) (lf 828747552714588168) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 140752589668568) (lf 127557845188696) (lf 140752589668568) (lf 140752589668568)) (lf 3293509))) (node (node (node (lf 10134560903) (lf 13086851096) (lf 10134560903) (lf 10134560903)) (node (lf 90673421238059478307651620) (lf 8855211861385427648542) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1044953874296258696) (lf 1153022670079524920) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1941613)) (node (node (lf 9731956875) (lf 14362632278) (lf 9731956875) (lf 9731956875)) (node (lf 12282388627) (lf 117659287601196) (lf 12282388627) (lf 12282388627)) (node (lf 119311307530437) (lf 108861046964236) (lf 119311307530437) (lf 119311307530437)) (lf 134706483601589)) (node (node (lf 47832447000599) (lf 109960827043856) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416630964) (lf 8855446061760190873654) (lf 12416630964) (lf 12416630964)) (node (lf 1810643) (lf 9445840933719586553878) (lf 1810643) (lf 1810643)) (lf 3440925)) (node (node (lf 1351717) (lf 963886874261880856) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1044920335097200652) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 747687701318516772) (lf 1925351) (lf 1925351)) (lf 3391829)))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 7895981168451274506268) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 98531217821732469624815622) (lf 11007123492) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638241445) (lf 7969822193439333613606) (lf 15638241445) (lf 15638241445))) (node (node (lf 109960357789828) (lf 878307491057238046) (lf 109960357789828) (lf 109960357789828)) (node (lf 91276186993368266130636814) (lf 864777994974527518) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 16040845511) (lf 91268592222216) (lf 16040845511) (lf 16040845511)) (lf 16175194347)) (node (node (lf 3288473615) (lf 6420169578360718196752) (lf 3288473615) (lf 3288473615)) (node (lf 828761849185206420) (lf 8265096203806836424750) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 103366625961301253300994070) (lf 828740400520232974) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 17181802716)) (node (node (lf 48932092846103) (lf 774706000279355416) (lf 48932092846103) (lf 48932092846103)) (node (lf 4362575901) (lf 13422395464) (lf 4362575901) (lf 4362575901)) (node (lf 1810645) (lf 12348489776) (lf 1810645) (lf 1810645)) (lf 3457325))) (node (node (node (lf 4630585349) (lf 3228021) (lf 4630585349) (lf 4630585349)) (node (lf 3288637449) (lf 8264961085922410414108) (lf 3288637449) (lf 3288637449)) (node (lf 7047028807) (lf 828752501791981604) (lf 7047028807) (lf 7047028807)) (node (lf 16040927463) (lf 1071984262045827120) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143932939) (lf 12080144436) (lf 42333143932939) (lf 42333143932939)) (node (lf 3288719405) (lf 117658348077086) (lf 3288719405) (lf 3288719405)) (node (lf 7584096329) (lf 6789149491433807593480) (lf 7584096329) (lf 7584096329)) (lf 8657969261)) (node (node (lf 12013707411) (lf 7084324422609508073488) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 1008905279020564532) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 135249863294996) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 1286173) (lf 963865983540641816) (lf 1286173) (lf 1286173)) (node (lf 12953575599) (lf 131955623329876) (lf 12953575599) (lf 12953575599)) (node (lf 1843297) (lf 135252279214136) (lf 1843297) (lf 1843297)) (lf 3506491))) (node (node (node (lf 13221798021) (lf 3539327) (lf 13221798021) (lf 13221798021)) (node (lf 11611234443) (lf 8265105201110486532124) (lf 11611234443) (lf 11611234443)) (node (lf 110514274869385) (lf 107762541953072) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992019110461640) (lf 8560262136579375169606) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 774698310208405636) (lf 116553870311491) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362477585) (lf 100067101294636) (lf 4362477585) (lf 4362477585)) (node (lf 16309182611) (lf 7969885227341442498568) (lf 16309182611) (lf 16309182611)) (lf 7986896979)) (node (node (lf 117110136348821) (lf 7084369458605781860368) (lf 117110136348821) (lf 117110136348821)) (node (lf 35737953558581) (lf 7896107283534492270646) (lf 35737953558581) (lf 35737953558581)) (node (lf 1008925627905638600) (lf 129752439291926) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3162383)) (node (node (lf 999886538786652302) (lf 963875879145439256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140750441922744) (lf 1071941932593037320) (lf 140750441922744) (lf 140750441922744)) (node (lf 827459) (lf 140751984918616) (lf 827459) (lf 827459)) (lf 3260743))) (node (node (node (lf 11208351879) (lf 286744) (lf 11208351879) (lf 11208351879)) (node (lf 90673421238059478307602444) (lf 8264925058224903012382) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5167996939) (lf 1062957274601717828) (lf 5167996939) (lf 5167996939)) (lf 13429734148749317144652)) (node (node (lf 96217938927759) (lf 15033172035) (lf 96217938927759) (lf 96217938927759)) (node (lf 1482805) (lf 7084360467899201519662) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 140746884644876) (lf 121510599237781) (lf 121510599237781)) (lf 1103514964915290292)) (node (node (lf 100615985488019) (lf 9664299024) (lf 100615985488019) (lf 100615985488019)) (node (lf 499763) (lf 8855337980866691924032) (lf 499763) (lf 499763)) (node (lf 1827019) (lf 107763145932836) (lf 1827019) (lf 1827019)) (lf 3359007)) (node (node (lf 29140078338053) (lf 1080981565829988376) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681115943860034904130) (lf 1153006726154289164) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990891) (lf 8560036937906308562980) (lf 1990891) (lf 1990891)) (lf 3424599)))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 7084333436405832597532) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512007) (lf 13153894427) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 9445705834526858215462) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 10603749406) (lf 1006739467) (lf 1006739467)) (node (lf 96218744414351) (lf 8855301933377975222302) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783528134) (lf 108860778528776) (lf 130856783528134) (lf 130856783528134)) (lf 16175194287)) (node (node (lf 3288473609) (lf 702640711807500304) (lf 3288473609) (lf 3288473609)) (node (lf 1098979476296204436) (lf 117659421818926) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610110881991) (lf 1062927584633159694) (lf 122610110881991) (lf 122610110881991)) (lf 1720445433782452286)) (node (node (lf 48932092846089) (lf 963857187447488536) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564735) (lf 123158724870216) (lf 1564735) (lf 1564735)) (node (lf 6510338135) (lf 15570108464) (lf 6510338135) (lf 6510338135)) (lf 3506479))) (node (node (node (lf 2483200005) (lf 3277175) (lf 2483200005) (lf 2483200005)) (node (lf 7046733833) (lf 8855301932278463594524) (lf 7046733833) (lf 7046733833)) (node (lf 57729259986953) (lf 1062939682415673380) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 7969876246530466807864) (lf 16577847527) (lf 16577847527))) (node (node (lf 42333143932933) (lf 13087719478) (lf 42333143932933) (lf 42333143932933)) (node (lf 4362477615) (lf 7084333445201925619756) (lf 4362477615) (lf 4362477615)) (node (lf 1513262256455483408) (lf 8707610875103090622472) (lf 1513262256455483408) (lf 1513262256455483408)) (lf 132507192107241)) (node (node (lf 7748434236364146507923) (lf 8855211853688846254096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 116560312827956) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348761) (lf 972858889278455828) (lf 53332287348761) (lf 53332287348761)) (lf 3260675)) (node (node (lf 10478164998020038606860) (lf 819754091852234776) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12819226783) (lf 131956428636256) (lf 12819226783) (lf 12819226783)) (node (lf 8657838169) (lf 127556503011396) (lf 8657838169) (lf 8657838169)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 107212048007184) (lf 4764803079) (lf 4764803079)) (node (lf 8633859947400709554314) (lf 123155772080156) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128107668906181) (lf 129752774836272) (lf 128107668906181) (lf 128107668906181)) (lf 131957033566408)) (node (node (lf 1171471) (lf 131954482479180) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 105564659515436) (lf 1466419) (lf 1466419)) (node (lf 64327403610181) (lf 8781623031379431981064) (lf 64327403610181) (lf 64327403610181)) (lf 16443662515)) (node (node (lf 954862087519248530) (lf 7379562399781945344016) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 3825655833) (lf 954863182198439990) (lf 3825655833) (lf 3825655833)) (node (lf 123159866687688) (lf 747680004737122326) (lf 123159866687688) (lf 123159866687688)) (lf 3457297)) (node (node (lf 303139) (lf 963880277192015896) (lf 303139) (lf 303139)) (node (lf 565315) (lf 10403020812) (lf 565315) (lf 565315)) (node (lf 876611) (lf 140753058660456) (lf 876611) (lf 876611)) (lf 3391821))) (node (node (node (lf 13356032135) (lf 711654507528044572) (lf 13356032135) (lf 13356032135)) (node (lf 130303739076749) (lf 810734799445983262) (lf 130303739076749) (lf 130303739076749)) (node (lf 7315497035) (lf 1044943975603830854) (lf 7315497035) (lf 7315497035)) (lf 16175177957)) (node (node (lf 10671480971) (lf 16107724912) (lf 10671480971) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 7379517380278345973806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510330671253) (lf 666610813397794830) (lf 121510330671253) (lf 121510330671253)) (lf 135805995245751)) (node (node (lf 118208171532423) (lf 123154966773776) (lf 118208171532423) (lf 118208171532423)) (node (lf 516123) (lf 1080969471202000960) (lf 516123) (lf 516123)) (node (lf 1663131) (lf 129753378816036) (lf 1663131) (lf 1663131)) (lf 3490079)) (node (node (lf 125906229502117) (lf 6420178592157042720796) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377215173) (lf 10403086356) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 972867685371478052) (lf 7315726437) (lf 7315726437)) (lf 3277145))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 90117) (lf 90117)) (node (lf 8412526040113556504708) (lf 7895918118056491204636) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1026930679425286276) (lf 738675561106538518) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315693605) (lf 9445561718239270469668) (lf 7315693605) (lf 7315693605))) (node (node (lf 4899086345) (lf 1008892084880957468) (lf 4899086345) (lf 4899086345)) (node (lf 129753983254668) (lf 7379517371482252951582) (lf 129753983254668) (lf 129753983254668)) (node (lf 5167947789) (lf 78074452492296) (lf 5167947789) (lf 5167947789)) (lf 1957999)) (node (node (lf 6420178585566483398790) (lf 864770297587499024) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 99517816152213) (lf 7379562416274619760686) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 118756785979406) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1112522164304265398)) (node (node (lf 963870386419851410) (lf 864776894657298456) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564827) (lf 8855401031261475225664) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 11140464678) (lf 6510321693) (lf 6510321693)) (lf 3227943))) (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 3825606695) (lf 810733699934355484) (lf 3825606695) (lf 3825606695)) (node (lf 8486466154191170060422) (lf 14496784472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449944167) (lf 1071957873766367280) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624254603) (lf 11543273516) (lf 13624254603) (lf 13624254603)) (node (lf 131403384938639) (lf 954849988058906654) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978770662473870) (lf 140746616209416) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 7584211053)) (node (node (lf 9731948684) (lf 6715326490739862650896) (lf 9731948684) (lf 9731948684)) (node (lf 65424633258007) (lf 100067638165556) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804116066455) (lf 82473304375316) (lf 135804116066455) (lf 135804116066455)) (lf 8657838145)) (node (node (lf 10330573028832560971784) (lf 864785690750451736) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4228309039) (lf 14362001484) (lf 4228309039) (lf 4228309039)) (node (lf 778271) (lf 17180917808) (lf 778271) (lf 778271)) (lf 3506485))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 10920724719606016802824) (lf 954848888547278876) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 48933166948361) (lf 828753601303609382) (lf 48933166948361) (lf 48933166948361)) (node (lf 15503777959) (lf 9076770962947600744504) (lf 15503777959) (lf 15503777959))) (node (node (lf 95118293049483) (lf 109956263641123) (lf 95118293049483) (lf 95118293049483)) (node (lf 62125695688721) (lf 95669054717996) (lf 62125695688721) (lf 62125695688721)) (node (lf 7718215763) (lf 1071931485487235080) (lf 7718215763) (lf 7718215763)) (lf 1153054011731837160)) (node (node (lf 46732801155093) (lf 7822203192758487072784) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 131953475846196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287234073) (lf 90170020102166) (lf 53332287234073) (lf 53332287234073)) (lf 3547567)) (node (node (lf 990878240020267148) (lf 12080021528) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 96718788228421268288241712) (lf 738675560167014408) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 123709958095064) (lf 127556637229126) (lf 123709958095064) (lf 123709958095064)) (lf 3178821))) (node (node (node (lf 4764917767) (lf 107212987154456) (lf 4764917767) (lf 4764917767)) (node (lf 59926672416781) (lf 774706002426953758) (lf 59926672416781) (lf 59926672416781)) (node (lf 972888033719779464) (lf 972878684984377400) (lf 972888033719779464) (lf 972888033719779464)) (lf 16040943819)) (node (node (lf 9961448981879765196806) (lf 14228676692) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12282405043) (lf 11543347244) (lf 12282405043) (lf 12282405043)) (node (lf 102762974726248130400632852) (lf 9395634188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13724904574675183108148)) (node (node (lf 17044108140551) (lf 900799095412162576) (lf 17044108140551) (lf 17044108140551)) (node (lf 106115288719541) (lf 8265105215404137693238) (lf 106115288719541) (lf 106115288719541)) (node (lf 680011) (lf 7969822184643240591382) (lf 680011) (lf 680011)) (lf 3490073)) (node (node (lf 1368227) (lf 123151745384472) (lf 1368227) (lf 1368227)) (node (lf 1630403) (lf 882790748511567884) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 140753461313646) (lf 1990885) (lf 1990885)) (lf 3195219)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 6420241642551826022428) (lf 100617059360903) (lf 100617059360903)) (node (lf 12027736550504451858498) (lf 1044920335768289302) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906709733) (lf 828753594659766310) (lf 15906709733) (lf 15906709733))) (node (node (lf 79174032212100) (lf 878296495940796446) (lf 79174032212100) (lf 79174032212100)) (node (lf 61026184060943) (lf 8264961087021922041886) (lf 61026184060943) (lf 61026184060943)) (node (lf 16040681671) (lf 82472499068936) (lf 16040681671) (lf 16040681671)) (lf 7449960495)) (node (node (lf 1140973581) (lf 1080943082922508304) (lf 1140973581) (lf 1140973581)) (node (lf 134702591025317) (lf 109962840309806) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426915254295) (lf 7305649321597894688782) (lf 65426915254295) (lf 65426915254295)) (lf 17248919773)) (node (node (lf 31337759301653) (lf 1008892084880637976) (lf 31337759301653) (lf 31337759301653)) (node (lf 104465551409306) (lf 131954281152576) (lf 104465551409306) (lf 104465551409306)) (node (lf 15101305045) (lf 127554489745446) (lf 15101305045) (lf 15101305045)) (lf 3244331))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 7046897703) (lf 7379517370382741323804) (lf 7046897703) (lf 7046897703)) (node (lf 57729259987013) (lf 17181139072) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1044953867785797680) (lf 7449927751) (lf 7449927751))) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 8265096195010743402526) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7584096333) (lf 8560027915313891016712) (lf 7584096333) (lf 7584096333)) (lf 7584210993)) (node (node (lf 1543675923) (lf 8855148803294062952464) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 900818886621462580) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 107762072190996) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248821441)) (node (node (lf 1302683) (lf 11543085080) (lf 1302683) (lf 1302683)) (node (lf 516143) (lf 117661971955796) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 127555697705016) (lf 1827031) (lf 1827031)) (lf 3359035))) (node (node (node (lf 13221601413) (lf 3441023) (lf 13221601413) (lf 13221601413)) (node (lf 3020251147) (lf 8265096193911231774748) (lf 3020251147) (lf 3020251147)) (node (lf 7047028745) (lf 1044926383417786406) (lf 7047028745) (lf 7047028745)) (node (lf 13282160193960349040712) (lf 7969885260326791331908) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 95118293049477) (lf 13422362691) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605713) (lf 8264952087519248678956) (lf 35737416605713) (lf 35737416605713)) (node (lf 14295916691) (lf 9445561702846107680776) (lf 14295916691) (lf 14295916691)) (lf 140753663525096)) (node (node (lf 117110136283283) (lf 7084360451406527102992) (lf 117110136283283) (lf 117110136283283)) (node (lf 9076653869361651826838) (lf 105565330604086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441764553) (lf 107762206408726) (lf 119311441764553) (lf 119311441764553)) (lf 3326217)) (node (node (lf 10551960982613777399822) (lf 1080963973643681816) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806492703664571351088) (lf 882790748243132424) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 140752589652184) (lf 129756868477016) (lf 140752589652184) (lf 140752589652184)) (lf 3162439))) (node (node (node (lf 11208302727) (lf 116559171977240) (lf 11208302727) (lf 11208302727)) (node (lf 90673421184014633310388236) (lf 94568603549726) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1044953874296242312) (lf 891820488761327684) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 59930564993069)) (node (node (lf 87420906365063) (lf 14362001475) (lf 87420906365063) (lf 87420906365063)) (node (lf 16308953267) (lf 8855446056262632734764) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771155) (lf 118756651761676) (lf 134704738771155) (lf 134704738771155)) (lf 16443547861)) (node (node (lf 30238650327059) (lf 954842291477512208) (lf 30238650327059) (lf 30238650327059)) (node (lf 12886417590) (lf 123157516910646) (lf 12886417590) (lf 12886417590)) (node (lf 1810635) (lf 91270471270436) (lf 1810635) (lf 1810635)) (lf 3473693)) (node (node (lf 3557138469) (lf 1008922871206674456) (lf 3557138469) (lf 3557138469)) (node (lf 46734412161093) (lf 1062934733606715404) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 6789149506826970382372) (lf 1990887) (lf 1990887)) (lf 3424597)))) (node (node (node (node (lf 1597573) (lf 3162467) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 8264916049926136627228) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12027736550504384708614) (lf 11141341222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443613413) (lf 8560118003799113007142) (lf 16443613413) (lf 16443613413))) (node (node (lf 109960827576454) (lf 107212987531294) (lf 109960827576454) (lf 109960827576454)) (node (lf 91277957943850287122169894) (lf 7822284265248361283614) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14966907023) (lf 9127198728) (lf 14966907023) (lf 14966907023)) (lf 132507192090799)) (node (node (lf 26939175837705) (lf 6641530507245635469328) (lf 26939175837705) (lf 26939175837705)) (node (lf 1098979476296319140) (lf 116559910174766) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 103367511432038939215151126) (lf 882783596853985294) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16376496348)) (node (node (lf 31337759285257) (lf 864777994168942616) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074925) (lf 8855392028460266979400) (lf 4094074925) (lf 4094074925)) (node (lf 14832803997) (lf 13153894448) (lf 14832803997) (lf 14832803997)) (lf 3359023))) (node (node (node (lf 1409392645) (lf 3211639) (lf 1409392645) (lf 1409392645)) (node (lf 7046832165) (lf 100066027552796) (lf 7046832165) (lf 7046832165)) (node (lf 4899528713) (lf 882795697320525860) (lf 4899528713) (lf 4899528713)) (node (lf 16577798375) (lf 1153049056546455600) (lf 16577798375) (lf 16577798375))) (node (node (lf 24740957921293) (lf 13087703092) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416622125) (lf 8855446048566051340318) (lf 35737416622125) (lf 35737416622125)) (node (lf 6510157841) (lf 7231871349203642138632) (lf 6510157841) (lf 6510157841)) (lf 7584194609)) (node (node (lf 14161191059) (lf 7379472327789397770256) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 1080962874132234292) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348821) (lf 738671705970737172) (lf 53332287348821) (lf 53332287348821)) (lf 3195139)) (node (node (lf 10478020865789331144716) (lf 1008901980485435416) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575583) (lf 8855446079352376918102) (lf 12953575583) (lf 12953575583)) (node (lf 6510338137) (lf 140749837434936) (lf 6510338137) (lf 6510338137)) (lf 3350935))) (node (node (node (lf 7231862348606289805445) (lf 79169333690384) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15772000427) (lf 8855401011470265925660) (lf 15772000427) (lf 15772000427)) (node (lf 128107668906183) (lf 108862053597232) (lf 128107668906183) (lf 128107668906183)) (node (lf 131957033582820) (lf 8707836089169320017990) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 774704907479523466) (lf 116561319460940) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7583834161) (lf 864785691555921964) (lf 7583834161) (lf 7583834161)) (node (lf 8929188018558074372242) (lf 8560181037701221892104) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 7986896947)) (node (node (lf 117110136283269) (lf 8264961079325340647440) (lf 117110136283269) (lf 117110136283269)) (node (lf 31339772813337) (lf 8265042165009354391606) (lf 31339772813337) (lf 31339772813337)) (node (lf 1008925627905638600) (lf 135249997512726) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3211535)) (node (node (lf 999903581552459926) (lf 1008911876090232856) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140750441922744) (lf 1107970729612066824) (lf 140750441922744) (lf 140750441922744)) (node (lf 843843) (lf 129757942218856) (lf 843843) (lf 843843)) (lf 3293511))) (node (node (node (lf 13355835527) (lf 1335320) (lf 13355835527) (lf 13355835527)) (node (lf 95119232770189) (lf 8855220868584682405918) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 1071964473856475204) (lf 1925323) (lf 1925323)) (lf 16175177963)) (node (node (lf 10671497359) (lf 15033983072) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412517) (lf 8264952088618760306734) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 972854491231944716) (lf 134704738771141) (lf 134704738771141)) (lf 2023543)) (node (node (lf 118208171532435) (lf 116557896908816) (lf 118208171532435) (lf 118208171532435)) (node (lf 499755) (lf 109964048269376) (lf 499755) (lf 499755)) (node (lf 1826971) (lf 108862657576996) (lf 1826971) (lf 1826971)) (lf 3408159)) (node (node (lf 55528894341157) (lf 14362001432) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926090784102505085681668) (lf 10403037198) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925315) (lf 8707610890496253411364) (lf 1925315) (lf 1925315)) (lf 3490135)))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 1597575) (lf 1597575)) (node (lf 3288653861) (lf 7895990175650529263644) (lf 3288653861) (lf 3288653861)) (node (lf 127008023060679) (lf 13154607172) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547813) (lf 9445777892120896274470) (lf 16443547813) (lf 16443547813))) (node (node (lf 2885804043) (lf 13087522846) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971431) (lf 105563719991326) (lf 131403384971431) (lf 131403384971431)) (node (lf 122059348295822) (lf 118756383326216) (lf 122059348295822) (lf 122059348295822)) (lf 16040943791)) (node (node (lf 10035244958226898321416) (lf 7822122127965194256400) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1499191) (lf 8855446057362144362542) (lf 1499191) (lf 1499191)) (node (lf 122610110881943) (lf 1152999578522746894) (lf 122610110881943) (lf 122610110881943)) (lf 1720439936224313406)) (node (node (lf 10330428896601853558792) (lf 10603446296) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4362592311) (lf 131954818023496) (lf 4362592311) (lf 4362592311)) (node (lf 794719) (lf 15838576688) (lf 794719) (lf 794719)) (lf 3277107))) (node (node (node (lf 4630683653) (lf 3309943) (lf 4630683653) (lf 4630683653)) (node (lf 3825606665) (lf 105563585773596) (lf 3825606665) (lf 3825606665)) (node (lf 5973286981) (lf 1071946881670430756) (lf 5973286981) (lf 5973286981)) (node (lf 16040911047) (lf 8560172056890246201400) (lf 16040911047) (lf 16040911047))) (node (node (lf 42334217805837) (lf 1080971125838446656) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719377) (lf 7379481350381815316524) (lf 3288719377) (lf 3288719377)) (node (lf 1513271052548505616) (lf 9445480638052814864392) (lf 1513271052548505616) (lf 1513271052548505616)) (lf 141303419363565)) (node (node (lf 1220629) (lf 94567664025616) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8265105214304626065460) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106505241) (lf 1044916484390125588) (lf 48934106505241) (lf 48934106505241)) (lf 3293443)) (node (node (lf 86321998758028) (lf 98961147199512) (lf 86321998758028) (lf 86321998758028)) (node (lf 864796144030826654) (lf 698134917183275016) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12987084341976450695256) (lf 129755526299716) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3473729))) (node (node (node (lf 1543626759) (lf 1080971122617221136) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 131951865233436) (lf 1417261) (lf 1417261)) (node (lf 119310502109321) (lf 130852286480432) (lf 119310502109321) (lf 119310502109321)) (lf 7449976939)) (node (node (lf 25840603766799) (lf 622659) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 900814488574951468) (lf 3691421747) (lf 3691421747)) (node (lf 48933972254741) (lf 78074720927756) (lf 48933972254741) (lf 48933972254741)) (lf 16577880243)) (node (node (lf 954862087049461892) (lf 864770298393133072) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543157) (lf 1008906378532192310) (lf 4362543157) (lf 4362543157)) (node (lf 123159866671304) (lf 7231871356900223533078) (lf 123159866671304) (lf 123159866671304)) (lf 3162391)) (node (node (lf 319523) (lf 1080973869248479256) (lf 319523) (lf 319523)) (node (lf 581699) (lf 738675560435449868) (lf 581699) (lf 581699)) (node (lf 942147) (lf 130857722298476) (lf 942147) (lf 942147)) (lf 3457357))) (node (node (node (lf 7305658333200028598407) (lf 878288799225069596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 95119165653132) (lf 8264952079822667284510) (lf 95119165653132) (lf 95119165653132)) (node (lf 5167996941) (lf 1153040262265569368) (lf 5167996941) (lf 5167996941)) (lf 132507057823917)) (node (node (lf 96217938911367) (lf 702640708586242064) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593222676) (lf 7896026214343152943150) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 134704470204565) (lf 675618012652552206) (lf 134704470204565) (lf 134704470204565)) (lf 135805189939383)) (node (node (lf 118209782210711) (lf 131951059927056) (lf 118209782210711) (lf 118209782210711)) (node (lf 417835) (lf 12885524544) (lf 417835) (lf 417835)) (node (lf 999920077649821850) (lf 130852890460196) (lf 999920077649821850) (lf 999920077649821850)) (lf 3522847)) (node (node (lf 810742502000967812) (lf 6715326497336932417564) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111478853765) (lf 747682760227078164) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852597349) (lf 1044925280483147812) (lf 7852597349) (lf 7852597349)) (lf 3359067))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 8264852999531353325596) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 747682760361295894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564549) (lf 8560262117887677497380) (lf 7852564549) (lf 7852564549))) (node (node (lf 79791760533807327459983364) (lf 10940022812) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1433647) (lf 819741998700740638) (lf 1433647) (lf 1433647)) (node (lf 7315496973) (lf 639585917098639368) (lf 7315496973) (lf 7315496973)) (lf 7584211051)) (node (node (lf 1187857) (lf 900799095143333904) (lf 1187857) (lf 1187857)) (node (lf 134702322573477) (lf 7896071250339426730030) (lf 134702322573477) (lf 134702322573477)) (node (lf 1761367) (lf 135249460641806) (lf 1761367) (lf 1761367)) (lf 135805122822326)) (node (node (lf 963870385950048390) (lf 85767007469592) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1466539) (lf 117660629778496) (lf 1466539) (lf 1466539)) (node (lf 6241820749) (lf 101166210285606) (lf 6241820749) (lf 6241820749)) (lf 3309863))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 3288653833) (lf 8264952078723155656732) (lf 3288653833) (lf 3288653833)) (node (lf 1646665) (lf 15570526312) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1153022668266995760) (lf 7986815079) (lf 7986815079))) (node (node (lf 11476787339) (lf 13087637548) (lf 11476787339) (lf 11476787339)) (node (lf 855780147877691534) (lf 1008893184392658974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 6510190665) (lf 6125057697579801018376) (lf 6510190665) (lf 6510190665)) (lf 62129856946225)) (node (node (lf 9731948680) (lf 7084261372214724771856) (lf 9731948680) (lf 9731948680)) (node (lf 65424633159703) (lf 864790089602433076) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061571270) (lf 90169885884436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 70926084087873)) (node (node (lf 237595) (lf 963864884028997656) (lf 237595) (lf 237595)) (node (lf 4228309023) (lf 15033172044) (lf 4228309023) (lf 4228309023)) (node (lf 15101321431) (lf 107764488110136) (lf 15101321431) (lf 15101321431)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3359103) (lf 13221568645) (lf 13221568645)) (node (lf 10920940896786848202788) (lf 1008892084881031196) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 57729259970569) (lf 882796796832153638) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 9445705844422462865464) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 86321394720901) (lf 109964249628744) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362477613) (lf 6715425585324827770924) (lf 4362477613) (lf 4362477613)) (node (lf 102158438002440724053245970) (lf 1152996279987863560) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 132507124990184)) (node (node (lf 46732801187861) (lf 8264925050528321617936) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361651925158) (lf 864791189114060854) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12691760790363645214744) (lf 91269531746326) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3178761)) (node (node (lf 1302559) (lf 100060658843672) (lf 1302559) (lf 1302559)) (node (lf 11806492703664705601592) (lf 747682759421771784) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1153045214564942040) (lf 135253218738246) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195205))) (node (node (node (lf 4765048839) (lf 107214463729688) (lf 4765048839) (lf 4765048839)) (node (lf 59926403915789) (lf 7895981169550786134046) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 1044936279022436408) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16040943787)) (node (node (lf 87420906365067) (lf 1080981565829988387) (lf 87420906365067) (lf 87420906365067)) (node (lf 12148170899) (lf 116559775957036) (lf 12148170899) (lf 12148170899)) (node (lf 102762974708232082422267924) (lf 101164465455116) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 16443662549)) (node (node (lf 30238650343447) (lf 7822320286348798918672) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565532897460) (lf 8855401025763917086774) (lf 105565532897460) (lf 105565532897460)) (node (lf 12765570287955020955674) (lf 9076770944255903072278) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3375389)) (node (node (lf 1400995) (lf 131948912148504) (lf 1400995) (lf 1400995)) (node (lf 1663171) (lf 891797947766325260) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 135256305746036) (lf 1876163) (lf 1876163)) (lf 3293523)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 6641602571436743295004) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664485213765386246) (lf 1107970730551590934) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16443580645) (lf 1044926379994775590) (lf 16443580645) (lf 16443580645))) (node (node (lf 900799099506311300) (lf 878297595452440606) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049810447) (lf 8855256897381701435422) (lf 61026049810447) (lf 61026049810447)) (node (lf 13624729743) (lf 6789077433839769534472) (lf 13624729743) (lf 13624729743)) (lf 7449927727)) (node (node (lf 26939175854089) (lf 9663873040) (lf 26939175854089) (lf 26939175854089)) (node (lf 134702591025301) (lf 954858784151928878) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426780905495) (lf 8560027918612425900046) (lf 65426780905495) (lf 65426780905495)) (lf 17181868268)) (node (node (lf 48929945346069) (lf 1080949679992307736) (lf 48929945346069) (lf 48929945346069)) (node (lf 4362575925) (lf 954873077803089992) (lf 4362575925) (lf 4362575925)) (node (lf 1843421) (lf 135251071254566) (lf 1843421) (lf 1843421)) (lf 3375405))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1409359877) (lf 1409359877)) (node (lf 7046750217) (lf 819740899189112860) (lf 7046750217) (lf 7046750217)) (node (lf 40136939708425) (lf 747687708499165220) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 1108004263508508720) (lf 7986798663) (lf 7986798663))) (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 116558836432926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510190609) (lf 8707601867903835865096) (lf 6510190609) (lf 6510190609)) (lf 7584194665)) (node (node (lf 5570224147) (lf 86871082516496) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957927) (lf 109963242962996) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 118757188632596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 141303352131776)) (node (node (lf 1269907) (lf 864786790262095896) (lf 1269907) (lf 1269907)) (node (lf 516127) (lf 8855446078252865290324) (lf 516127) (lf 516127)) (node (lf 14967038111) (lf 129754720993336) (lf 14967038111) (lf 14967038111)) (lf 3391803))) (node (node (node (lf 11074183301) (lf 3473791) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 8855392004271011168284) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125765) (lf 1062940781927301158) (lf 119310502125765) (lf 119310502125765)) (node (lf 132506789404873) (lf 8560262135479863541828) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6346382602072256233604) (lf 13423370312) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 98967589650476) (lf 62126769446957) (lf 62126769446957)) (node (lf 16309215443) (lf 7969876220142187741192) (lf 16309215443) (lf 16309215443)) (lf 7986913395)) (node (node (lf 99516339626117) (lf 7822230214356251344912) (lf 99516339626117) (lf 99516339626117)) (node (lf 9076653868811560468630) (lf 900819986133090358) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 108861718052886) (lf 123709622509769) (lf 123709622509769)) (lf 3195149)) (node (node (lf 105014031999119) (lf 12214255640) (lf 105014031999119) (lf 105014031999119)) (node (lf 141300197744825) (lf 972862740790706184) (lf 141300197744825) (lf 141300197744825)) (node (lf 843877) (lf 130856380121176) (lf 843877) (lf 843877)) (lf 3211591))) (node (node (node (lf 13355786375) (lf 116561319460888) (lf 13355786375) (lf 13355786375)) (node (lf 90673421238059478307651596) (lf 7084333437505344225310) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 972885282054144068) (lf 1663051) (lf 1663051)) (lf 62129722466349)) (node (node (lf 96216999387271) (lf 14362894422) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308920467) (lf 123156845821996) (lf 16308920467) (lf 16308920467)) (node (lf 119311307530389) (lf 129751768203276) (lf 119311307530389) (lf 119311307530389)) (lf 16443547829)) (node (node (lf 47832447049751) (lf 963849490866470928) (lf 47832447049751) (lf 47832447049751)) (node (lf 12886417588) (lf 131953610063926) (lf 12886417588) (lf 12886417588)) (node (lf 1810587) (lf 11006246948) (lf 1810587) (lf 1810587)) (lf 3490077)) (node (node (lf 3020201989) (lf 1080980466318344216) (lf 3020201989) (lf 3020201989)) (node (lf 55531042086981) (lf 1071941932861472780) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892547) (lf 7231871364596804927524) (lf 1892547) (lf 1892547)) (lf 3539285)))) (node (node (node (node (lf 1138823) (lf 3228003) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 8855211860285916020764) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14430052551) (lf 1269808) (lf 14430052551) (lf 14430052551)) (node (lf 15906676933) (lf 9445561719338782097446) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960827576452) (lf 1080971123556745246) (lf 109960827576452) (lf 109960827576452)) (node (lf 91277957943850287122169870) (lf 7896071241543333707806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040648847) (lf 101164197019656) (lf 16040648847) (lf 16040648847)) (lf 16175194343)) (node (node (lf 1140957193) (lf 7084252365015470014480) (lf 1140957193) (lf 1140957193)) (node (lf 1098979476296319124) (lf 8265105211006091182126) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441748167) (lf 972855590743572494) (lf 119311441748167) (lf 119311441748167)) (lf 8658018415)) (node (node (lf 48929945329673) (lf 900806791724777496) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074909) (lf 116561655005256) (lf 4094074909) (lf 4094074909)) (node (lf 1810589) (lf 13288128560) (lf 1810589) (lf 1810589)) (lf 3408175))) (node (node (node (lf 2483134469) (lf 3228023) (lf 2483134469) (lf 2483134469)) (node (lf 3825508361) (lf 864776895462899740) (lf 3825508361) (lf 3825508361)) (node (lf 57730333745223) (lf 891802896575283236) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257863) (lf 1153052355081388080) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143965709) (lf 12215148598) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189365777) (lf 123155906297886) (lf 26941189365777) (lf 26941189365777)) (node (lf 7583899665) (lf 7969741112153366380552) (lf 7583899665) (lf 7583899665)) (lf 7584161841)) (node (node (lf 12013723795) (lf 774698305845559312) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 12080218164) (lf 101717107859607) (lf 101717107859607)) (node (lf 48934106603545) (lf 6789140490831622602772) (lf 48934106603545) (lf 48934106603545)) (lf 3219847)) (node (node (lf 10478164980977407000588) (lf 1080959575597105176) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12819292335) (lf 123159664394326) (lf 12819292335) (lf 12819292335)) (node (lf 6510321753) (lf 108864805060676) (lf 6510321753) (lf 6510321753)) (lf 3375425))) (node (node (node (lf 1543577607) (lf 702640711203520528) (lf 1543577607) (lf 1543577607)) (node (lf 11745452171) (lf 117658213859356) (lf 11745452171) (lf 11745452171)) (node (lf 119310502125705) (lf 118757658394672) (lf 119310502125705) (lf 119310502125705)) (node (lf 128108541542600) (lf 9445840970003470270552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 774704907278172292) (lf 117660831105100) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7583703057) (lf 8265006130714777223212) (lf 7583703057) (lf 7583703057)) (node (lf 1744981) (lf 8560262102494514708488) (lf 1744981) (lf 1744981)) (lf 16577896691)) (node (node (lf 810733704834072708) (lf 8855256889685120040976) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4362543159) (lf 8855337975369133785142) (lf 4362543159) (lf 4362543159)) (node (lf 123159866687700) (lf 7231862349700968775702) (lf 123159866687700) (lf 123159866687700)) (lf 3244303)) (node (node (lf 999903581552459918) (lf 1080969471201902616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17181450430) (lf 1153006725885853704) (lf 17181450430) (lf 17181450430)) (node (lf 843811) (lf 130857453863016) (lf 843811) (lf 843811)) (lf 3342663))) (node (node (node (lf 11208417415) (lf 548888) (lf 11208417415) (lf 11208417415)) (node (lf 130303739125925) (lf 95668115193886) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 1107993270875504708) (lf 1663115) (lf 1663115)) (lf 132507057873069)) (node (node (lf 11745239183) (lf 16107462768) (lf 11745239183) (lf 11745239183)) (node (lf 93089501971846011145191444) (lf 98967723868206) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 119311307415701) (lf 7231952416195958210572) (lf 119311307415701) (lf 119311307415701)) (lf 7986667575)) (node (node (lf 118209782145171) (lf 8855401004873196158992) (lf 118209782145171) (lf 118209782145171)) (node (lf 499739) (lf 954868679756578880) (lf 499739) (lf 499739)) (node (lf 1728715) (lf 118758262374436) (lf 1728715) (lf 1728715)) (lf 3440927)) (node (node (lf 88255274414894044026257412) (lf 15033171992) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 97926681079912863791333380) (lf 882790748645785614) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 9445480653445977653284) (lf 1990851) (lf 1990851)) (lf 3539287)))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 1204363) (lf 1204363)) (node (lf 3825524773) (lf 8264925057125391384604) (lf 3825524773) (lf 3825524773)) (node (lf 118210990497927) (lf 13288128539) (lf 118210990497927) (lf 118210990497927)) (node (lf 15369543845) (lf 972878680487821360) (lf 15369543845) (lf 15369543845))) (node (node (lf 5033287691) (lf 94568939356204) (lf 5033287691) (lf 5033287691)) (node (lf 131403384971407) (lf 900806791993557022) (lf 131403384971407) (lf 131403384971407)) (node (lf 130855441318030) (lf 127552476479496) (lf 130855441318030) (lf 130855441318030)) (lf 16040911023)) (node (node (lf 79724190736521) (lf 85771570872336) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 123156980039726) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 8707691943194918322190) (lf 135804250415303) (lf 135804250415303)) (lf 2105473)) (node (node (lf 10330573011789929414664) (lf 783720896249823256) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362592303) (lf 1008922871206674508) (lf 4362592303) (lf 4362592303)) (node (lf 6510338079) (lf 15972810800) (lf 6510338079) (lf 6510338079)) (lf 3375413))) (node (node (node (lf 4630814725) (lf 3449251) (lf 4630814725) (lf 4630814725)) (node (lf 7046897713) (lf 900805692481929244) (lf 7046897713) (lf 7046897713)) (node (lf 7047028805) (lf 1107975678689460260) (lf 7047028805) (lf 7047028805)) (node (lf 16040911015) (lf 8707746009480191049784) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 12886237248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703087) (lf 7895990184446622285868) (lf 7583703087) (lf 7583703087)) (node (lf 1513271053890682896) (lf 828737101985349640) (lf 1513271053890682896) (lf 1513271053890682896)) (lf 141303419363561)) (node (node (lf 46731190509587) (lf 7084333429808762830864) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015642742935) (lf 8855401024664405458996) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287332425) (lf 1153002877057630228) (lf 53332287332425) (lf 53332287332425)) (lf 3449251)) (node (node (lf 990878240020267148) (lf 963869282075574296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 698139315229851656) (lf 1581121) (lf 1581121)) (node (lf 141302345490649) (lf 135253084520516) (lf 141302345490649) (lf 141302345490649)) (lf 3506497))) (node (node (node (lf 2617368583) (lf 10939924496) (lf 2617368583) (lf 2617368583)) (node (lf 26941055131685) (lf 6420241643651337650206) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595131529) (lf 135250333057072) (lf 128106595131529) (lf 128106595131529)) (lf 7449960491)) (node (node (lf 25840603750411) (lf 1597516) (lf 25840603750411) (lf 25840603750411)) (node (lf 3557187603) (lf 8265042159511796252716) (lf 3557187603) (lf 3557187603)) (node (lf 64327135043605) (lf 82472767504396) (lf 64327135043605) (lf 64327135043605)) (lf 1108019665060905138)) (node (node (lf 954862087519248516) (lf 8265006115321614434320) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35737953542169) (lf 12214435894) (lf 35737953542169) (lf 35737953542169)) (node (lf 778333) (lf 1062931982679670806) (lf 778333) (lf 778333)) (lf 3375385)) (node (node (lf 352291) (lf 13422362648) (lf 352291) (lf 352291)) (node (lf 614467) (lf 747682759690207244) (lf 614467) (lf 614467)) (node (lf 106994141370981130044981282) (lf 135255768875116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178833))) (node (node (node (lf 1122313) (lf 819740898585133084) (lf 1122313) (lf 1122313)) (node (lf 129753983303844) (lf 8855247890182446678046) (lf 129753983303844) (lf 129753983303844)) (node (lf 59928551710789) (lf 1108016360619688046) (lf 59928551710789) (lf 59928551710789)) (lf 16175177901)) (node (node (lf 10671480967) (lf 774698303697911824) (lf 10671480967) (lf 10671480967)) (node (lf 101716973740197) (lf 8264961095818015064110) (lf 101716973740197) (lf 101716973740197)) (node (lf 9003002018649834406084) (lf 90169483231246) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 135805928259798)) (node (node (lf 118209782145159) (lf 711654505045000216) (lf 118209782145159) (lf 118209782145159)) (node (lf 11584834534455200006170) (lf 8265096213702441074752) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810525) (lf 134151425392676) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 1026919682631049378) (lf 7084261378811794538524) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 125907571875973) (lf 85222083657748) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047258181) (lf 1153011673150652452) (lf 7047258181) (lf 7047258181)) (lf 3391835))))) (node (node (node (node (node (lf 548871) (lf 3375457) (lf 548871) (lf 548871)) (node (lf 3691372583) (lf 8855148809891132719132) (lf 3691372583) (lf 3691372583)) (node (lf 1026937276495052932) (lf 85222217875478) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7852564517) (lf 8781695104366632828964) (lf 7852564517) (lf 7852564517))) (node (node (lf 110510650499207) (lf 10469531676) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941189316623) (lf 7822239229252087496734) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928551661581) (lf 81372987424776) (lf 59928551661581) (lf 59928551661581)) (lf 7584211047)) (node (node (lf 9346855575561) (lf 79169937670160) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573461) (lf 8265006131814288850990) (lf 134702322573461) (lf 134702322573461)) (node (lf 65426915254343) (lf 140747018862606) (lf 65426915254343) (lf 65426915254343)) (lf 17248985325)) (node (node (lf 963870386419851398) (lf 954848888546885656) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1466523) (lf 8855446067257749012544) (lf 1466523) (lf 1466523)) (node (lf 6241820701) (lf 107763280150566) (lf 6241820701) (lf 6241820701)) (lf 3326247))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046832167) (lf 8855247889082935050268) (lf 7046832167) (lf 7046832167)) (node (lf 4899528773) (lf 15838961772) (lf 4899528773) (lf 4899528773)) (node (lf 7047274567) (lf 1153029265336860720) (lf 7047274567) (lf 7047274567))) (node (node (lf 13624270987) (lf 864786796906020910) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 1080950779504328734) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7583932489) (lf 6789140484234552836104) (lf 7583932489) (lf 7583932489)) (lf 70926084202601)) (node (node (lf 9731932296) (lf 7379409277394614468624) (lf 9731932296) (lf 9731932296)) (node (lf 93694038668630720082395158) (lf 8855301945472603127860) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8191327264458147414166) (lf 9932505108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17248952545)) (node (node (lf 253979) (lf 1008900880973791256) (lf 253979) (lf 253979)) (node (lf 516151) (lf 16107044940) (lf 516151) (lf 516151)) (node (lf 1843423) (lf 108863999754296) (lf 1843423) (lf 1843423)) (lf 3408183))) (node (node (node (lf 10000375941) (lf 3383707) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 1080949679992700956) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 891803996086911014) (lf 7047159881) (lf 7047159881)) (node (lf 1908841) (lf 8707908139066776682552) (lf 1908841) (lf 1908841))) (node (node (lf 95117487743109) (lf 1080973874818842696) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288702993) (lf 7379508371979579588652) (lf 3288702993) (lf 3288702993)) (node (lf 14430150867) (lf 7969822176946659196936) (lf 14430150867) (lf 14430150867)) (lf 140753663541484)) (node (node (lf 99516339626131) (lf 8855220860888101011472) (lf 99516339626131) (lf 99516339626131)) (node (lf 9076653869361651925142) (lf 8265006136212335362102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12691792317210438467608) (lf 10066722838) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211529)) (node (node (lf 10551960965571011592206) (lf 963870381587218456) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806492703664705601584) (lf 85221278351368) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 140752589668572) (lf 140750776959046) (lf 140752589668572) (lf 140752589668572)) (lf 3227973))) (node (node (node (lf 9597689991) (lf 5100822552) (lf 9597689991) (lf 9597689991)) (node (lf 90671650296583557193433100) (lf 8264916051025648255006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8560262138234951729288) (lf 1107986671322202139) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1071986469458493610)) (node (node (lf 96216999387275) (lf 14362001443) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308936883) (lf 8855401020266358947884) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726248130400518164) (lf 107761535320076) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16443662517)) (node (node (lf 47830836387863) (lf 8855337954478412857360) (lf 47830836387863) (lf 47830836387863)) (node (lf 105565532897460) (lf 117659958689846) (lf 105565532897460) (lf 105565532897460)) (node (lf 1827037) (lf 8781713111068560949270) (lf 1827037) (lf 1827037)) (lf 3391773)) (node (node (lf 1466531) (lf 622616) (lf 1466531) (lf 1466531)) (node (lf 1728707) (lf 972862741059141644) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 140753998184566) (lf 1876131) (lf 1876131)) (lf 3375445)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 127005875298439) (lf 7084324429206577840156) (lf 127005875298439) (lf 127005875298439)) (node (lf 12027736542807803314182) (lf 11006148635) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638241477) (lf 1153012772662280230) (lf 15638241477) (lf 15638241477))) (node (node (lf 900799099506311300) (lf 864780749256523806) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 61026049777679) (lf 100066161770526) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040681615) (lf 90169080578056) (lf 16040681615) (lf 16040681615)) (lf 13503521126143666995246)) (node (node (lf 1140973577) (lf 5829873768000938803216) (lf 1140973577) (lf 1140973577)) (node (lf 134702322458773) (lf 11677564974) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038939215151174) (lf 9445480641351349747726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 17181868252)) (node (node (lf 48929945346057) (lf 10469212184) (lf 48929945346057) (lf 48929945346057)) (node (lf 4362575917) (lf 1080973869248512072) (lf 4362575917) (lf 4362575917)) (node (lf 15101304989) (lf 140748629475366) (lf 15101304989) (lf 15101304989)) (lf 3391789))) (node (node (node (lf 2483101701) (lf 3195253) (lf 2483101701) (lf 2483101701)) (node (lf 3825606693) (lf 7896026204447548293148) (lf 3825606693) (lf 3825606693)) (node (lf 5973286983) (lf 90170355744804) (lf 5973286983) (lf 5973286983)) (node (lf 6912794663) (lf 1153040260453302320) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 98961147322420) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 8855401012569777553438) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 7583932433) (lf 9445471630853560107016) (lf 7583932433) (lf 7583932433)) (lf 62129722695729)) (node (node (lf 10134659219) (lf 6420241635954756255760) (lf 10134659219) (lf 10134659219)) (node (lf 135802102669491) (lf 954862082686812212) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798001593970114710) (lf 129752305074196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 1269899) (lf 95662612267032) (lf 1269899) (lf 1269899)) (node (lf 12953575607) (lf 123159530176596) (lf 12953575607) (lf 12953575607)) (node (lf 1826975) (lf 130854232637496) (lf 1826975) (lf 1826975)) (lf 3473723))) (node (node (node (lf 13221666949) (lf 3506559) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 116558702215196) (lf 11745468587) (lf 11745468587)) (node (lf 128106595147973) (lf 101165472088112) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789388489) (lf 8781623064364780814404) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 702640716170477700) (lf 116559171977292) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 62125695672337) (lf 7896026213243641315372) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 8560172030501967134728) (lf 14430134419) (lf 14430134419)) (lf 7852679219)) (node (node (lf 117108525670533) (lf 98965710602256) (lf 117108525670533) (lf 117108525670533)) (node (lf 1515577) (lf 7822320307239519846454) (lf 1515577) (lf 1515577)) (node (lf 123709622493385) (lf 118757322850326) (lf 123709622493385) (lf 123709622493385)) (lf 3244301)) (node (node (lf 855771350710796430) (lf 105558217064472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953567416) (lf 1044920334828765192) (lf 12953567416) (lf 12953567416)) (node (lf 942181) (lf 135254426697816) (lf 942181) (lf 942181)) (lf 3227975))) (node (node (node (lf 10134610055) (lf 117653515821080) (lf 10134610055) (lf 10134610055)) (node (lf 90673421238057828838834188) (lf 783713201681711134) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7181279307) (lf 1044942876092203076) (lf 7181279307) (lf 7181279307)) (lf 59930162339885)) (node (node (lf 9731956871) (lf 15033720928) (lf 9731956871) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 131952938975276) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 117112149942421) (lf 135249326424076) (lf 117112149942421) (lf 117112149942421)) (lf 16443416757)) (node (node (lf 84023517546404981246148614) (lf 1080943082922934288) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516157) (lf 900825483691229248) (lf 516157) (lf 516157)) (node (lf 1827027) (lf 101166076067876) (lf 1827027) (lf 1827027)) (lf 3522845)) (node (node (lf 6778429477) (lf 14227767320) (lf 6778429477) (lf 6778429477)) (node (lf 46734412128261) (lf 1107970729880502284) (lf 46734412128261) (lf 46734412128261)) (node (lf 1892515) (lf 7969741127546529169444) (lf 1892515) (lf 1892515)) (lf 3408215)))) (node (node (node (node (lf 1204359) (lf 3309923) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 94568469331996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503794375) (lf 12349300792) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 8560262118987189125158) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 10940039198) (lf 1138699) (lf 1138699)) (node (lf 91277957943849737030778894) (lf 8265006123018195828766) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16040845455) (lf 107761266884616) (lf 16040845455) (lf 16040845455)) (lf 132507192058031)) (node (node (lf 3288473613) (lf 7379400270195359711248) (lf 3288473613) (lf 3288473613)) (node (lf 1098977826827436180) (lf 8855401021365870575662) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311441748119) (lf 1044913185855242254) (lf 119311441748119) (lf 119311441748119)) (lf 1720445434319323198)) (node (node (lf 48932092846101) (lf 86866519113752) (lf 48932092846101) (lf 48932092846101)) (node (lf 4094009373) (lf 117661166649416) (lf 4094009373) (lf 4094009373)) (node (lf 1826911) (lf 14496235568) (lf 1826911) (lf 1826911)) (lf 3457327))) (node (node (node (lf 4630618117) (lf 3252619) (lf 4630618117) (lf 4630618117)) (node (lf 7046897701) (lf 8265006121918684200988) (lf 7046897701) (lf 7046897701)) (node (lf 48933166964745) (lf 1044925283906158628) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257831) (lf 1153056753127964720) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217707533) (lf 12214362166) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688749) (lf 131951999451166) (lf 62125695688749) (lf 62125695688749)) (node (lf 7584096273) (lf 8560036922513145774088) (lf 7584096273) (lf 7584096273)) (lf 111225898279995991999184944)) (node (node (lf 14161207443) (lf 7822194185559232315408) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 8265096207105371308084) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348809) (lf 882786895388868628) (lf 53332287348809) (lf 53332287348809)) (lf 3227907)) (node (node (lf 10478164998020038606868) (lf 11677319192) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12819292319) (lf 131955757547606) (lf 12819292319) (lf 12819292319)) (node (lf 8657838173) (lf 118760409858116) (lf 8657838173) (lf 8657838173)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 864780748316999696) (lf 2617319431) (lf 2617319431)) (node (lf 15772016811) (lf 8855446047466539712540) (lf 15772016811) (lf 15772016811)) (node (lf 128106595147913) (lf 127553751547952) (lf 128106595147913) (lf 128106595147913)) (node (lf 131957033582792) (lf 8781713156148537688168) (lf 131957033582792) (lf 131957033582792))) (node (node (lf 774704907479523460) (lf 123151745384515) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 62126769446929) (lf 8855301941074556616748) (lf 62126769446929) (lf 62126769446929)) (node (lf 46734814781461) (lf 8707836055084459556872) (lf 46734814781461) (lf 46734814781461)) (lf 16443662547)) (node (node (lf 954848892909928580) (lf 100065222246416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35737953558553) (lf 109963377180726) (lf 35737953558553) (lf 35737953558553)) (node (lf 119311374647496) (lf 7305649325995941199894) (lf 119311374647496) (lf 119311374647496)) (lf 3326223)) (node (node (lf 8191210140077751713934) (lf 12885426200) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17181450424) (lf 698140415009931276) (lf 17181450424) (lf 17181450424)) (node (lf 942187) (lf 135255500439656) (lf 942187) (lf 942187)) (lf 3375437))) (node (node (node (lf 13355901063) (lf 1597464) (lf 13355901063) (lf 13355901063)) (node (lf 130303739125901) (lf 7084360459103108497438) (lf 130303739125901) (lf 130303739125901)) (node (lf 5167996997) (lf 1153029267149291588) (lf 5167996997) (lf 5167996997)) (lf 15906726061)) (node (node (lf 96217938911371) (lf 16107044931) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593337380) (lf 7084369475098456277038) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704738771093) (lf 8707691942095406694412) (lf 134704738771093) (lf 134704738771093)) (lf 13798700558169410289718)) (node (node (lf 100615985488007) (lf 117657408552976) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 1008911876090331200) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 127554355527716) (lf 1728667) (lf 1728667)) (lf 3473695)) (node (node (lf 99517413499013) (lf 16107044888) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115941660810297348) (lf 1044920335231418382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8929278100447367282850) (lf 828752495148138532) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3178841)))) (node (node (node (node (lf 1335435) (lf 3309929) (lf 1335435) (lf 1335435)) (node (lf 2617548809) (lf 8855220867485170778140) (lf 2617548809) (lf 2617548809)) (node (lf 15503909063) (lf 13288824902) (lf 15503909063) (lf 15503909063)) (node (lf 9003074085041038983332) (lf 1044936275599491120) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9597722763) (lf 107213927055404) (lf 9597722763) (lf 9597722763)) (node (lf 105015105872015) (lf 7896107270340352737310) (lf 105015105872015) (lf 105015105872015)) (node (lf 130856783528078) (lf 129751499767816) (lf 130856783528078) (lf 130856783528078)) (lf 1080995317913796782)) (node (node (lf 79724123619464) (lf 6346391609265000529936) (lf 79724123619464) (lf 79724123619464)) (node (lf 65424767508503) (lf 131953073193006) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441649815) (lf 9445561706144642564110) (lf 119311441649815) (lf 119311441649815)) (lf 8657969249)) (node (node (lf 10330573028832560988180) (lf 810742494416699416) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 4362592287) (lf 1080980466318344268) (lf 4362592287) (lf 4362592287)) (node (lf 778327) (lf 16375513136) (lf 778327) (lf 778327)) (lf 3391797))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 7046832137) (lf 8855337961075482624028) (lf 7046832137) (lf 7046832137)) (node (lf 4899512329) (lf 1153011674963247140) (lf 4899512329) (lf 4899512329)) (node (lf 16577781959) (lf 8707755016679445807160) (lf 16577781959) (lf 16577781959))) (node (node (lf 86321394720907) (lf 12885450816) (lf 86321394720907) (lf 86321394720907)) (node (lf 35737416622097) (lf 8264925065921484406828) (lf 35737416622097) (lf 35737416622097)) (node (lf 12396716473472743178256) (lf 972852292208689160) (lf 12396716473472743178256) (lf 12396716473472743178256)) (lf 141303419347177)) (node (node (lf 29139004497941) (lf 7379481334988652527632) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802505322647) (lf 117659824472116) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332377) (lf 8707836061681529323540) (lf 53332287332377) (lf 53332287332377)) (lf 3482023)) (node (node (lf 120956816408724) (lf 1008905279020367896) (lf 120956816408724) (lf 120956816408724)) (node (lf 70922862534705) (lf 698140414741495816) (lf 70922862534705) (lf 70922862534705)) (node (lf 141302345474265) (lf 140750642741316) (lf 141302345474265) (lf 141302345474265)) (lf 3522881))) (node (node (node (lf 4764852231) (lf 13087408144) (lf 4764852231) (lf 4764852231)) (node (lf 26941055082509) (lf 7084324430306089467934) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906121) (lf 140747891277872) (lf 128107668906121) (lf 128107668906121)) (lf 16040960235)) (node (node (lf 9961448974183116652550) (lf 14228414548) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 7717953587) (lf 109962706092076) (lf 7717953587) (lf 7717953587)) (node (lf 102762974726248130400632900) (lf 90169349013516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007157)) (node (node (lf 1237015) (lf 8855301925681393827856) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 8265096208204882935862) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 1153003976569258006) (lf 761939) (lf 761939)) (lf 3408153)) (node (node (lf 417827) (lf 116553870311448) (lf 417827) (lf 417827)) (node (lf 680003) (lf 85221546786828) (lf 680003) (lf 680003)) (node (lf 1892581) (lf 140753327095916) (lf 1892581) (lf 1892581)) (lf 3211601))) (node (node (node (lf 1677860873) (lf 864776894858919964) (lf 1677860873) (lf 1677860873)) (node (lf 129753983303820) (lf 98966650126366) (lf 129753983303820) (lf 129753983303820)) (node (lf 42336231399437) (lf 76974940848136) (lf 42336231399437) (lf 42336231399437)) (lf 15906676909)) (node (node (lf 11745222791) (lf 810727101253746704) (lf 11745222791) (lf 11745222791)) (node (lf 101716973740181) (lf 8855256906177794457646) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117540287063797563540) (lf 9529851918) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 135805928259766)) (node (node (lf 819742003734659206) (lf 774704900767711256) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564851) (lf 8855392024062220468288) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 135250937036836) (lf 6510321749) (lf 6510321749)) (lf 3195173)) (node (node (lf 1026915284114751620) (lf 7379409283991684235292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1026937276696404162) (lf 1044920335634071572) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852630117) (lf 8560118002699601379364) (lf 7852630117) (lf 7852630117)) (lf 3440987))))))
set_option maxRecDepth 524288 in
private def p27924 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x197c72c4eab83c60d047554fa783c608640e74fa58aea14ba19bc1e3066e19041094f6983c63da23f4c8430fd13d6e1ec85fd1eb53e8e74083c09f3f0f6c7cf44f98a361bf2277c4f909dd0fde1ec83f69e3f01d40f183411e3d3e86313840e9d27078c7494f9f8a121042749c3351d253e76051857a9ed319047b44f9b89da15ea411c4930af5148e1f180770a46108a3c1c53d13dd1286143862f03b60f6c2508823104e20dc3d987cf0f061d5c209820902da038a250c65b0d4a1a3a24ec49d0ae212823a8c83f0ea13e6641b88229f2f01040484f9581ea024a3d5c8470f560df23fbc6d50df91f2e305865f0d721a022e6c5cd081d10361ed840c8a8b1f2c41f87f70a893e4e0f18e929f2313dc2ad4f8f8c1a1af477547038c661c0a202c3e108093e362078f8b81be1d543e741bd8b2606f27c4c6330ca53e1e2ba85710a493e1631b8f6d88ba3db27c1c03b09b604ac1fb816f0f861d6e41f875a9f030ce40c24f7f87c2012c20145218a420ce40c14f7d899e14a27bdc5ed0bde009a28ec3e30c66114c28e4f798c561a3a7bbc62b081d3dd62c68ed89ee71b641c54f7183c6085a7b7c635089e3db630786549ed7197c3404f69866e085a7b3c0f502493d963b387729de7095c1c547c59de61f127b1c6371d793d861ed862d0a0e10427afce950f993a1e31c8e870a3717c434f45178a36145c2bd4eed87b2181426c83f68a5b0f8c2288eec8a5714ac2b7852c9ebb131c2944f5b89b60fda7acc55b082a1552730c3e11cc11436316850d08210d2e034809086930d241bf834a9eaf00fc08e87049eab183432a4755906e1d527a9c00f001605fa7a8c00b03013d3e22f80929e9b069c2cd83ad0e2e39940e44f4b8b5610542924f498b1616942e14e9380f23a4a7a3c5a70b8d061e01f808b002a03420c1c187002e060a7a2c35b1e793d0e7a18f451aee08d46d54f45847209046b74f43993a325411b8c8e9e83078402481fa9e7f0e7c2ce8eca9e7b270c1b08b289a47348c6968da90316353a691cf3d1a5206446914f3d832e06346a44f3b825e055279cc58b0a9e170a79bc58d0e4e171a3c8c82b0f213cd62508499014e040a277c4ef0af53cce04f80cc9e6303e40134219876e0ee410c4f2f825e0602796c5df1ce3178434f4a459ce20a5205bc0b714893cae18381549e5304bc0ad4f2782a20c52792c09f02053c8e2d5857a8e0b027c06847018e0217ac3824f1382923c4a790c1e31e3f190410c4f1d87623a6a78dc5670ad612622e5c3e10b16101a2e4c5cb0ace172278cc32b1e2f212c3d4c83d0f513c561f08619080e164c27d81be9e27164c0df4f1184fa0a0c12880ce83ab0ee40ea4f0f8b52170a786c09f019d3c2e0d781a9019d3c2626486dc905f21044174f0783ca09440134f0587620f3a781c0190bed3c06317840f87b6103a77fc3db00ca104277ec2e307153bee0f1863d0bed3be609b851709a53bde2d3849a9deb18f403582149de721043a34ef19dce1f72777c24f05491fae41e87ea9ddb01142024eeb8c62194a774c8090b750fd61ec83f488170f6c2054ee7907e1f2a772cee51dce362c10d8d769dcf08cc1138d6a9dcb35b46cc82211b053b8e0338ee180da126a76fc07909353b760f1863d0bee006c10b4edb87b217f421e83f49db3169c2e14ed78dae15ea76ac24f014a040a769c1170222336a768c6ef0e1d035e097815681a7034c00680d69d973b2c2dd4ecf834e0e940b281c89d9b1bac37285f69d970f1c764c80d101e1ef20e9c1ab03a53b1e2898ec58e7a1dd20aec70f0e221b5430985f682b30564007815c812b0784021861b06160802049c0950016024a39ac04f08011cce00487350e653b0e42288069d83068c4058761907a1d8275fc60f07fd3af60f18335042d3aee27b85548a3b14742114eb98c1a194a175c2eb07153ade17183449d6b0f840f08051004d3ace30a83fe9d6318542034eaf8c3a014420147c9900a1f223bfc8410efd1c0e36a87029d4304c41c540ab835e02aa3fcc8250ff11dc675087709d5b1a0c1554eab8c82085a754c1e304313a9e09a817e9d4b04bc0bf41c18b1e0702751c10105553a8642388069d3f053c0a480269d3b040474dc24f055507562d781ab0202075274cc1e30c86086274bc7c70e9f20dc3a74e9183520702003c007000218041fa8e910ce1208641b88209d2b21043e24e938c86085a748c821106e1f1a3f9c76710111e3e421878e8fe3203c3f9473d8e7a1fc2747c1a90b2a0702746c2d7058224fa745c24f054d3a2631986508cb3177c37f46578cae177c32c4e878c721bfa414c07f19251cfe39f8828855f0d341c282ae9d0b07940f3838a9d07093c13f4e818f6e1d9e42187669cff0d9c6c8479f90861e7a73ec3e507ce15ea73dc4c10a2539e617e8e729cef0b5c1e34e7585c639ce127838a95f30e741cd8af89cc3186420248139cc20f223dfc85107861d0e3a187be8e631cc440985dc9ce31c64426879790561e5a3c9c8470f2539be09780269cdb06ac0ea4e6b898e1402734c7b51ccf211c3b84e65909e1de64078778908b211c4224e63878e398642288470f691d061ce8391034a0acc1e380b30f7a06e41e5c7410ed906fe0d481be87930f2c1b783c89cbf06942c18391036d39760d3859d073e072272dc35707360f2272cc4730931) (q (ReplayFast.packedGroup 6 0x3dc418d8215050a14c42048425000635fc31f8fc71a8606444f940038b7216cc2da805f0c5a3d8428387cd0f9e1f4474a87551f321fec07180df0dee000c04e85d70b9e1b441d683f50f5a12ac4248f790e311896312805d1ae211746bb46258a6204a402f84090e0601ac02e84250c8e189c230840f008a1f3c77387e1103218943ad810501151d6e3818fad00ba109431385f90812110425e85b91af235fc6c08507176e1aec24e475188121272312cd6d047a35ba220c6b51ad904a60948fe31ae505be0508258825304a46ab8d72825335cc6b686b502221c0c02e842508a204a425e87e1103a08f46b885fd0c9618946b78fad1afd04a6228864300d63e4c10a83b506360f8c35a811103c635c409486991f5d04a62fe8285084a3f0c6bd82ab007e188c12a864b004e206c40c81291d2a1d443ad84411a4a210c6a1805b01be000c1fb853f02dd3f8e02e84551ae905be299816e9f8710946b984511af635c466f86a9132b26542418ef09aaf017422b8d76902b0ecc1ea470399fa35ac7bb8d5700ba10947e1845f08ba35b46b88d7500be3afc3ea87870c5e0a1c0ed831b0f9e1d5440a80df00061f3474a8eed0e06350a7f0c6b30d5635ec6be8d788e070c943814fc39ada089c6bb4815902a038a74bc601013200dc13180bd1d2e0fd27d7c9f70a722eda6abc05d1aae3b9240ac1c5102a076a6bec6310c161ae432947039afe1c0c6be4edb9db63bc67e584ba89733afc77884b89eb7136c1044dfb8c16194a6f6c4ab12f5355e22b8d729aab39d41b545479ec2141c2a34d0d8ece397a5a8c5fb0c9517e62fc86ad0c952a7e18684fc8ff334946b781971ae901763fc805c9507052c09c4995806e37ea02eccfd1ad62a7c7d7805d1a863afc3ea87870c5e017c4ca8fbf15060c6c5a84d098c0a0fda4cac9d9132a05b45a8c1db050e35b254fcee51f8a35ca541ca83153e05945a84a8382d2059c54149959f7e265241fc75301bd017602e883f1f8a3f04684483f9a1a3d6c03680450121017602e87f980d6024401f812301251cde39b80de80bb20fc3fc8faf1fc2109c6aa805d1f8637b202ec093024604146ab8d6d1eda3dfc3188d7900ba35ea6aacfc11aa93f863fc8d729fbf1a6424e4f77822235b241fc83f0ff301b440184230bbe3ddc02284028a8f1f443fc85469fbb0edc0e74fdb85ca04e27ecc6990cad3f5e35e86509fab18cc3fb4fd383c618f47b880271fa30ba409c4d579ae6109c6b84d559aae109c6aa47378eaa1cda7e7c0370c4e37ec7af84109f9b15c42e14fcb8fc21f1a7e4c5a903a13f1e6b98d750a12350a730c4fb1cc13f1603688029f8712743188f6c9f8301147d34c35986a15ea157c3b5055d20ae4158d6e9f7f16bc0e84fbb9d2a0822685c48307e917362e683f49a13342c2138d089f5f01a41a5800f10193e9e30784029e573cac75f4f838c76108a686cd0d0862342a7bbcd77087a35c27adcd0d087a34227a2c6270d6a103c795cef10979381e35a86ab1c0d37ee2418eda9bd335dc11e8d6c908f18542014843825e2032420c56f0aea126a41fcd77086235ca41ec0bf004d20e62d48e6c906f163c0e1482b905637ec1118df0905708ac11e8de8904b18f410a48178b163d1a40ac31b0305203e40089f4901b06040c28805876e16bc73648038c6a108a400ced90b4e3eba3ffc18d1f05128603a8fba80bb017425047fd83563e9a27cc63909f114361ed850c8f830ef47a243f382623caa0dbc1a5036d072e0d381ca83eb07640fa41b9834a06e20d9c1a5036506d60d281b487e30f641f8420987b20fca0e4c1a70391071e0d381c683b7076c104441187b61042209c3db082511062208f5a8ef71f043bd476f8f821dba3d7c80f0f5d1ece407880c8ec7203c3b147578f661d5a3a5c7b30e951e6e402879a8e77201439d47d3900a1f4a3edc82b0fb51e2641587888eb320ac3ac47a1907a1e823d6c8430f591ce642187388fb3210c3ec47b1908e1ec23d2c8470f490b8641282e08ff7209441c424d906e09323f0c8370fc1131642084c48e9b21043a6472f907e1cba2eec8170bb91f9640a85dc8acb200c2b247e38ffe15923d8c7fb0ac91ebe40085648f5b1ff42b244c58fc613123cdc7e509890df63d8837c8f171ebc1be47398f5a0df2170c79b05c109363c5824c80131ce400447378e6e0022397c72f00111cee39d8008837b06a40de4f4980be3dda780c5491e9108660f182189deb078c77a4ef987ce3be275fc0651e011cd61f087349d670f847594eb187c23ac2755c3e11d7d07060d481c0827306b409c425983ca096210ac1e30429084e0f18212837706a40dd41c38352070a101c1e1040508060f0820083fb07840fe41ff83c207fa108c1e3042110061f08400880f0f84203442387c6108a177c1e705dd134e1f384d283f707840fd41d1835607420ebc1ab03ad073e0d581ce88070f8420143ff87c20ffa31fc0751d55148e31f85229ec701d47b14e9980f23a62757c3e11d5d0d161c2838106893ef601385ed04293eee0f1818301e208427dcc56b093d3ede34c86c49eb700ec7ad4fb581ea048a7d9c04508c13ec62b38faf8ad6126a7bfc6151efd39d61da8e748edb1db41be880f0f61085e03581e31dea18f414d82a1042d3eb60358f688f0f1ecc3c34217842e3eae196838a9f53) (ReplayFast.packedGroup 6 0x43662438ae2a19f433c5714e97890e3a5a86bc1171775435619a8f52a19710fc6394fbd8b3a0dca62cc637042931360f18fbc98730f8c2514beb9872432c5f54c3984be098c61c489d871209fc6268c5917be43546178265113943561c4827f2199434e1f1849aa19b06b40d790d2989b31341c4827f219a43545ee821b044e2f6c7bc8be8a1ab098c44ec4851139434e0ff81e10bca009a44fc39f078922760d681af113a227c01350d198e21174616cc2d043608c45e24c2d985a08945e14c7198e208cc1138c2c98e330dc10d8c4a989b0e2413f90cd035a06bc6268c71004e078410d8c3898e30e2413f8beb07c231c486990d11871434e2f281fea19b06b40d781e3004e17948668beb21a607fc61c50d387c231c4868c25f0906227a866d0cd07c2098444f90cf890a12045f150cd8bca43341318485113d43360ff8bdaa19709845ed4ed18b223b42864c64300f240020fec30b03f9431e05d81b8a18b14f44b44943928614f449f4fdf882a04047ef46638cc615ea861c1e503c60a92860c593014e15ea85fc583207142f67478047211542ee0b98179004d42e62cd81a50b061eb285bc52b0a5e131c2ad50b5898e152c27f50b384aa0aaa858c6790ce617da857c6e70dda17da856c3b70b5a05ec0e950ab8bd6177c37850a99d1e16540df8047080e3c5433c8712a14f160c84d50a5876e05dc0e750a38b06426c850c7f30b751dc62ba85710a510dce0e582718ee216ea135c27106e609aa84fc8451cce0eb483c81cb0d0603642514fa58b563e94251509d898e16ac20a854b1e96149c7a6c6f302be3d3284dc397016606e284cc3b30e59425e07784210939425605680d90245424e260853509c542462ca8710a11716540df4563871e0acc84544778c36080a156c56308ee1382154c2ad07020aa2847c0f50d320aaa846c2b1211709241364ed79dae134a844c71d1e8d41962c69064a0ef163483b50878c82084a842c4cf0271420e0388210a10316347a3507f8492081c149507d9f26127283dc68920f30eb42d18718a00f184c8038680a0ef1cac388451b8bd6146a83ac58f1db141ce12e82f4a0e316343958f469d5b0364756506f80ea0842836c61703f91e663bc87988b8b162c2e242f7859207ac134837b05ed41ae39483d6a0d307f430d86170e25419e12482b704d93dae3098f6aa0cb1c9c7a3505d88ea4172831c67b0cea17da3f8c3a10e2d144e3f88512a0bf031c82f50618d121c6282fc0c1004d417607480aaa0b70b8c18a44058c2a101282cc7a90ee9413e2c6904ea0af18f4109505580e20aaa829c8450e3141463b787eca09f1c9c82045c98e4e1722826c58f203d412e30b8200a0931c1c13e5047898e149a822c0c91d1d410e20f85f68653081c19450418cfa1c42813c3b9204d40fe1d68717207b39940e5503b9dae1bc281cc13f036d40de18b9035870a09f2819c151037d40c638a8c76a05f0ec41ea502d8b1e06fa815c6f50e2d40a616d87aa8b8b16942e2502781e220e22e2c5490b89409607882aaa04718dc10947f18fe2213a810c61b03f9407e0648e90a03b140480dc4fd009e211a80cc3af06c60f3a80bc04d03f540560af86f3068d404e30881fca0231844807c04303fd3f1622b8fc49cdf01bc737500d9dfa1bc2805c13105dd0a8e03882a2a01316b40e94d0989ba34223fdc0710ff5401e2f886f09ebf00b42218f5ea00b01240ff4ff58c3a3fd27f8c04d1fe1400e2d68e6c8db31b6417750018c3a01446bd4ebd80ea3af27ffc04d0c360c3c100497592ce10544ba450f8fde143a7fec04b08013fee30e8051080d3fe612c838a8ccb199412c4ff78be217843784ff580a2101228cc5190a2a15ea39ac4f50e693fce0288de89cc3013c7304fe38c1e3f8a411c48d10451f863f087489fe318447f7c30904013fb630483f49a1718246854feb85c60d1a7f4c12f03a53f9e31a8fe588a619527f1c44f08053f8632182149faf01ac0484fc788be010c1a54fc38fd61f8a7d6c61b04013e7e2b385289f37184422b86350ca93e2e021806b1bd13de630881fe9e47131c7914f778ade170a7afc4db07ed3d6e284842f08213d263188fd69bd318dc3088d7b9ee208541008e7503fd35de30e82009ae318740ff45458fba14242a24d5780d2022a692c04303f533f62d58524981f16bc0e947a78f4e0caa421c5b10e59209601d8f5a903b190c07a8214901f25dc4bc853312e50a8e151863d1d511fee15188248ff3134436d813889e313c47cd47dd80c63e7a001c00319f91f461c582770eb719840b74703875e0f4231fc03709061732312c5bb0f5a20222e6c4bb0fbe1f7474a8ee70b99175e02f8f4905163e2a220c64104290fa629c89768253095c2fb40e385560e1412a8027027203862b78575093d0176071800501c1000e094805f0e06017400183e91f5a10946ba8d7f08be116c3168d771ae2103c2fe8ee71032110432545cf8ae615e424d45479ebe3d221f4c00300ba35bc6ba845f1bd1027627d8406800704a402f84090e0601ac02e84250a6218941f484610c6e08547b8828506363ddc04e8fad181e35fc7b080030f9e1f8425e8fe11ad9027602e87030252102403585310c4a0fa4230805f084a35bc04e85471afe18fc6a18191101d151e6b785310a8e06443fc88431a850276607806b0c6e))) (q (q (ReplayFast.packedGroup 6 0xfc05747c597a61f2c5e6815f0ae615dc048808b015e04743e2886d08ae117c2938a9f13d2000c10d886b18a91f162bc81ad0ae606bc0f187c48f972f345e980910f96078c5e74bd38af215cc771486d98e221b25e7c45d21a221b662b886d18812f362bc85730c2e07fc13c8ee3015d27a62bb856d09fe15cc0af85271892311c6228bfb0a12136c0c689e897970e240d481af019e034c024827c978b10b42074bbf808e03325ddc1ad035e078c03c80269657011c06a4b0d8b46072a4bac97911871c8c4b04209918608244ba49959cd20f124bac0af00e643a24b6cc570872314a499c0791fc1234e3c887ba9187082408446b988623d12104c2090d7202bc2bc857311862f0476f813c918715e42b98ee0913b305461282271825082635c80af00e2019c878413d827a310411f8c4a827b08941168c56821315e42b9849e817b02bc60a8bd90212044c5f98067178102be057820903c61f2c4618933017a10c421e8c6a817b24cc4618209017a18f410a8285182a2f6408b8683015e078c3e58205113a31ac09e862700be3e3244ec1af035a08240f1889d004e305405e87fb17b2045c241812310b1227660a88c30d6a227410480af03c61f2c05e8d7d17b2045c4ca88d2926730544618209015e078c0d681af07c6009c02182331821234e02189329187227410480af03c61f2c05e8d7d0ff630545ec8389035a06bc63784830b9e0f8c013804304f630dc12f8ae28f8b434c01340bd815e08240f18579035a15cc0d780bd0086234a05ecc15015e08243e280bd03c61f2c1c4838304f643a47f082ab118624cc07a90ce926731bc1198c3291a7009c40ec3e3093102f612d80bd0b83010c86640bd83c61f2c2e080bd087a2fa412f8c36817b078c3e585c1035a06bc05e881d07c6009c01488c3022e097c2418c371c0e3b6a461cbdb04662fa23e2c579015e082444e85730c1618dc3e284988b8317045f14005890600123f0c6bf0ca50efe608822f182d08260578c15113a08241df90e918e2182c3c287c588ae19521dfc7c5077e1f8240ec5790ae615b42bb8be504be30d23f0c495183d1f2e0d681af07c2011401347c5982a0e24104827b113a15e42b98c710f96127a3a6c963122e02ec49943bf8712082413d889d077e30522e0c25f18650efe20485790ae612643e58c70841306bc0d681e1015e010c0138209182a2f640d781ad03c2010c0138eb5077e306a25dc45f0ca90efe2b685770906109c4628c13044e088c6128c1708be3fc427f8c2317f2136c469420987c6307a05ec40921d100162138037097618fc3ef80050e9a02f2057cc1521d60efc0578209113904f6639813d17e908262bc85731afa126209ec7fb188902be0d681a9035e06ac5f48bcf18f200ac08c843307b601642e087c504be30dc0f08eb508ca31bc51e88c3118a02bc013804d17fe04f43a38085044a08ec0c48c4b21aa319209ece950e6604f410447c597d22f3c63c81190b820164219802b035a06a40d78231186e078475a846518de28f456d88c5004e01340fb8bff165604fc0a280850f8a08222e0c1ad035e120c6378eb50a3b08c461b43bfa1d6309444e8d7d113a182c0d781ad07c62c340f18027005230541c48573070615dc7b783bf1d263f847f38f69055614a4401881d0a3a046421285c118e631b463a8c090d56142c4ba86bf206117062e08be7090625c22e0c4250b822fbc63e8c0d09061aac02a818f09761f8404245c1884a25c42418bed17ae1aac28589750d7e1c545f8451d8ae615dc2948bbb17962efc86b8bcd17a6120c285896c877f22743058b0d0c860efc2128bc51ede0efc2e08bd117962f5421d8bcd0a3a2ef22e0d0cb0b82147421f8c770e2a31d22e0c449087e31b21dfcf6f182a22745ee8453077e310c35f8be1047615b42b985c118c231a4631848321b12f8611d8be098872c343218dfb11390efe7b7889d182a2eec5e88bcb0d56120c5d38bc907061afc5ea83d1077e2dea5eecf6f182a22741c18bdd17762f445e58bc90d56120c5c786bf17aa0f441df8b6e97bb305411d8c16978b1afc3284bbd8e2a2f4a586cbdd178a2eec878889d0c1630541c481ad070615b42bb81af044630b45e48eb51fe23f9c5e58bbd09fe2f3424184db1afa0a9c5e8828916192f7644e90f10c1630540d6856d0aee06bc08c8225047630b45ee8c431d6a3fc47f38c4509fe2fec624848309b6049c4b550f1a1d630545e78225189543be11d8c64a1ab435460550ed8c6e194a4afd0ed127224c415b895e92730acc1608938a1db24bc4a382cd127930c6118823b18613e3604c8f8ca1d7305411f8bc0a1d315e42b984988baf026408485d6a1cf017c7c650e5809e3cea871c0590821314632f8efa90db0884617446787c20f8c233486b8a6206b42b68577035e314454f8bfd09fe136c0c6886d10d6009a54fc1ad035215b42bb8157153e0552870c1ad0356147c0c050df83ee09ea02bc05900ae01546298c411d26301a86dc2410472313c7f78c2e9ef706b40d78f7aa1b316e45d247858af215cc31886350931104e3c287d30825227644e8c14a19f045c2418934913b22746134beb8132042405e489d871209fc44e90db17822fac0228c1b04c643625f5cbbb008a010c5f590cea1bb3bc41fa50db97b2044c131807d071209fc24281271269) (ReplayFast.packedGroup 6 0x1a0c87e8b0ca20b07e44365103801e0612732c3b3079d34560358f7099e73994601410799e632fc0838d14a203005406750ff8d12317487ece6520f143ee7a98d56a1f3093c7514c09877239ca33dc67b18113a8e1dc8ea29cf714d473d50f782ca0caa87ac15f03a543ce5cc8541175d30c62c98c30a1e3168c7674337866e415c74c8211210643be03a8fa4a1d7002c10850e99082149a870c39b06ae0f1286dc36b1b6543660208310a1af0e1418b4b5f86c227d226bc30b04f911f65af8b5b1516161426b847d0b461592751c6991d4543561c8838f1425434e7858e6ca1a3159c38950cd9f4606ca865c72d1b65431e3908bb88ccf15e43334c1198220c42860c713215e418612b8d0898eb31d42934bd397a6158e4698562a0ab1054231503f9cf21f12384c7091cfa42ba81cce7d02b940d60598ce2a0672f445d750319622081c5af502b87221f1280ac255071530be6178850a003105424e4fed9cca07227f0cbd7202a07227e7c76705963e327e0c1e906313e363db83c69eb7079c63e4f45841a3a2a756d0791d5a2c32798cc151ce93c86129838a98bb168c62e4ab395662c6a785c0fd1e6103ee0d682e51ce503de07d80f69a2334448418e0a9e0734048418d849dc71e443b545718ae2307a770c1f71e193b7e792800b0e0913be27783149db714d45d74ec7828e05340134ec385962bb275ecb6b06ae27d273cce81078d381e73481ca9567036c55940f781ee009a61cc3e5187135c617386dc9a170c4c18a804d03fd1d8e3b187bc9a1311cc3334c7d85ca009a63cce67039531de2e0831698eb15d424c4c6f854e31bc15541299d0a04a41c54c73873e0e6c5454c71857e0b2c55f4c63873a318a637c0711ee131b602380d098d73a440df80470e0931a610382bb1b0531967698ce3021633fa631c39b15f9318608a8ce298bf0b9c1c54c5d81b6072a62dca4b0f8a2e7262bcb1d01b62ad262ac2e7062d314e1c58e8504a617da40ec3e51039313e03f89f4989726547674c498096101a623c01d030931166498d83188701ac1084c41849e015c73c827a987f0dec1494c3d814a096261dc2d705962baa61bc1f7050530d613e8c3385fa0e2a618c15103852f6e2c98bda985f1d0c1e24c2d876e0e2a60fc2530ccd306e5f681ff008611aa609c361079130461c28280981b1a4434a85f6981716ac24f4c0983f21a5e127827c8d271a4c34b85f68c7f109c31f46b982221ae22b0c1a921810ab62b082ac980f10c47e74c058c320ffa601c3ab20c124e615f893897ff168c81f4bfd872a40e25fdc0631eb500d601a8d0a8f370f7c3cd44c587be1312170c1df05c109360ee824c97ef0e5c5f14bd78b462f5a5eac3a717a92fd601e8fec817b18e405e4bf380ee43820fec61b03f92fc601d8d0897df01a479746a58b2640ca286c0630a1918ae352862b0516196c3474bcd8b5e2f323c2c6170f091b6618386d8813b186404e4bbb87c62eea5f6c0511ae12fa62ca870e97cf11747e04be5875a399c42285a317ae0724379815f0a512f8e2c490c697c316247d190c697bf16241e28e81218d2f7674890bd01a12f6e0df8e91013e3a7a5ecc14f03852f5e1d6871697ab167c8154bd3871e0b2c1e04bd18b0e426a5e7c5a31cce21140e4831f0e2d1f162c487c4979b0ee408081d697931c8c5e3c59b0b752f160b28e5c978716642c185ba977b05ec7ee4a9f9d8e07224f4c5a102ce07224b6c72907a9244e2d788ff81e639b247dc5bb1d861c5a436d03506251f2e0388f208f8b02d40dc4785809209e410142198432074a36cc1310db10276027809c8e97115c7e0474980d204bc0c2467580d6190480045d582ce05a4547451d80ce1f2a1c1cf0b015d08260b28c00827b006c781410d821a23fc0a08912821b05140a188fa817b197c35d869e80af309c015c2090f8a04f402b85c1015e01e410487c500ae1704057813d00e200aa02bc05718ae08e46174057847e1472015c7c50af215cc251865f04120e1c2bb813d0c7a0e0c75e8057047e08c463c8bf7181630dc1ed8059021a185c2e080af17d2006c005802b01323bec100830906162ffc36e818902560cdc14280df0ea61d5439987cf0e9217545e2808518de1094757405784120e0c4b68c0718a6315c02b82390c4e30bc20786170b821f5405780bd17be1d2c005802b010a436c0c48bfc87070e0c120823f189d0e0e8778c56841319d430583830b8208247c446758f0a21b41c3857707061704057800b1ef2182c100801b077e078432986550cea17dc36e86e91ff61064231486d8c1615e42b98d7d0caa114c24c45c1809217021c1c3bf10d618dc4368bc7178608bc5e487e117aa35f45e88383177921b61df886b10da30bc61886370fc230fc6be838318761c5461e47e18c161f82436c6370c1608d41188c4f1afa0e0c3f0886c87070e241c1833720aa3da2436cd7d18be316c38a8c5c90d730b46208c2f043e2f1a3e2c3bf1781170630b827903fd0efe4358c1300d61f1460a80af0b820efa435c7c5182e088c60a47cb823a02ba3e2c5790ae61f143e5806700d601b40348c05180e089c43547cb8f8a06b40d580af007e02447bd85c110da30040c0817f06721f2a436c86d1d7a300c60382331815170613c85c090d7302c6be84a28f9715cc2bb845708be14923e2c7c50016)) (q (ReplayFast.packedGroup 6 0x9240d98edd05b21d04389866904da1e445e8839d0f151d061248397034a15f43a08bd09ebf0afc15a8ad49e63069408d803920d62c741618cf9072e02cc12481b31dba0b641d587aa98b72c7408d8ed10e1a19a467c839701660ad41248c5b1e4b3b8c1364d7d80de05fa0d9c3970eca1e340d98d7d04cd3b761cb8313062a07a409d8edc9e3b09241334edd9a3206ca6bec13b1f81315e033808a97a30b6417187ab07462d1a08dc11b14b120168638b8882371bbc6be8b1d19f220140598397175e046c5e84805963a0ad406c8b89073a315c40283971d7a2f845d247599e4a002c799411b8756092415a87650ed61e4c3ac87910522046c10f82669d1712045fa429597720eac34482949ce70ecc7364e0d80fa06726bece6519f22c7437783ab156a296462e87730ece40ca62dc39717a2316a6aac3cb109d0b0e16182b515d53466771826699f300e45764cb7846e3832053c0a708e63fe2652ccb1194a08dc65b4c8594ce02cc5024c1784921db25bed10b192a36141168daa95670aec1638abe953f3af46c849e3861a422a3e4ce8107891e065dc84af17491df626085a1153d18862c38c1684133c940058f0c807300e455982090c4219a402b8d548c4300e41278ab30412135c1da836a80732acc10480390cfa1884845830d0e5a2fa2310c0390cfa08243968209042600e4310867d218e368a310c10513a628dc5bb807f016a324c6718d17007e440201ccab30072180e2ca908b061a1c4a01cc20904262acc1a78b7d00721c34389871d0afa16441e487b70ece278c52c40398412084c5598d9b04b60bc4082830d0616349c13e8d6d050600e40f282530c0607d43be87811dce1f2478886ef002600fc02590af1926364c3108f5f1b2e156c2aa84250a0a106c8718d9496fb2acc104810513a628dc03f8c9319f21c4c5bb8591016a2df467181411a2e00fc6428d2699f30c343778d2702822df24f1c39118b606dc3e2814113c530d62c38391182f05040db4ab3820a2acc61a8cf91a3239d47988c1704762f0268cc105156630d467c82091a323af46c88d438232325268cc9d3222e2d1a67cc24f1a86019c03582a498df1a747b882a4986b2acc1bf83b9076a30d475e82d11b2130d6104810513a62d1c86c8a9696bf2d7c6c84305870a0c1413e4ab38412084c4d9cd9109bb2d7c5c4421385a20aec5834209842608241d8824f09ae19dc33f8669205e1ca41b180571ce60bf417384dd1dd63b7477244dd842608241d8824f09ae19a402b8c41205e1ca41b18105054e3c7463780711a2e313c74544d7986a09f42b6830b0e250826109836309ae137464884dd226e084c5598c1509ae0d8c41489b304121c1c17e804121ae344a648d1372106084403a81cf192126ce10984dd226e135c1b18829041207dc01f82829053324c414807f136508261098363020a355c0458c0f04112ace26b83d48d4f3314707821f1bf90bf617e8c8a89bb25b426bc21306c60e041d983cd1da21b0c26b867d226e368c67c84dd20ae420c8768d9d19fe36643538ab289bb44dc6c184dd206133e62038ffb009609ea26ed13704b60bc46c984dd1ada3b9401e86570ca618d4212912889bb0c2c1848d9f09ba349a26bc4d70e19084e782821298df093c31b8cf918dd344e0fb910699f33bac6be81f904f9321600b815698d344245b54afd8c7a1a7a109ce6504251b0e376867f0e19084e1098ab488fb00541084213842611f480c83d70e3a2da223ec1a7020a1ca433e8ed107a24244386838107320ebc13e827f15fa07dc1878ffb01b6317415d8f0d19f21dec68c847d1a25084e18d8c69040a084c82b9083188618dc3619137190a036c58e46c38e5219f4361513785760b5458d50d980fe05941ac8d4921b2325289ac0c3015544ce7858fbea263105c24e5125a0c6342668485f698d331a458e4fed840e2c7276ac4c1153d3b4e1d685a31fda41e2745cc93193a39cc11982fd191d350e68b8d429a8b0eb47454d43a1be022a67dc2e3068532465b589f518ae2ad40b28cfa991709d41c54209841229c6645912515fa26cc53881651a8e351410d8d42991701a44148c9113650826104836305fa3b548928afd136629c403f81651a8e3004645838b00ce09cc7695125857620a40338cff01b631a45454ed580d220a44d9912500fe2f02104c363020a44c4104913304f63b546325133820a345c4148afd136629c403f8165191508261b19131020a07dc17e808b10522bf44d98a7104124492898c1051d4e3d4c0bf808b035a20a44d99125192301fc6488c930436323a414cc69057620a44e4512f83a601bc736512d829a032c0dd512b808206ea894cd831ada364c6ca8ebf0c121f343bf81f4a24f360c67f828f1b3944964d9807f19260e2c139811718fd345e01f808a9a233c2c0e74c85990a34441208d16a2471054890c5ab0931447e1c2827aa23b09046cc511b807e023263ac5ab18e944660fc860d0625445e03f835919294456033808b222700340814b6996d22bf2888c4d30af5443e2d083ad17aa05b47f64b6996d22a2c87fc3a921fd44368868235045235aa886cc91043a323a885d10b045608a464e510b9b160904648510986b227d286cc06921b2022a65dce15197608d46fa50d983ee4362883c03f04f543f6379871a9d17093c1528e8b01b2) (ReplayFast.packedGroup 6 0x6a42ca9038a1ef0e9487b51558b263a4209ed155027a17da889c067222602326bed17d1af946062c984fea2ff010c045517d803a005c081413d827a00840814f1782822cda622c49508c11b6e36d82ee86530e9c37a8c451e2e0ca28bdc5910e2145e60d281a7140945de2c884fc8f7f1efc5ea50f58b5e43d28bac77118152f662c980cb17b145ce0e18fff04f541b61d38c4498bb0eac62e4a4b827e292a7aec5ad1eb940ce1da9032a0434084836870c83370e9c2d18165033607228b8c1eb1ad945be6728f411add45b62f88680a2d70a3c7075143a2862d028b4c38d05f1459e2d58be4a2cb05ec5e64bd197a20be28b1ce8f217a2f7438290b2a2c3164c791515f8286424a87bc7750f5243da8aec24907261ce287bc2db06a643da8adc4730d0145661a982f8a2af003400e815aa0cf422c85e815a85e7036483342698f1e1ce41798268a2ab007c00c810286570d4c1955029874640a24e9c395027e274c5fe5043808e05527dcc3ad20851cfe2b38fb88dbb0e8439f44d189a21b728a9cce5022e36428a8c2ed0715453e00e800f019d3ab673388451d5943ce879869c988b167c622503f872240fa8a6c41508d1292e0a18a4aa2970d743e48bfca29305640a08d28a28f00fc0674f1982d23c628a2c2e9068d3af60b3819e93933af41b389c8a2872e241ae89f4a0cf057c3798683055d3b8e36a86fe97c7419c7718be2a2831b5485586fe9ebf0ecc4b6429d9ebe1da2052c29d01493c661d386f51e322f5212ec25d06f944fe1a98b6aa27b185c83e513b84160a9289cc2e9071544de13e8049222f1844100507d80860802819ce67108a33e41c28eaca0630e542c38145036d3eb61cd83c49d5b0eb47564d7780820552634c0511aed274e3b487a105e91e6612387aa830f003c00b808a819b09fc13e80a180923eb201cc105007202840c382e3076a03340d48595226d0c260238316819b04140c380cd007231a41b189d30f31033601c8c690142061c80c89d3076a0b8c08280cd06112efe1f383e109f9033676180cd035e2efa761c049008e0c42642cc9b021e340a634c0a1225200e408280d3206240cc6714187814207540c345178a2e365a4e4c72d1391269e5b582ff8dea2ed20c3c2ff030e3a3c01c903119c6269c7618ad5152e28dc5a38b77156743c47b28bf6939320146d94829821e324a0c3c2ff007231a4414836b217a04140c38705192a043c68042ff814200e489482ff1d1e2acc6718aed190a2724059907d13150bfe05083b10072041488b88290352165484582ff226f0e2c12a8bdca2530ec44b651179e0a02825dfd015177d44561c78268a21716bc73e5103a1d2440c0685109871e09b2883c00b02ad44060d98712a1f7035c6274d0b802642bc18a804d06252efe5df8d0aa1e713242bd47418e8243c2874c015001603425e7c3a7179e1d92871c5a3075a072286cc6ef0b221c4a869c3ad179d2c361d68b0ca06b193420b846497eb10945fa4a9fa1e627d24e4c9c9192604145188a9f206941f6082816500fe351c87d8c92a0b33af45c45043878a39a4878503d98be17da61dc5ab21d1274e61d8ad5059e2e1a4d3c9d30596269a819c2d1058e2b527f6c68301b20aa2648d07d055130be03a82a88e7f30bc38c46b78e7e1ada638c4731e450c9e82c832698df41e41d685a32079313e1888c7103fd311637a871a8d3b1a6c34e85f697a721145e98c0f8d0641e25e9c3a5034e399c4228b0d064603643d5824705552da60bb8171004d1d6e0808bcd0eb601d41524323874e168c5eb832303912d7e023804906312ace16382d515d51d6e63782aa816f18f47b840a1807202841a78ab3016e0b8c1b18c1516be16548458e8f061a02b43ad4b5f80722acc41483088eb71c4c334875b07160e645c48b1d17a62bb2538c56b13c711d45ee48298072278a3ccc0d3061340c467140b796be00e40508ab305e20414627871d079a1ca43cc807d0126310c1848c45084a3a3c6718829181e01a46ab800f0052010c0228185082a02dc89448299fda2da23cccc9110510c2605083cd007204146218d170f322a7c53883092115313e0508039156619946278b1d13c604141ea8c9319c60ecc64280db222a33fa4f1c10501a519964f18be8814b02943325031816e2bb25afc36b01412a7e68b803f002a03324e4c07f13911e6660780691a2d158e2b182c2852b19a438640b7816602da08dc4c70a0614042a58f7e81430a5408d8595035200e48458e8f217a051c3cc82e3076e42b4742838b0eb6028438982590dce17cc2f480270dfa05dc1a3479996be00e43cc8a9f171101de03b849c9fc3133c2bd4b5f852a046c2ca81a90766422c85e8e85028e26ce2d78e7d21a50a5601c82950f3226ca161c38f078d0a565af80390e522c741618aed04920eac14a8ab49e4f1bbc7934fc18eea3d7e3b0819e9e6307840f383129dbb127c24e847320853b562cf86f517aa14d426081690a25342e6389005062133e62d183ad1cce21147f04c718622186c18a4c5b8de614ba5afc3d718b600e43cc8b5e98b70f5c5c4407780ee0612616c2e318591e666388f5f160d0a5606d82950f3231725e8c13b21151e2e2d085351da91d063bc837c83670c4c30b8d0a83371dd43b0819a8237296408d8039034a3cc458e8c5b0e3a3d7c67c83970166)))) (q (q (q (ReplayFast.packedGroup 6 0x372a55cd195157146962158cd0a23b10e42228e4aa18b16042bf8b749bf3387465f82351bf1249e86289269b9736dc64d8dcb087e12044b14927a34a1294493919b12b138466c8911d1925250e5af8704926f166c2dd88071012399c3b38e10923f247c1d68fbd0a7a250c49b51eb871e0e8415983c6a34b478c49450c5896612b48f18a9c92d716042bf896a9c232c34487474d8e9a249406c89310202384486291a523c70eb47de4e119c2214f23a6c0d318c2338c6c98c93087e1d32885d10b047608f466a510b998e08fc72042719ac609c42d888e90ab6034c6308ab91b52365c11d8c9a9e67183430883129903046408b8c80926b24d44ad4e17844a08fc70b499d85760b1c4ce42718e5209c2611c5b10ab6365c64d8dc1023210cc4b4427191d21c74611836b05c60d3c2d8855b01b242b4138853d236216741cf81cb1cce1ed41e482d11c230b1449b4c2386d616c4474855b237e0b8c138cd971846326c49883b507160a641384d639d1e42f43824c5387220e3c50b43259ac6390c1928e10924b160c2c0857f1485247e48f892491d323a48f18eb11e363ccc33e8f1b0e261b9c376864d060a47ac786827f1d060e041c4825318a6442c09e51eb9e361c4c18286e70dda16c40d4840708c606fc187855504fa16ac1c0881d18a523a68f18eb11e3623a4799c46523b61c4c376840691d3478c4748eb10d7e19343278f3318c23c6c20384630e261b9c2d885550b56207472c885d0bed47a61cb82c517c123a68f18eb11e361c1474848df91be14cc47451e78cfa1b128f1ceb123c6119402780510e52479c18c87070d89479e362870723cb0c5c171836aa3c73ac478d86bf0c9a478c83091e0a3c73c6c08185af1cb24786008801323bf42bc38951dd8702074a47dc59b11f531868da8c60a06f00440fb84d704a642bc81b511185ca4442758c493091a105421285b11eb2466464d8d97023247747b78eb0a3b719e42034f6f9ede476c0188db6a3bb365c64d811918461094007802923b61b14235870b0e0e013c0289111062d476e35086bf1ede372c6db90dd8902180486e511185ce44428eccf5b062a0c4c0f08ec69d631b14758846a9daf06a48eb85951dae1c4a8ebc1a90b2a15ea8eac3a91bfd08663208f1f0431474e7578318921f24ec4878bf7125147464b484a512e1473e2a1890ca39b034c6cc8ce31926112c08a874c99d7034c6cb8c9b19d637248da844b0e99472e76180d4a393115409251af94be2fdc4fe4f0386d646bc7028c951e06471e1128d9095070b9454151c58c2e403a6c4cdc91b2e089c6c44271844a36220e3c59d04e2071a8e1c39f078d08b66cc8c93045a360a8e0c111105146fe29b85390a862e5a081c00d0016040a1f4c3e9121946f61418931224d2c0e8de82d105762c0a8dec959057224fa8ddd10d192a35bc1188d90a3732dec56c8bf7147546de06a8122a35329042528a48a34f3d640938c4908c90c2618480d498931854624519d85ca0c5a8bfc041062d449e6c18d6d043e324a867c1271892118a74bcd971b12086c6ba4e05a34e2a6a66dcdb71b12370467580650c7d31fe7de919c821f336c085810f18fd336e66d8115190533fe0698c65101e433a414c82919fd37be4998def1ede3b926ffc59d04e207226f8c6bf0c6a195421284531b2e340c6e58ceb1d2e36da6f7c0d31262319467191272352364a664c39f1c0d32ae0328c0697db2fb48bf846a994b32ac6f78cc9044208e46524def995609041158ca49993329c1168dea995732ac664821d046a3292664ce13043e3322655cdff1be208a46554ca99c0a32a41108239196932a6654822d1bdd38167028cd5043e385a8ccd19913e614cc4f7493d923e24f28dac117023231fa630cc61192517ae21185eb09a546ae788828304fa011c86b51978a7e150c5ca50cf9b96365c6758db704c6433a67dc06f00e233ea862d19b2355250610e8d6c926b250415989349263465c4984c7d9d0a31f41c5480f901e105455cd0c512e5203e2d8880e927b297c53682b5124924c64988ab9058e24f28cbc2d1232d46ce256892ca363266c29f8aaca35f3ef48cd83a9074a2bda8d6d1af05a246b28d7c921057224928d6c2bb14d946768ce8a6d0562297a4a1c2b30596250a48fd1ad14ba0afc48f51ad85660b2c49051ab858a247a8d4c483128114f65c0853d16e5469e1aa8a8ea34b24942568a909577275c29f8b80933b2aec2a1899ca3470ea47de4937a18a24da8d0c0c9024d467e6c48c9b044a365a8ced19b05720b1452e519b8b3a0e7c1b9453793e614dc4ee51998a7214fc5d5519785720b144975195896612b45c851938a722e12623c015188d24c615d82b1126143ce879849ea3232fdc74082c2a31f17d42f286f097c70edc489484d817619b45f146b78d6e21327b5cbe91ed6424283fc6130d01412e13f804d209530fe87887770f2e1a2415e8207187e0c9a194c32916810cde164868920fd0ca65dc918d07ae40bc58e8b6b05b60d3c34482bd040e0ca45da83371b0546361d783d4a31742ac34f51898b223b343874327875a05941934e719dd618c473848ff82ce3f044f447958b5e0ecc47f4327864e43c2149c6890b46069c16d83a7056e457412488490ee61e5438d81c9064a0a4a8c3c76517f9461616d915ca3073d0480b81baa073) (ReplayFast.packedGroup 6 0x1afc31a873f0922148e7aa871289df1af439f86350d7e0f8c770857123bd124608386bf04e203fc35e873f0c9e385c2f891de88cf11a41fcc6bd09390b9e083867d0c0508b62d58526841316743b28e670222072a087c1e70411041e1738e7301fe041c17386a507f208b408791ce845b03fc6428c9b045a119a1fcc49d082a0fe41f4810f81a6043a1fccc85193636a41fc82411b910fe62128f6e85cf03fc1fc82e70212473a173c3f905ce1af407f81091936119e6e4844b12d10fe617386910d2a1a6435e86bb08d2124424583f920323a6427742e785ce03fc8cc849d101e107c20a810f01a61cfc748849d14e243a4605842285cf08b40838cbe845b03fc24e86bf0c6a12741f1873f1a0604246cb8dcd05162174860894884130e141738d08820f03fc0838363045a1af434c90570212119c8e7820888cf11a420a841917da0fa4654422d820e0d8c07f849d1f26467c08491cf082a0fa2084c829238204646414107820e03fc86c86ef0b2219a435f86bb0cf22efc02b86a5021237e467585ab237d042624e841922621a9460d8def055232441da8f6905c63c240944107820e1af434c810908d2119c1b1905708d208b449f8c2288cf1a6435e86bb0c0624c48e64109820e1a6435e846706c6415c08444ef882a10645f691991951119e083848b09221a4434a86990d7a1aec1fc8603239a034c67591b5101d0fe620a846b1cca034c7fd89332379041e07f8107093904264ce84152332467a083c1070d7e0f8c07f870702122ae4104cdc91b2e08fc64d4109a26231542354107820e03fc36286031d5633fa083c0ff0d8a113c1fc830d020e159c0df8cfe820f1b14227864f01fe44c420a8109093e15ac2398d890412237c0838df087f303fc868849f0ad61c4a0a5c52323e630e429185b101fe0fe40a541f9a15e09c4436831503f232021fcc6bb04e21a4434a85af035636247ac8fb08297052c61c85230d7609c434886950b5e06ac07f8d890e1215a42ca8fb123560f8c0fc8c0d1dae35c20a5cc390a461aec13886910d2a1af42d781ab01fe11ac23484670916052c49383f9181a0b9c37484ee924f30e435e80ff0a461aec34a869108d611a4245814b0b5e06ac1388709124d052e13885af0e9a052c49b4cbfa21638ac65f82411c39385e2fb8253224923a64748e169dc319f431a849f04e215ac2398d88987303fc61c849c9c2f33348d28cd4996b385c66a8227196930e6291867d01fe16bc0d5849f0ad611cc389867d0d8a09c431a87088a47148c61c8e738d76436261cc0ff1ce630e42d88ee109393c468e985029dc316bc2ac851f03a13a4e2ef84229ce703fc2d78523187237e686c86ef0b221aec24f857520361ff261cc52301fe052a3fec5750ad614020a5c5af21b21bbc2c886bb093e12742ba84150832052c280844d0a05052e0a5880d1f7d148e2d880ff1bf23b8435d85af093e15d461c849d0e0e39cc0f1864300f21ff485885231ae139ce7398df90d7e2df2739c0ff0b5e39cc6fc86bb093e11d4239849d1e220aa47498bcc9e2309648fa4ee18b5e1aec8988c39093a1afc3838c551eb211aa62ad1db1ff600440278c5521613b5e29181d09d47414c4034e1188ea126a640c2e71819041e64081069bf337e434886990d7a38442d780ff1d463ec44998b7c9d4706ac73e87130dda1b9c77d8b7c9ccb1d340118ed69bf338442d780ff093e1274362856b08e6399431a8e110b5e06ac8f087131ef21bb4384865503ca10542298ea311be24c46fc4e1181fe16bc7398e6d076e0daa6c4c7090e25336e00e800f01a1082624f849d08e611d431a91e101a103fe07f86bb21b21ca410449438266055a493cffb10d9082607f82090d7a1fec5be427183c247b2104c27101fe125c3488695092a1a6435e86bb0e3a1a84301893708ca24944a1820918c203648e78926928716c43018cdb070203f42ad894299b709f4770827e928706ac30184d71d0a1c248d581f903ee09cc6bd8c61128524de1f08ffb04fa3c441c0804f206d247e2ca87128eb311a423284f509e60f841fd8f5b062909c6394827101fe1a6435e8d888e9b475c2ca83e723bd09c607f86bb21b21ca413880ff092a1a6435e86bb01b21c743018759124a318449b853108d2247c8e642718e5203fc05284950d321af435d871d0c0630b406982a318c209c47fd84650e99250e8e78cda84e3034c8de40ff84e247cc13886a501a647ec07f8e1123ee036438e8c61015e246449b90d90a621afc4a151fb84e21a94708875923fa318448c866900ae47ec8fb80d90e3a24dc2988942a3fb436413851fb84e21afc86c51f98b562072708d1f71cca09c408091f721b247cc35f8d89926238424a1c6ef23e6250c63090d90d4a36248fc8ceaa29b0fa48a691cfa39e25a2541c4cb150547de13891f70d4a036438e90d923e61afc0698c61123224dc8fcc5310cd2015c8e78d8912d124662c18581123136262338d88a3ef09c48f9872923ed26768cf822d127f26748e7893b056224fa8fbc271020243643398c3d23eb0dac616c1ab18592f7e1cb8bde9b1316442348823082e105426490b107d2078c6c451f38cfa43628f8cec7037d47be37f852ea23b0e440dc48e9a23a39342168e5084e309c433e88e8a3db079413e48e991d216c42ad86c51d562ae46cb8c9b0232)) (q (ReplayFast.packedGroup 6 0x109c72641f98bda07e245dc71f0e4622ea63fc3e107ce45da62ac30f0505306e2f285ed07c60f8460d4c39877239b240ec5a7103930ce1f183e1186636d42188db89867109c21e8dc29847050469641df83ba077c39c4c1b8ca611825f0c3e307ca16bc5f04bed8ed21fac2704be181e6126a5dfc3a107892e3e2428dba86630cc47d54b5f8bbe17a4340460180d63e5a284cd751b2e08c464d43f58c020fd2283c5071a9a142c6e245078a12141c6a94ab98b16170a538ca711b3208dc6c84a71846608bc6d54a0b807a0fda4cec051177643222fcc4ad174d0fc61f88e95103617e2250c33509410fd601b83f48003206c40c8e951dce00024b7c4c11f86424a2a2c1910a8901360268fee8f0f1e1c0ed49678ede06d2243cb5706ae2dca1fac48707e917fe5778b1f05662e2a1f8c5ff09b212041f847f18e461fc2000c42709021804207800107e9258e3918bc91d923eb214ec141053a188249fc1651d9e0d4c7e040a186160282114ccbb045208746574937843a383a493c62f1dfd07d601e81f491d323a44b384a512dd23a625984ad171d237e4f289a90176263244ec4b1096e258a436c06b0429217600b9106906705941d28dfe9053162c2a48e6a901f2ff47b289e88fff0b6c78c4759859a0b0a1e1c2cd07851d361ca81b68dd301c462c42e7875623ea083c8330ded03fe3a183c8814f041c05380ff0d7e180a07fc107014e03fc35d860281ff041c39480ff014e1b1438382e70dd11ae639190c68d37017c35c46678c1a43b2268c395217d0bb617684d08c3f1a6c83043898712015c334827e81c7430c07145e18b46427a17bc39305ed173621385cc8a6f0f643ff4373872e2f82173c0c5017e1b141b585c105c60c5c092814701ea03bc6268ee483f3179432a4107814e0d3c07f871d0e52041c09380ad23e619f449282e70d7a1a5434881f9024a03cc24a87fb08d20dca0fcc2710b623d642ad846507c23fec8ef827d1f620e043fd81f885cf03fc08385b10e52029c33e827123e6049c056834f0e3a0b9c36280f301ea03bc62c85370bc2193c75890ce8bc324941b9c373233d14de2aa8f590ab616ac72c8f1b0c9a20748ef4373a3622aec1cf814b2351041e07f8493020d0c261d38af682970e441b94107820e03fc394812501d203d406c8127014e0d3c38e853705c60c2486c8abb236216741cf81cb1cce1ed41e283c907220e3c15c8a0a820f03fc2d8812501d203bc07a81270a6e0b8c18490d90bc2187c35e8c591d2e041c2ad85551e3619342d580d50296478230fc5e10d8a1fec77245e180920352184c7070b820c2229bc72906d6029a139c1ad22a107e6772889d04e630ca0a5c5e11fce3962053c0ff014e46840a586bb01fe029c8f98127018e14dc00d801702ae07e229bc14b0d7a1a5434c821516f9124e0798124829703fc05391a1014e03fc33e86c50926049c8f980c7080e09c417380ef029614c48cc90550a6d052e07f80a70cfa1b142d8872905ce03bc07a8c5923e62494079827101b21c74781919f0296041c2ad85ab22463c6c3268e590af2362229bc5310caa46fc2f686350c6616ac63a905f026e1492249c60d2209029e07f80a70d761af434a86910926049424784970e9a078c5be4493814e1aec34886950d7a03fc33380e9014a187c09341b38b363a8c2dd410f83660352053c0ff014e14dc1f18127024a03bc074848d0926043c2ca86a5217a422c8eb91f1215247643ac81470dae134c2f3870720aa1954362410f821e1c1c5af80d4821f0f8c362863501aa472c5af86ed021d14de05380ff093a3c6c07780e9024e14dc35f870708d22d7c7988f7f01aa47c440e85ab237e23a446645378d8a3c6c389860d21b2049c24e80e901de03cc8678537037e1d6432a453781aa472c009804705c6043c7538d230c6e31d429b919e8eb317b42f78ec689d3333421e8cd4899326ac29c8ae8836700740ab40a7814e19a402b86670b6206cc24683e31eb21c1c38588231e463cc426484e90ab240d485841b3814e03fc33380e901de16c435f870703661d648d3855a8eb33c6c3ac85590b56131c40e8f1102a63d6a053c0ff0cce03bc07a80f301b214c438e85b10d8a1ca408390d91e36156c2aa87130c9a193c2d591230dce316440e8e590af2043c2fb80a70732203c0f08c7f221a3642407c5810afe233a384c39703711ba609380fe83f309c4348869503f1187e8e580d506fe004c008804b23c20124857856d0c3e40f2333c12501fd15c600a800b01a915465ab86f5172d0dce3e481b8829716c41718f330cfa14c438e855108a6193478d82150e261b9c7ea8e171d6e0e642cd83731135041e86c8f5881ff052c08380ff0b621a4434a86bd0d7643647ac855b1f62119438991e10a47186420344ef81b6468a248c39f13d1119e03a8f2e8297119c0838531029603fc38e85b1093a1b140848f590cfa1a9448c892d092216748504491927624745fb897088cf041c07f83f908a618d439f86bf0a45041e08384910d7a03fc084914d197d0b9e8f386bf07f21cfc13883e30c6a13bc8ef83890ccd041e07f8491020e119c173449181fe1274083c10701fe12442b88699126604248f9880f0e110b9e07f82e702121a5435d8107239e1ba46e54709996a365a374d1f3126d15c624891e7020d12461f180ff0d7a) (ReplayFast.packedGroup 6 0x6c46080130042222442f887703520094471857f1792201c4088e670e8601741c6838f116622941688e5b117239d44568c5d1126226a02ec02110be21dc01288e30afe2f244088743002622240d483a10b363b2c1e282bf059620741ab88ad114a39d445c4025802622241d08755103a22cc1c683c50f7a1ecc5e4858111b9004e00d81b1111a004c02e88090ece23044488e5f103a04ec68140138a6200940098ceb18fe1bbc0aa405d8b0601741f183e510f522462c18bc91d9204f2446c877111a0504471488d911617cc2c1805d07c60f9472f8767101221ee43d85ba9117006c46048819a1a20223f8c0f107723a6a3aac1511a0518fe1c6863e8e17399c4228e5d195e1fc231fc35d078917d61c7889e8bdb0ee481245e5a3363cfc14581b28ab316b445d43e18b1e422211ac43f084e3262010c021119a00846128c810ab201748fc413d87222efa010cc25004101662418db48043006c09e872d00b223cc00d8bc7027a08d41f0845f0a62220400d8bc700ba004c01086c50cd21c2c33e80571cfa03542cb81230b76036440388091cce1d9c5868be10be90f86440801b00ba0f9446a80d917c2448c07a88ed23c622346cb82b9112108d6747811d11a904f6479813d00362f1c02c805d07ca448c47686c908be374209ec01b11e62f1c02e85ed0bca194c6f18dd90d5223e202cc01b184a23cc5e3875507c60f844458c851b7e371c651813d0062016408286a10c7e173411a8cf1090236042e08dde990b1d54612888b103a006c47988a9814e1cb2445c01b11e62f1c08283e307c236946d38c951b6600c402c872d0d42119435f8dad0902173240ec01b10ee23041ae88b28eab006c02e836d027a1d5440e80a711e51d5602e83e52246006c1b683e107c6118c02e881d1da2155209ec5ed0bca1d5200dc01b11f204f4612871f11e504f661288f3095604f41f1805d093a03d406c83e50932165c642801b111622a46798b0c990b1e5409e4859875e2162626c3631d6d30e62cd8c029867346c8b58e3491ab01741f1849c918b032413d489591e63214476853f1136233484e88e2912701741f183e50b5e126200dc01b00ba19f44494621872e188242cc3631fd520ae1d689e8843b20ac10e822f0466086c709421d91aa087465b438381ea0aa20fcc71d205d006e61288f300360e0c0fc885887070e0c46248938e521b1a43dc597093117ce43b853f11c5006e1f1805d1e3617cc09e83e52246006c6fc8c251d5517ce1f1805d093a03641f284990b5e3c6c00d8531184a23cc2f985e50026008406a888110f61a0444591e30e3a1c42445c8930956225243dc13d0036216422f81268beb224c43d8bf7111504f61f1805d093a0f9424c85af184a23cc2f985ed0bca17d409e485980ba1ca4364401b87c20f8c231846120223094479805d0be617b42f283e50bea126424e85af003604f642c91290279006e02e83e507c612748918c2511e6009400d8013004203d462688ed1d2d309602e881c84071c74840405d840623cc02e8727040642044794c1b9bd637dc1128ca691ab382c1108e1e90d313040a082ad0f61080e60d8be11136080c2cd868307c60f9483c83ad109e1de40e580d9093616ac47681b30b0223544f488688407080c60dc8dd095a217a101c05d040637e45e342038b6e1c7402e80250036004c0108bc711ba1a645f088ad189a22242f28025002621dc60d87031cd622cc1018e6502aa229409f82b11a65306e43b889b004a006c1f088b902fe43c40b28359040e1dcc6ad83270ece120c1b881b8982b37f470482271be92f1e39188c091b3036463748bb81e230e242dc483090233b2413c39f0eb11f565f4878789ee422a3aac6531d4d15ce02b8573182918b61ce83c68ae71abc61244978e3e0eb40d9440f8f0e1f521c1c4b1094a236202ec5ed00ba10942f28651186601762f985ed0706169c47984970b56159c34f828510b614c434183e30bea22ec60d81051d5622042b98d07178e371c403805f108a1bf46f3862d081e1f3c3aa907900b915ce2f985ed0706169c60d869f092e15cc75881250e5a209c10b8f049d630e0c2d3885b0ace16ac60d8eab092e004c01091b69d5717cc2f2904521161a0475d871298370e0c2d38c1a91771c7481788ba870717b42f9869f07c60f9424d80f5070639f42c68c1b90b223ca426c3971099216e60d8eaa90b3216442d84ad11b13aae7ba88f319022312753c3e307c2119273bc39f072239da42cc4ab10b13a8e2488e69113d23a60b6877c913b23a4255889c9d030b141614e739d920f12735cdcb0cfa45ec8c74e65916607ac4524e2b8752203a440c5830b022202476c8770a7223b26fcc7291be325b41eb83af0cca0da26f7c5951aea42426e5c67d0e1936260f582c51bed35d633e8bdc89c740c482884e29a9b1644691c72920811a5e33e86969a131ca476843e787c20f9c8c0470386c61c0a681c3e107ce1bbc2c8850299ff10b464e4ceb87c20f9c2c884fe997f06a42ca8e7c99773a040db4cb585c60d8c18a48c785c60d8c1d78342918b231425588c690b312dc42c4caf82be1bcc2954ca98b361fc21c1c01b00260e0a642c8f30a8621da641c3b32005209e1d88eee8eaf209c3ab80de9903320421d83e307c232042178db499030f8c6e084250bda179432a83e10862))) (q (q (ReplayFast.packedGroup 6 0x17c682806709421d4622d8090894300b46eb80710d6a023c6e28dcf086a189c02f8d050f9e35fc028899d012a37942fd864b10323b9c5fd8d531aae12843a8499d9bae226e11e8db0811f01c43e7808f1afd01c60388ca08f9f00b41198dd680bf00b46eb805f0c5708cc6bf405f8c3a01440168dd7185201c4650889b00d626746bd8dc50c7a017c6f08eaf084a3e842eb87cf19de3e642e0862b1bb9226e0168dd70ea3089c6c6408f8c3a226a038c02d047e375a016cda1005a37143a58ca117ce08c46bf402d80e2341402f8da10c1e34c4088808f0c6219542048c29084a117422c8ca11b9e00b411281951b1a02143a28ee7081a141c03a8f631fe636c41178d7e811f1d44038c08f00ce01c46508ecd9b1a08946d0408f811e36825f3c0511fc5023e0478d7f17ce32846148ff3044a3632047c3f71b1a3b5c6d08ecd04623284022808e9d9b368422e8ecc9daf03d43744ecd846232821fbc21b1b41000600083f69d9307442b38e909d8f010c7eb432d866a0cb409c4ec3835a22ec1c44d0d876a430c6864eb7873e18fa686c3b5049e0a941058d0d117606b489c4d0d876a093c1c482eb1a193ac61c887b50f6e399c3b38e5d031a06da2b1c2b30ac532be2998cae90ef0e3443b48638b0e218a3ffc3530ffd30e638f8c38997f01046ab4941928232fa626c3af189921962c588649d57117c30041f58c1207d2753c61120f909a61c98268987f0e8c61f49b3835626ca623cc4722052f6e2d58bda8ac70e742b14c81978e32021c3c38722210cde1d183369a170044685475b87721d6a74fc3af12d93a16263854b1a3539ce73985ba91b3381c7424271914209c4450867d1d090a9e0f181e5054e0a9434188d89d2f2c3414590789c3716240a54c1583c6305470d8e0f044238ca70dc21b0466386a742c1e103c6194c7724cb183c6078460d821b046232c2015c02b02fd36066c78d810436368a47ac8f50e3e080c47748138582204c83d4d758b2a35d2703c67d04e1042e1c8839f0b3a0f1c0858e069cfb0e543e245fd882a17f2467c54d1db122164428873119e22826acc391078d33b61c88589036d337e3448ed2901b163478746b78d6e41e2132c0f31019098e1328ced04c6337c1308ce29a1f0acc1e048cf87220dcc1e087b70ece30d446747c987221f2461a48b5961a3fb483c48ab8eca2fda44bc1e303ca0ee473e41e78a7e32da0bfc1e7075e22d41d883b30032008c0bf8d0f03c6225c4558873040e05946ac4d0f91560ac445048b5916a079a49bc1e303c237f449b8e24916b0ebc45a4c338d0630cc14582891a1d079e00881e50032079c00f89410716035405746538bde179c3294e7d81e20a9260ac1e303c23052705ccbd043e382a015c1e503ce09c4015838a984714fc611432b8dea0caa737c5a102ce33ca735c395229525060d48e8491db23b44a04cc999920f22132c2631af2097c6cd426384ca098c6b64e6583c6360c0f08d6d0022006410f808b192525060f181e11ade361410d8d9091db078c0f089411b050cae16d832a85570aac47682a4819f005400580ce932b26540e44e358b1202d40a54e17873a0acc8c84e13877220e2704c1670a7237fa6fcc0f31f7d37de1dc80f1039d37d661d849d02be1a0c7694deb811a32526f3c4e1027606fa6f1c5390b75377e2d78dd99cda44bc4794dc78b3232da6dfc539178502ce0598f25214d365e1c880b31f9e1c226adc7230c7d33ae3918cea9a3710541164d11874218fa1f3c24f07cd34361278e9b07cf0a9474183e704f51d5e3ab868e9a0f0e4465d813c9a07140487284fc8ec7068c3b183c499f7399c72e4cf3873e33c67e081c899d70e8447d44e38b0e0514271478b82ce1e2a2fec8411e950fde31385fd0856192a01bc03707ed004e04f8047002532fe2c685a9037e070485e883903a6027c0094a0b8c721c4432f815c89b7182426d8a0a8c77197c31d85f6996f15fc2dd4caf898216642884ca7809631242038ca38c321c4a009c0131cdd321600991f09903004c70b4c7f8026477a63ec0131eb531e60098c7c98a3004c8c44c2580263b1a606c01321e52da60098b6897c3004c899469d80261a725edc0131db92f1e0098c0c977f004c68848f980263c2a07bc01301ed04a6009812891e7004c5ed48ed80263142471c01320c51a4e009869291bb004c85d48d5802642c2466c013215d23060098e9e9177004c82f40e38026038a45cc0131fa522ce0098f06915b004c77d48a580263b320aec01302b917de00985f6804f004c013489b808a1144201489580ea073419e8ea488030114200434788820d1c108489386a23eb2446c3571f7106160208069025e0614780815a9117120457148898bbe1bf243dc013217a42ea104c39f0722160c0dc876704123e3243bc35d1d452196263854909f9218e0a081b490bf004c1da824f05c639d407d81af07123b0c0138cfb227520f620f8fa4903b0e14188475583d609aa2f9c013018a20f22cbcd49192a062469443e78026185c62843e5801e3d421f1c72316f5017606c8c78804b0e341a8896280430d3c819401b85a20f22009c01b002630945e388f28027004c61288f28027004c44480210a6200942f9815107cd009601085b111da207465f85970b5a225444580210a620f8c4328863071a227c38587b48043) (ReplayFast.packedGroup 6 0x103c75f440d823a345a008c0111bbd102e0088ec28027004400943f7802218ea1fac01114150fc60088dd8879b004443d433b8022217a18ec0110be50c0e0088c8485fb004464042c7802231fa153c01118a10a7e0088c2484e3004481c425f80223032120c01116d108de0088be08467004434e422f80222f6a115c011178d089e0088bbe843f00444d941ff802223e207bc01101ed07f600888f283cb004447141e380221a4a0f0c01111b905fe00888d482bb0044466412f8022230204bc0111175025600888a480bf00440ae402b802217da013c011004d007e64581fe80333dcc3874011803e39941138011003e17bc3f081e10bce195421286530d7a04146b680191b36367422e80971b25008e35186ad1c61007e02f802300221c74138801f00560b1c42b88970456223a02fc05f003e23b202fc1fd117900ae00f88a7056209c2011c011079a00aa00cc1e303c2449a008c01103c6078447a8d808023381c0bf88bd0032381c0bf80110046007c49b821f06da3b441868be902ad006600c8e0702fe172404a40199c0e05fc00c805f182a419404a405f8bde179c25d401f858a09c200cce07025e006402f836110e5006670388a10022381c0bf836d03ca00640f181e110d6007c63c83991da20d3c09782c50cca2212115c36b076a0a9a114c535033d089e0f081e31dc9087e69e81e303c21a9c49b8c151c1e37f42f785e70032008c32a8f6d084a117c22b8e271c5e38a426d80650c5e1f0c77387dd08223d846af85051f0238da100c3ab148907f646c817e825f05fc45e41198b523cda071cecf1cd2396a04ac0951179026642d8ce6812b1c8c477408f90b62e3a03cc2291c2a380c10f8cca80e3057c62d4063898e1524294405f83c6078460d8cb11c1501360fb8c7c806f0cf419d838a806b04ac02d872e805b016c04c8736800300d46eb802d1b7a10f40388ca1006a375c02f80011bba01346c6806b006e378401a8dd71852170430b8043238a368467782011af609d411e86431b62371417e83310bae310c14f8d04806f368401a8dd7185208fc113823d1942363410b8db0800300d46eb8da1047e089c119823d0d5e32846c68d7f1b6202546f28063006a375c0168dbd1852085c6f086230002371422a8036800300d46eb8623005a00046de406380c63284038c035011e375a031cda100c601347eb8d8c80c700d46eb80430c5501561749084809b00d46eb82271b4100de1f88dce806b00d46c6823700aa0134650802d1b7a18440218f9b1b8a00dc6e7845f00c634c40388095012219546f280670c622fc468285471bc101c60268ca1006e373c7e38d5308be015401a8d8d1b620d2418e8b5680c700d46c68ff11b62088c6d04037809a32847cd8dc52022078402a80351b1a00b46de853100c634c47f88fff00e23794282852b0c0a13644938069025e32fc3e688bb1d2a00da031c04d19423e6c6e28055006a36340168dbd1d7e1f3474a8063104900de01b8cee80e336c401a8d8d009a32847cd8dc50c5e3a9c02a802d1b7a3ffc6f284d90a8a354c3a48bef068a30b202ac02d1b7a038c01a8d8d046e00b46de86111fce109c6e2404d806a3b3201ec0791bd100d60268ca1007a00d41fb403d994204646d04035809a32847b18d5300aa00b46de843f00e200f4698803b010a1d1c74a8bf11bca199c01a8cef014208aa01ac02d1b7a00d41fa8d7f1bba19f40fe4071809a328401e8d31032606246d88f631aa501360168dbd007a34c401d8c291f1635fc02680711b423414677802d1b7a120c12f8beb02461d3c3e380351e9e038e21d8dce80e301346778c291f1635fc0358c590ff636846f0825f005a36f408b86ab000a371422b8f94809b01ac01f804d023a022a026cd05007e01ac62c86371a2a0ed401e804d00e2371422b8fd901c501c66a9805b005a36f46148f8b1afe182431b8d15063601ac01e8d310812109c0388dcf08be0242038c5070a6d01366148f8b1afe3d8c026403d8c6e078c614803d0a0a08bc6508eab00d634540208fc51b9e31641da8507025e0cec80a802680c712042418ddd0b8233ba01ec0711fe235fc01e8c5900d60904650403d805a36f40388ff11afe00f47b18d530c6e08bc6508eab0c02373c21284571b8a018c20687cd1d2a3a2c7768ddd1bca1f84186902f06d908be0388ff1045709046bf409789023a2c3518ef080e301c41fb8ca080e330a47c58d7f009b36c41178da0805b102c650804d1bae00b47c28d8c805b3684016804d1bae086c6bf8ff1044636c2026c04d00bf35fc1198da0809b00b4038805f084a10d46e286270816328422d8dcf009a354c3ee87d3103e2d4435a8da0809b18742058ca100be109421a8dc50c4e00b40278c29025e01a475a8097009a363404581ff04020414459830307160cf444a8c431a0a0a14873404d805a08ac0268db0886b102c650874b08a2017c6eb440b805a023c6eb82411afe3fc41fbcdb104763682120c2311b4108de1fb8d7e811f08fc6d04071813a379202fc02d00be36c40268d7f0472088465086011b19013630e804c80bf090411b822b194235fc7638d8c805b36840168dd70f9e35fc038808f1b8a189c250850500be373c21a86b508161f4c40f8b511bca025444d405f80be341403880670f9e35fc028875089431f3c6bf805100e2)) (q (ReplayFast.packedGroup 6 0xb047318c0289bf0ee474e43df876616bc6b18e6c87bb372c33e86c30dce08ac17e864d0d810c8e1d681a71cce211419187aa87b3460c6b643758b120eb470d8bcf22390dbe1c08cf8862314c48ba419590ea1d1c2cd84df06ea160c1ef83dd217220240d286250a6221246df85430ac223ac46585530c2a1d1c1ba858307be0f7426f81a50b361894311876f17fa22c485c88091b7e23ac29883d906de0eb41d381b7113222dc09d8195031a065c0d5817b06c60b8c4638f5d191a358433a83108c2b22fc3a3859b09be0dd42c183df07ba42e40d286250c461dbc3db839107420f1472f819710e9137e1ba87470b060f741ef859b034a1ec43f386230ede18c430a88db0e3a0f645fb88a31a46372c2c886df11c2158426f46158c2a1d1a31dc6790e1918c63a38723117d188e1ba87470b0606941ef83dd0b361592302c6310ed517de26391668baf0e7c0a545c1899a35c2287c39d0bed0dd6287837511e113ee06481c287b716b40f081d686eb221c1ba83db0ac110162028c050bae06ea20ec60d0c16247a20dc42104590f6e1ba85c110ea150c46585312116107444c909d21160f641ed871d0e3e2fa484888f70dca13ec0bf841b1b691706475853910e9158643a853f11c1154e38b87190de61a0c302441d8b5a131c0a4814f0a5a15840f08027083a1702296c5ad098e164c0d481d11d223e740f043798b5a03940e885531d210dd61bc88eb0e8e221c1ba81d30a5a226230ac71f11ed14b646d81a70b2a166c1ec83df07ba160429687b10e3a1f5c84886690c46122222bc0e503a10dd63a388870c2a0dd445f4405809e3984202891e86eb0e84391813b0b2a166c0d4837510ce115c46884c70ba622bc1ae8d5b0f6a1ee442287611952067c379815f0b563c8c2978475084204ba226c1a91e46425c23a812e86eb1c8c2cd8581095a11341ba88530ba221821bac59b0e460d841ba4615a116221a22bc3d907be115a2e8c5ad0ba1174e26385930ba61bbc86c815118623dfc28145db82be14ba2ecc6fb0129175e624891e823706ec2ca811b123d074e2d68c8307663a3c845801303a5174e2ca84c70dde05442a585008ba3165407981d11d2242f42a9c0bf03c114b61ef83dd034e16743124507899e05cc0a38fda88bb3b24072c0eb01ca009a22bc57f09c21fa4774437986f221d2228c44f076e164c0e7809982e20262227c0eb214911361ef83dd034e18921bcc44f02ce113443c816910fa0edc87a437587be0f742dd8379100e0dd43d8444d889e059c22688e1113205a40af88b71fba422c0fe807308a10de61ef83dd1ce60de4312445187b20f6c6da84f51b81113e2278747110e166485e871d17d20f6478a8c190b6e18ea227c7470b320f6c1ef85110e7a202c2dd858111b506f609781bc87e30ecc1f8444d8a1e1134441844f09aa02762ca8ca70376013c04e84070c2a247a227c4d50a0a143c1ec85551b6d11362eb86550afe167c26a85050bb60f641ef85d30ba217641ed83dd0e5e141c31d87e709c2137c0a181890c4a1c7c38a86e1106220bc410881b0ce2115c29684250c9611742268451089e335222ec45d19a21164669445d88b61174728452d8a1e0f6c2a9852d1ca6334402284048a5b14b466c8cd71f06002c202452d80da3a4c29644578a1e0f641ed84570aa6393c7258ccd00da3e0a22bc3d90ba617441ed84250c961d2c7258ccd08ae39323a5c50f0aa9175e25685d70cab1354282850f07b20f6c6108c1d0e9630622ebc57f0b3e175c1ec83df07ba1cbc3f3880709be1b7c3128bc90e3a2fa432a474f8e460f123a5c44d0aa51d1e28788f08baf143c1ef83dd034e16842eb873d0fc615fc2c288d68e5f0f7c1ee859f0f61141e1ef83db0a0d143e838850e8b8f1cac2e3450f8a1e22fa32ac85510fe1e5443c463b87be0f6c31d462b81021d8a031c5a500c5143e28788da8a17142c5eb45e783c23f22287c5e70c561722283c5070a1d179e2f388f68ca70c6c329462b8caa179c31546558e5e14c43a38655110d1d1e39787470e5e168c47083dd07be069c3d887e70b1e14c41ec8de68e5f14c42a488750e5e23aa3a3c58511c11cde036808c8e5f16842eb8ec50921179e2f384a711951abe1c8835d1f462ff234ec2d7207d1a4e2c688ce8c5718ac44c4667882a2002315c11911ed179e2f3862a8c4f0fec85a45e7901a189c298854f0bce1956470887507b20f7c2c3814117da30d22f3c54d0bce2264475888712820edc45b86538e021bd400043fd882a08b463a8c3b099a133c35e8c4504560ff40ff46438ad2346a31dc5070fde1442318c7db091118ae2f388988c4f41c445f4623815a3a4230ec13b0dde1ff22f3c58d0bcd18462f9860981b2072c5ff87790de6213c6078605882a3e1c89145f7857e40fa2f9c4151be917be0f582428bcf3b6443a854d0a6223ac2d085d70fea1dec41545d787be0f6c0b385108b8316b482344e589ca157c27340f781ee075a2a3d0d90dde31da2a2c2e3200a0c5a29bc593025e140a294ce67108a3a5a103c3a3040e0aec148450787ba0f7c3d644db8b2a458a1a9c4db06a60d5c59444db93860d444eb44d980e6200a25dc58d0e25026618e8e90811f023c04c44a18b5209040e943c3871e0f0a0dcce79037110d6013815502b6030c8aa4411a08a2d7c848440f80ca) (ReplayFast.packedGroup 6 0x10e408688950d4216c433e85910e261bac37282fd0456107c856886b06ce10d48ca8f9109e6369c6d68daf1a52369432d8427090200ec00385cc887346548e743fd96063642086c025124a04342cd88750b7620243b38973087225c448e894f028a33b2086c025021a249444a9195082a226c41088670b3616ec40388091cce1d9c1fe4867882a24942d583a103661a0c8918f351e3612742ba857900de219a410d195021a208455d489b8cfa1a6434b8e83093a012478648218a6210542cd83a10aa6213c3bc88211bea0364586474d8a6210548d8859d073e18246fa43fd87fa1d344fe8c5d14310ff653b8c5d15e1043601283fd02b204348568367086a34a21fec3fd113342b41b384351b650ff644a8025232a0ff444bc4ad16f50ff620a81ab124a16ac1fe83a1179206cc40886830e863c6c24e91230aea219c0bd843500350ff629883fd02f60e8421a859b095a154c4288743078a04f41c68a228e9b39f43a6814516e90d0620a85ab07fa078407c8e1086733d2c68d8339068236cc6c782231b4522562fc881a8917122c28c4439922a40c44a5442b887222542158cfe912b370c2228c98887336d46dc8439192d224e0d68fe0911f0d9c21a90ca910f1b5c29748618b562182086c10d1236242409f894c910b11a4231860f080d21f604a811a90d70d9c21a8da890c32104297480d9fee247a21ac43506a70d4c5a54787a15a0d9a21ac353086918ae0be8175004d17e625b85f8886b27341ae8b22841f12dc2568b78804b165421a81a90b6200942638bd91072083c2988f2308e611d404a841f045a21840f0892c841f00942e984c7110a165421a81a90b6220e41078f2308e6025420f862b0b0224a43c388608c572f2426fc87d1021083e4068025886a21d421a896b110a16c45e4880709be083c01289570c5625244a7892d071a14a479f402597920c6c012894f071a220a107c5b110721b9c26f8885086a25ac67586f30b2a06fc7488147061a0c3c061886b12ae05f41a48feb041e0e043a3827c90d72434419892c89bf221421a896b179220443a184df10d642b44ab486b87420d4c3a7838d129d137e442843512d62f244088743074206cc2d8850709be255c5de83b703fe03f4065886a89bf1a0c4868e5b09be0ae44a44885886a2582441c3a1100e204486987430e9d21fe1aa890090fb1d0c4b0892d121a3adc4a7487b8ad23e7a43ac87512e521e6171834c90eb14fc48648738742356a435c1a910d606ea184c3ab061121ae0a6883911660c1c1c540f7877203da055c56b0155214e420885290cf208c429428184a60a0242fcf5922e9214e116852f0a6220be3798cea8e17208c29741f3871a224a012ca7f004a2a3a061c0c303e518ae0d4824f076a0bac315872d17d2424433f86f08c5719f434b891f0c361bc229ec67d1d0510d6429853d086a1a9440c912d0d4a0eb42ce85b10c56466c2dd88fb036637fc06c88070de61a0c0af8fa51eb21c2a315c531105e15a474881bf232a10542f9801310bd10d61d684350afa15fc2c08e91037e030c09d8ba1098e4274097842110c214c44f38b3517220d741c6862a886b0eb42d58867098e164c7898bd9037e10d421088610a6223ec0388dfe90cf16ac1d6859d0b62215c41785bb11f637fc40386f302be2f947ac852e905f14c44308415232914f642983ad0b6220bc352912d1576431447d81b31bfe3ef4379868302be03647d28f590842105429e808d115120be417858116f520be1d685b1105e131c2c98f1317b206fc21a909d0b561084430853111f637fc379815f216d21862d5822d1e9a1492417c3ad0b622aec42b882f11f606cc6ff8fbd100e1bcc341815f01b216ac7d28f5917c920662bf858117411c2e2d5859d17ca1c2c2b484cf0842206242fc52b0de62ffc06c8c3a8a7b37442f9853c90af15a42678e91037e032c0ad485390a6208242ac99b0c7e29fa429c80d0ce242b42d681a90b62165483384cf02e60744411852f228220e65f4891f0cfa1cb2406cf1317b207fc40648319046316a417c59b095a16ec5ba853f139d20962bf8581154520862568aa8903f12ac495481b9bda25c240cc02701863a42406cbd90a5919c6283912d046e07fc0bc81e1116619c2401c9f309a22cfa400c81d20920c623fec6d92016247c3fac5e322d91fbe4f8853f17511e1638f8bb6803b00740988ff888ef11dc3c2891e8fcb46645da421f8b5e3fa410f47c383c61b1a33ac67520ca1f0a3f1c6e702ba08ac81a9131082e3d5c0338499037611d414f47dd86ba04fc86647db8c3e0b1a3e9c2af041a04a23e7c20b055d1f1e1dc89408f872edc5d184af12ed19d633a8bb48edf466430a41b9872206e23a8c53f1d9519d633a897683e7032c01341f183e207cc398474b9d7637420d0c07f06be06823a3c67f0cee00aa39dd1990aaa38ba399cf3b1a511cc638b85dc849b093439841958126329201ac195006900b60ca802c801306540044731832a1f922eec1950bb91cbe0ca87308e2f065439d46e1832a1cca360c35716cd19d62568ba28ce311d489a42278482089a104cb3d09a2294a08bc3571895042e10481170215119e42c8467189919562c781c1037e011c250c3b70942027c41c464ba116004c74746318b2a348a312c66507ad188e87b8ece8c2b15546e845618742))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46e40d2821091b70574387402591ae1294256858112c22dcc0798bbd20021a0c184802491b30eac012c71d10ce009243fc71d1bfe3ef40af80d910fd235e5c584ab16f523462c0857f173d226632686c88e6316ac20a900110820fd429743ef85a6304a003c5b1000e032441c867d1131046e097811a87db0fbc1f68730913720e4064889998aa06ea43ec695054e210e04a87838d76247a226c1a90b2a31c424e844d083e21f239bc22b045d1af620a85cf1131198602a831c8cb71e0c4ee452b93fa2ff453b45258b0215fc4ef451f856626a222ec5950e5a42445f486130d0217c43308c71201910e615c8c1285870acc16143c98fe630d2143c3c9050e38521a0c3911f590a8e3cd85dc84230e5416d8c16841f048c09380ef012102ae2d685070156031405f80e503c20742055c5ad0a0e083c22e81e101ca02aa107c14d0375009620a80f306820fe4012411397ee24ba055ce6d070202ac748410385ae24e41658ac0819f0f3439b40618bf216ac06784150a3e08440898d7d1dbe018405383bb00ce02bc79a86950d761a4405282c718be15a48f74061819e08440898d7d1d0a17e46b18925020645f40ab8edf01b210542d5871d0a0a10e40338f351d0e0a8c295853108b6117c030893d12be466c107443998c2257c43a8c931a4e351c44d81890956241a108c51f019e10542d581131086084435e86bf0c9a10e2108c5f9014e3d5c20a85050a4a116c10889311b0636546cc8ce31956364a030cd831b2a36646a38ce31b26018460345cd853e06ea089c51f019e1054421849d1f621a5435d8691058d034e0898c94819f17e442180d30a3e029c88985cd019e47422e6c595217a3a44874808c8a3f0d9c21a85f91262364220ec8a720cd034e421865b01a50f3601f912a81a70f340d588430bf210d41b388d70a3e1afc20e80d31b2233948a98dad090a24d220ec5ab0b2a247c20e87cb0aea12342e6852e8f9716ac453903a8a3f235c1e685ab0b62147c46887cb216d235e1e685ab03a1147e74c88d0879b210c32d8367086a147c07c85f9079a034c8a991d08a3f210c32d884302f216ac2fc88d511a21af41fc849f0e7e147c23a8bdd10d6033c8e748d59d323aa434a849c91a30d9c0498b7c87ef3cb41fb433980ae0ce41c448cda13a24b22fcc8cd000e17e4050c3d507ae0e0433e80a104fd11f6841847c919b001c39485f891971a0c80048bd808622f2460c55b0b563d6479a912320023c6c03785750e1522fe0d990790756248245ec041103a344a45dc71f12f5226e4858955106624aa23ecbbd08fa226a417c639105d206e20a85cf082a16ac8008175108220ba2fcc5f9103522de38f89f690cf14c40d940a18cfa372c050827c8bf3001c43383d5075e0f5c2fc91948df31c7c55b432f8df21bec19746ff8dfe14aa2fcc36907ba17e2458c53f174122be1d782ea91531c44386859121550ce63348bca865f0cbc19c48a78b223c8a452c385027222ca451cfff050522863198f8690ff10542e7889910fd19662f1865891372ef487583da8dff133437f44ff808a010427f48998b5605d424e88410a5e225e37d882e90ff16ac24e88411d0e14ba0bac4151f6101560ba80548d3f16ac24e849b1f0e11cc34f4867800e1ca42fc469f8c721a7a42dc98d0a7e293242bd13704fd08867078e33044237f20d6c0a3093504260d68ea0819f042463280cf2235084674c908320ae084484390ee905f198c34f482184fe185c13d4461898e215a19ccf210055001e2d8800712ea001c25683e284470b6c09f9158821b1c7c5c54007800e25840038896804b11840228468800f088c0038025185639d40868338804b088c0038025108614f434b81f70cfa2f2c7868e750d323242111c82f000e20841ee8007044620bc2d88ed10ab520be003822310420094086867d23e6029c29889190b62156c22f83a103661a0c3624821804a04341118531123216c4421889d0a9616ac7ac83391b4642b48d6839f233637fc06c815f10a517363198ee286730dac6d9836110fd088e00385cd23e6173426385b10e5a22747a583391a363c7c6c7836b1b46088c6d945cd804a043448c8875105e043443a8dd10b9a208400385ab082a3d2c7c38569099a19f424c87130dda08aa410c0070cb7024c05345cd821a21d44218dd08a4b10540538fb30681043629280070b9a196c0868583021614f433e80ad179639d41d08e050295196e2e6810d02160e8432d869d156d196e25b8aa68c5b0cfc1dd45cd8bf243e4292c10d072214941d083c7057e12b45874525821a1ed43db87bd108a1d9c3d9902b074204342c184b30b362f245c885310aa5137e0f090848873396478d82c6821b00942568a4880530afc3164007912a001c086854b004a00a426f84c70872346a26fc54b098e346c20a817b11320d9c21a834112e200341fd905508c236948a386bf10b500a644a8007021a152c2638d1b004a00a421cc67d0b221c4c37586e5087100a608680070a96131c2d584150a4a346c44a842509aa43e40bd8f1f11320d9c21a8d85068212b46d38ebf00520fec3e68fbb1b49001e012919512321734003859b09be16ea2e6c007021a22542d580250a6219f42c887130dd61b9417e841f0872411a279c5830b02292221cc2fd083e08ac2d5822f113600ee0378f34800f) (ReplayFast.packedGroup 6 0x22fc03886831242243c80091231e363cd417381a90aea01bc4184079800e16041fd80190226105409a859b0b76201c40480710ece01e41d584fc80f3166c2dd8415100e211439485ab0366154c341900122463c6c72c86c90d8e30f42bc864d0dd2117c0bf88db115e404c1b48078826b1ca42ca81bf0a5642f442141138e5210542d58d231b9619f41ee85691e363ec445486cb0d06036432782fd0daa14bc0af81c7102606ca00cc4ad07f6001c3ca85f9003214c4183887480331e542fc81d3076606ac2568729082a16ac2c0859b0b76201c40488450ece044c1d582e70366154c37986830a9640048918f1b1cb230f42ba87110e1e00641c5870b0cf2403409a82ef06020f4a27eca5d17ee27e21fdc69f112901c64228e670b5617848718bd70aea01c2183c4c71e963a142c881ab076605cc0bd88a718e211d412c81e107160fec31386db060e13f240dc9e318151a7e0038795082a12ac40d85310d3e036443f83ab075a29ca43fc5310b36154c4278779161a2ada40dc4ab0b361e542c085bb100e21ac55b4813875629d2144ce2f05160a2469086e91c31044e08989108c4f1644313465ba32e196a3c6c4ab095a242a3a8caa709622a723a7c18b11011d362a18b90853b0d5c14e43098d220c2239bc3a10e9d158639085608ca71c84409401f8c2e007a28dc5831d610fde28d83f68c7706a48b04223872a088a23bc04908ed18e62998dc687bf1e541ef440f8c5e103a2fec3af1df91036282865280c30e9c030432b8e462242143c5f90ce906b6394863a80cf019c206403d977600f2081c39f132902ce1ac8c3e80c305a41954025872e02ca003c00707c6009400381ad10a2040c03089e715522e4458784b30a860a1c4b88a490a5620643c645d98cfa1c4a273c6e50dd61cda143c583072217920d6c061000e00941f189e7172212cc2a1897101e617445de8a490e622242081c061000e029e5c884b1174d018600383e3004a001c03084150b560a1c2ca80a70bf2358c74781ad17b9029e012800700c2040c143852b0e9a2aa45878819014d0a1e5548853213a2492081c007004a1c9400380250b62040c03085fd000e00942ec81a9050e131c2a584e722c23d2c31c848f10350a1e2ca885115522e8440c853f050d176603085fd000e00942d88751098e3a142a585911e961cb46158ed118e2340c2ec888e8ea321444928aa9174e2c3c5248ba10b3a0b041c8875090a30e741cf8a6e80c3009400385fd07c6214485680610e62436a428c5d11492160c42847258e4a2e9a081c5f90e5a040c6d148559f5241fa081c10312691cc61ab8b5c8bfb001c4f3428790fe1cc2003c0250e46160425684a5004a0a1c2fe88cb000e25a458583a115420c443b388550a62465c29585f714821ed472f8197027921562f280a707930e4452040078bfa16042568025000e214c4964007804a17f446582870b02214c1d0858114ea0f24504852b0e9a2f24408874323d621540038a6a879316047358e1714fe29ac8f9874d07922ab2465c4ab094a2e6c2fe84ab004a16044298ab690cf167441981170a7e0e345d885d3168502a605482588bfb17f414384ad094a009443391d10b0203cc2e88bbd15f229045858b57072239ac70b835712c62cb456f91f3232d219e2c084ad004a219c2fc83a1129224ec2cd838f056647ac76588cb0f69219e2c088508bfb12ac2528b9b0b0212ac256802512f603cc5de900107421a0c74388670bf90a1e252828713b9232e2988887908a154a143c581050e00944cd88538742084484e874c90a310541d085ab01e6400424d88530d0611d40f081b3011214c4231804b02410a1e25289dd109216042568025136e24342cd83a1082a16ac0798bbd02ea400442986830d221a540bc88d90e32236c46a885106ce10d43a182871a3d212625589f687930f245e440ff900e204429480fe86830d5c1a043118b3a21243b9880917ae41e48718b0d0b761bcc341815f01b20c4243ec9cf095a240a435c3ad1195210e20a85ab17d242443f190ab1fee05fc7948271110d00960128b7a8f1b0f8c053452b8b2a06a4638887d09cf425c0fe844c86131a5442140a7875616c417381b31f7a029c6ff4025894a00945b940a78d0603640af86f3093a113442f4025804a029c2dc852a814f029c012858113ae235c18490910ce616545f481a90cf21f8c3e585750b362c2454d83ab11961e343f384e70a9602547a586fb10d5139e2ca904115b22ca41c98b09212219a45f486df1702050c27384832119176e2ed819e8fc7424433986790b2a41045f485ab0ba602743f147319f7a37fc06c815f0e610c2638e852b15360eb410840a7894a2dcc46b8025094a1604053859b13ae2a6c1d688cb0eca28ec1848bfd1651232e20a85ab1cce21140e581c901b2057c80088410d0643f4297430987ba46e43b28e670396072406c815f02ea1cc2053cb730e3a166c184852b014e0eac1d68a6c8a572aec84e8a9a814f105438e85ab0b7606cc47d88071012202c34186f31cce21143b38761200244842a980d90aea152c0e5852f152627f4295815f028238340534309935a264c1d5909d157608467de81b301b2232a012cb7b095a25842528b7301e62ef42e8802511ae16b40d5841502ea400442090410cc61a5446d830916122d2c51d8b2915b2)) (q (ReplayFast.packedGroup 6 0x1ddc3cb8206814b2b8c12483ab075e096455481ab0b5a074c5de8a49072e080416c84b307162e4420a80a484b30ebc5718249056a0eac0d38c5d01b61dcc3bb87670f2e426c1488a49040a06a42ca909117d219cc33c8259189a1bec46d425995c62cd43e5915d08ea0b647fc4201834a1db484d40a98056006438f8ba7000e3d7c01580190b361c742d88aa90b7208040548ae305622e847af8aa913ce04d4524862102821d94733886b21e2156c5ae8d390e060562054c0191742279c003871d0c62348c6e5867d14921b2c0a0860d01522d7487881650eea1d8422640a98ada00644f3859b0e3a001c2d883af0e060f4459a832f01521342100c019000e1c74684805c805700ac1008019095a22ea100c02b00321c7c38e8007116e12945cd8795156e080452d85ab082a42445f4904510a908062cd886b0eba1d945fe8b431da21c0c5d88b6d0a7e050425841ad8192231482581ba82eb3d94878402b800e00ac0e9802b0032166c38e80070b6204d40ba84ad00321c7484886790ce62fa42ca80070c6206a4486892d10ea06b43f191d0835b25cc3e586f1129e11d40a18259127e22bc4ab4175a12219cc2e9811b0c760a9c256890d125a253c0ba8f870a9647420bac6f30df6188c4ab413597d216542d583d5026a14ac0df83af07ae42f42ad830d02b63ca48a08f7c820f0eac8c2405d87aa0ebc1b483d6805712b41d580190b361c7400385b10056263c48687951336017408389ab17ee1d9443584a513b9041e4f78d231b9619f436386cb0d2a1a44306815d0de2270c36a903101530c443b2405d9a9a16444d5870f17ee139c02e876480570eac00c871d000e00ac2fc893b123a09245fb8397034a1d941e5837d1cce0b64083892d03560ecc2d6838b23a21054052849d09361a4405440a5814a396461e4107a1e246344ab402b875600642cd871d000e1e540158a09034a041c8d88aad028212945508415035a29ac1248bf7072e1d941e5837d108a1e4c10087030b662a3c0ba8f1b01b21a0c14b83210e3508065358a7f02b213120d6c415155a05042d58d231b9619f41ee85690d9629fc30684d10de21da41af86d50ec2176a083cd091a9a164453f8a6b0e2213441ca80bb0cd21dac3c8908c80571c741d5859b020e08042528a41082a0a242ae8703146643c43bc884f0b6615a478d86830d2a1a4438d815d0de606b46b8802a8b671c4438786730cf21b9c0ae8579845622622aeca17149e28a40ac8143098b408415881eb1a650a2633e83dd0d96215c1c0896c84031644388870f0cd219cc33c86e5012a015c144854b094a2902083c59b0b62041c10084a507e213145fb87651cce21ac878855b172a2d5c0a0870302b20ac469c44c595ca2b7c0a0886b0eba1d945fe8acd0e062b44258c165089b0d640cf43f19a46372c33e86df0d8e1b2c34a86910c1a057437886d506221d943f38bfd16720504431848309c90c46733886b21c6156c0af887a8403166c29f865b10d61d942688bf716720f741e941078756166c6848d4d0b221c4438786690ce619e4372809509ce015c14480d90a96072c3b98767094a2fdc5fe8ac68077046c7ac401980322c3c18881070032001c01d821112e2074c55490ff174d00ee0038019062208440e98019020e25c455480070032041c2fc831104220fc415a824903520eac2bf855d0b62317406d877917fe080442786f30d0612cc3948be900762e344608552807716ac2d8909d0236139c01d90b687e315fc57081d314c642742598ada862300644f383110b56006400383f10899125e84e8aa8889b001c00c8107062211342fc84ef07be2aa2226c019020e25c21f8c53f0e9a2e8484e83f115510c4608380190bf225c41d58ae31492166c851909b0a621d344438764820f006458780070f2a0064554801913ce0c442bf85830afa041c00c8ba718721a244278ed30ef2057c0b28b0d01b212c42bc844d16b21af45c6444d835216ac263909d02361134297889716990c46003879500322aa40038795020e00645d38689092e0fec053410780322c3c00387950032041c2c1857f098a0c44412852b140113164c2852b13bd0c462bf857d0e5208441ea81bf1b460f5c1d7813b0a520d3c3ae85b51ba2067c0b287d516b108462c18a48820f1e5455489e70f2a041c1fd874c820f0c440d383ab0b3614142d882111066468c47d81b31bfe036437986290d06057c0b08c0b22ea11b42ad87ad09aa1b4426281068af3290c84e8a3c89fb0fec10844cd947e084484e885a87f7166c84e811287a726ac29f8ae4860f473c46688748603105403842fd8cb614c42fb41c7926601c203cc3cd0119006600380790e5200640e385310cb61644388870f0cd219cc33c86e5054e015c144cf230456107c45086c8838f001c03c8019094a2c2c39485b1038e3d7c39485810b62166c1d585bb0366202434187670d8e1b2433e86730512156c1538637186603647de8a6117ee27fa0e3c595038e2fa2177c5ab00e22f9420f84cd02fd071e0df8f911ba1046e31d84750b2206a4638841f0842025408d40798032017e25284ab1735006600383fb0e52006403c85310b66017c089c531236217cc1d6860880bf164426387111e9619cc1fa889900bd01e600c84ad07f610542d58581000e044c03c859b0b76201c40488450ece) (ReplayFast.packedGroup 6 0x275a106c6e1107d01ee012807b0f1a01ec0128007041a201c42290790d061294255832113b50bde1a7903313410bbe4499066852f26ac5fb898e841b16742c08007095616ec252853113b603d42f9407b804a044c14c8581094a21f4256885312090096256802500f6230c012807b022622ea02fc3a10eb10096012820d00be0ad2106c4ad041a01ec496403b908a2f5c37990790d06399c58680d921c6057c038803b22e90836403802500f60c0444e402580f60a5c03d91b300f6009410642af876a3bf2012c8071cce21145eb86f320f21a0c871815f0b2a17e46b180070b6200942e982af107a1f6a012c5f91d1e336c84590bd004a056a157c2ef1eb201c2106c07b041a0a5e2cd85810b7612b4183420d80f617e400388090ece08344879129235e40ac504420d80f617e40038113041a0bda12bcc2b1dfa06b2106c807108a41e43418bd70de6399c871815f161a0364157820d076a16c41af8ead06da095c0ae85c102fe1c4c86c85690ace21ec297855b08a61b12089d129000d01ee089807b021a044c03d8723000e129434c84b08227001c08982b5094a0a5c55041e5876a06a412780c91d06208417581e503c63d1217ec14f0292039c076802682270f7403d858102260bf42558b6d17160e9443342fd82260f7403d80070b62079e1da81a901ea343422e41978b2a42445af88da82270f7403d8007032e0fc42ce8581099a106c2dd81e7022614c41cf859d10e61ed4422855305f9106e1cf859d100e204473387431d9e18fc26885d30b62106a268c4350bea2b12266c39f0b3a16042d884cd0b76079c0fc87b50c7e044e26885d30226465a268c52b167113362d881f9100d13160d483b505c60e2c12a8ef30b2a083410582c702ba173414f84b38cf21512258c32116e5065e1ee807b032d11361da82a92166082c097441b908a2f5c37990790d06399c871815f161a036442f807087e3032429e41f9908a2f5c37990790d06399c871815f161a036445a83b503f240cc10590b306da0a7c02a831d038615a42b3887b0a5e156c22a812083f30ed42c98e67108a3ab445a8255041604bc33081c2832f001c2ce85810b6214ac55d88330b76201c5a5903303f20db20c8c391032e146c44f8765032233ea0cbce5f0722146c0cb889e87bb01ec14c83dd021b16c435c810c87bb0a6403d83dd07e20ad417b805e87e30a641f882b487f70e7c31f8a0d104e289a1f8c00707ba01ec14c805f10221d0c40487670b621cb41af8da3069e0fc41fd889f071e0b4c50a43fb941e0b2451c43f197ee04f42558ad687bb01ec14c83dd07e216c4396836b1c0a36ca1f8c5b10b021cb402f836b1b66062e4038e67161a42540c543dd800e01ec2d882990e5a0f4e6158e7503590dee37387c28317201c4048e6721a61d9c871818b036a28ca17bc59d100e0bdc7338a3b178a28ca14cc299000d0da63918a9a86bf40cc403429981ea1a6409281230642425c134c03f012108061cf87c883f3211473383b51d5a438c5eb88b504ae057c3798299041a05742e0817f058e43642b4856710f6156c8e4852e835b0db46d9817d86be3cf203dc07b06f60ad203dc00703f20dec82283b1079e0d3c1ea871d00f6422c7478595027602fc0be86a50c060a7c6538b5f0fc203b40d68531232e021c23541ad8b3a16042dd880b0ec2068c03e812482fb0ec41b483ce80f7069c1bd8007076207e41e7834f07aa1c742c09019035a01ec100824702fa14fc1e98bb116720eb402f866d04d220220bed08b027616742c080070b76202c3b081a300fa3d9a03dc59d07620f3c1a783d50e3a131c2c98259037e082c0be80ed0276106c210853100f616ec03e8ec0835b406412781ac86f7001c0fc80f50d321cfc8008125055218040df432181ea4002188c1eb14d509668aa8f13063907e60fc825885ef201c4048e670ece3b3c5fb8ad083f307e4003429197fa2fdc566425984b20a4415ac4ab156d0a4615a859d04b2001c1d8829100be201c4048e671d9e28cc4228bd70de6399c871815f049e091c1d681a7206621641a782f684d31e7c3c7826885ef1e7c3c78a5b142e28a43368269859209a417b42b584b20ad400342ab81f6135c334867f00ae310462f809701da0aaa17dc0f51a190ad62ce83b10b02017c40388091cce211475687671d9e438c5eb824f17fa2fdc0af86f3159a2164568405f8b3a16042dd83fb00bd0a9e33e84d6852f03d434c9000852b1ca438142918b3a16041d68ead100e12ac2dd854309990a261b18f0484b3001c12c83b101ea1a64859826f8246049401f80d484b30ec4127908e8403422c0d483af0bfa042483341358e3e296a012c59318d6206a00cc7151b99001e0128b0f0b0200640128135000e12b44a441358e3e2c7a003c019004a1c7400385b11ebe04d438e89b7144229d41008ac301762fdc1cb87650ed61da473387910f4243c458083af0e060f4457a834f03d604fc17a820785f60dec36f829504dd08062cd89b70b623534589853f07e1009600c85b70049074e404876717ee26aa054c6c3014b1b9c11586c680572fdc05d8f24804b006438f802b174e02a42fc802b0756006438e800712e22b8c15a8249014a2d741038aa903a629241cb8025040219a416d87110e1a2cd42b586e70dda08ac8919194840f2d741248c5d01b6))) (q (q (ReplayFast.packedGroup 6 0x45140ad42598212056a008c3b70021038e1db821e804b009407184ad12c1087e2ca90bd043e422a071c02501c612b400386750b0200ec14583df000e160412c867486ef2fa415ac74b21150a2e2ca8631217a422c40f83b3043d099e37a851284b300ec49640e3804a038a104c7e90ece14e42c084c10282218c85c847f09c1038e07184ab095a25ea0c7c6ef20b5038e7af859b0b02001c33a8539007616ec404876701c612b448740e3800e19d4071858100760ad2071c5810b3614e42dd8807108a2f54404876700763a7c0718923016a218c6a68a8682c714e475e402584120094003859b02c6063c2558b6d17062f5437a87ff02d2212c593873d0d4a39ec5bf418f82c6001c5f1818e84170b243aa4163841200943ca8162813303c404c4163800e058c255858116da0e9c10585390dea23ea105c581155e3ebc4194163895616c4822859b0b02001c0b18f0520320d3c8c18faf0b76422c403880b0276399c4228761034601f41338aaf116a142410582590aa9058e2c080071d1e02b40b1826780762ada0b1c59b155e23945738b171f5e069c1d6824905ce47548d185bb03661bcc0af816102c60374404868b0d1a0a2c42c878f167a0e4c8ae82670da607c2104c377041200943ca85390b3216042dd8807108a2f545f18b491872075457b4377804a001c1bb87950413001c2cd80250b02082401d83d309562a621e9c581007614e42dd8807108a2f541e984ab15190f4e2c085390b7620243b3803b0956281c5fe901914f90826104837789562e0a104c209074a2ac42c0883309562d92104c59b06ee08241d2c4ab1f5d044e0898a5486ef12ac55742098b0216ec4048767100e211473390e317ae057c37988590956082218ece8f217a007405f82411bed02661db8e6d039e159c04c42ad8baa2a3c37a8d648133113c04c41c3a17a070a153c041024d070e794908a82932f640e1814903f204bc459905c83f303bc0438120804b00940ea8007004a44a40c7cb850b0207e2012c007004a063c8c982a7208a16045c2859b0b76201c4228bd51696007674780bf211616540d483b7089e0c740978303003a19cc40642a78b02001c0c78b8503f300ec54d418f804a001c3ca818f0b02166c29c85bb100e211401d8bd51d3e2a3a0c7c59b031e16042d885bb0fca46fc12c81e581de0e920c7c8070e52368c58c852915610096012818f225228ea0c7c025000e063c0f285810b36464c2dd88090ece2ff407883b9035646e41278e9b165219ec62f81e283cb1e540c7c0250b02001c2cd9129232616ec404876717fa1d9c2c08b85081a00ec5408a77235e062e1da824f054e0cea089cbf715d1038e01d8bd513f500ee1d68e08804b160400380250b02001c01d8f5f0b36464c2dd88090ece2ff43f48b8523722ca433e90d9170213040a082ad217100ee2c0803b0b36038c6df88071cce21144158bd5151d038e2d88b6715622e1476788330ee61f943b38d09100500ee2c0859b007636fc40388091cce1d9c4158bfd1536406453f403b8b622ac458c8b85075e1ca438183d1167e200c1a787650ed61d9c73388450a521e2440490e3161a41e439d85bb031e0a3c6a685ef0991009601d8a2114aa0094504403b8f2a28ea012c3a91c11001e01289e7007600941f1837701c617e40c58025022e038c2fc81130352001c2ca8e8f17ba336c12a80a3055e1072071c0070ab2062c01281e503f22aa45d38b5d0b3a0b4c07141f9804a062c0f28113000e0fc408bcae3071e2aa45ae859d073e045a0f2c1130076001c2d881e70226009400381e515c6062c1d081130076009400385b1155207e43da8e80831700ec0128b7a82270094524802500760f8c012818b0226001c0c881d50b0617e44948a630742365a089c03b031617e4012800712b62b4c089803b004a0f8a089ca350b06426c3b3880903aa044c54841918722160c2ce839f032216ec739874f1bfd0a665fe8b24831700ec01283e30315095e3928b7a8317001c012803b031603c45de85ad03560f7424b418b807616c414c80250e5a2aa412b888f1da224944588113106620445a28a2d0e86062c09e425780760a642d8872d000e00941e982570f6a201c0898583124a28d476883fa84af001c01d85b105321cb41e983b5075a166c73381cb01b2095c12a826e8227167408985ba892f08442cd84970b7614c44588a4916f6131c2c88731074239ac683857b0c3a2cd224bc8110e8620243b391b914921cc409e403d81ea1a6424e8fb7007a0aa2089ca4903222dea01dc03b004a279a01dc00703aa009455480250226029c01d8497096e227484e896b0961125e01280a7113a427446884b0814f1c7c5d3403b800e044c1d880250b62166c07a80a707aa0f3c38e908b069e125c09d84d7196e049403e81a30eba00ec3a88aa3010e096226bc5b1000e029c0128807155200ee1d883d50e3a00ea053c0251552044c0128ba7014e292438f8583096113465d38ae3166a13361649170892f22c424b874c89630eb427e445d94022ff453c441b94922ff459a43dd81e22ef4127875a805719b4166802a86ef07540034025800e0754012407b812e14f2015c38f23220ddc0154025804a01ec4cd43a5810e04921afc9d7104e26aa190c97f104e260a183c767052d01ee03d8025116e01ec39180250226) (ReplayFast.packedGroup 6 0x9400e8019095a1e5445d40618eca01843b44019803a06440cf8025000e1c748488be90c261a0432f85f116be16540b180070b621bf40df80011d7600620cfc01d032200942568595203e22ea0c8c025003a1be400e8007004a12ac3c2871d10561dcc1d6858114b608244078bb11da22d0a0b1c5390f0902a621a83671a91025622781fd08a101863f581a510d1007605480250e3a001c0308095102a2e142d8801d095a25d200ece8f217a103405f8b4b048237dc00e4095800e009438e806117d21b7c84886790b0216c40b1836923262e140b383ad105612943b98b730fd202542aa831517021b9c3be822b0031025684886730cf202545f44163804a1c7402ec3d70cca0172030c163000e0094054871d0b02166c0c885391ebe46e451d85af0eca1da40d287a50ec21fac256896101e60184768886917010186594813f00c22d2c1db81d702be05f40cf41919ebe2e120b1c007004a02a4103816306d220ac7b291b882c7001c01280a9040e001c01285390e3a16c40b18d090e06155418185d50e020ab46b2882b0dea0e943b941638e3a12940c88a091452290441587750ec21ea40308a33075e0f441a781630286293c2c887110e1e19e433980958dca15e404a41918e3a160414887650ed61da473387a50f221e844158a6b14fe0e5c05d813f00c22a3c1d783d106220d3c0c84207970a1c742c08ae9156229545fb80bb0eca1dac3b48e670f221e848788b67075e0e5c38183d1167e0d3c0f5813f0323081c4e940a9800e009405481910e3a41042c88dcb0dbe19f484883d30b32160451d8b81034a05044b7909308f6259c3f643d3804a1c7440a41918e3a20545c240a9804a1c7482085910cfa424400385b1233215540c880a906d2059c6a783e501ae28ec6118b808153009438e90410b22001c8cc871d1b961b7c82085910cfa42441e98aad1412130427180a914fd0f4e6e586df2082164433e909110561dcc3bc884f0d8e1a0c83683fb0e060f4a1fdc82b0ee61fa42c083fb149e457c51443fb90561dcc1d68581101e082459c41918e3a19f482085911b961c7484885b10aaa466436f8a551756050436386910d2a05740c881590ed234fc3f5848109c90fbe2cc8de287bf29cc1668a5c87bb0b3c56c43159652457c5c0415185c605442a38c308607060c1f282e306c643ea151c5b10edd095673a840b01da34320c8c80314a9062e12a82ae8227165403bce8f017e0c0a012c4ad0049006e1b0801a804b00940c580770226160429c8bc910221d0c1d08e811275044e012858100ee14e45e488110e860e840c581131d02160429c8ceb0dea2b42089c02500ee160429c8bc910221d0c1d08e81031601dc2c0803b17c629aa04cc385062901de0c58025000e25dc04c81130742166c2c085b103221ed43de8e67108a1ecc38c8bc90d062d9c3f28ecf00ee2ac20c8c2a315d1044e0c887b70ece044a0c8c19105470e3c360873683232b3c1a08a1081330264012800703220a8c01283a1000e2ba43ac8bb683230f742c085b103221ef43d98bc90fca054461890d90dde12ca0c8c3dd05c616c40c883df15d20e3c39b834f1e4e1f921efc3a10b0233ac0d986f30d062c6426283b50552192c43c43dd874216041ee87bd0f662f241b08a5517be13221eec3a107ba3a0450843dd86c204f20c8d1eb15d1062e04c80250b02001c0c581910a7233ac37a83dd208a255a1eec581032214e45e4880919d61bd41e983dd095625521eec5810a7233ac37a8bc910120f4c4088743074206cc341803b07ba0fbc54687f115fd0f762c0853919d61bd45e4880907a6201c42283bd18720f721e9d1f3074b28cc1048b60832325dc1e990450742166c2c081910a620f7c3da87b70f7a399c42287670f661c6425583a50d062d9452986ef0b223b3c72f8aaf027603cc070850087bf12ac1ef419187422f240d9880710221a0c422874307be30e41fd87f10322280c4198a2e83230644195835715110fee57d834114350f7e5b2834114a50f4e1de85b123e619f436087e50656226c52a418b813200942c0800707a614e45e488110e86062c1ef81a91cea411421c83ef128d0f7e2c083d30a722f244048807108a0ef41ef8c390a7216c43968ed10aaa31ec73a8a2104122c4a1efc5810a722f2440483bd07bb16c43968a5b1da208245d8418b8b0214e45e488110e86062c0d48e75208a10e44a4418b8b0214e45e488110e86062c21c8361065628821e9c977208a0f4a1d2c58107490f4e2c083d305460fbc1b0813d14a50f4e1de85b123e619f43f28bc910221d0c0c5889b0b621f9421c83610656286a1d2cbc909561fba151c5810f7a1ecc1d28bc8831b3fec0474099895a0094003818d0546253c2c0853919d61bd401d8581179220443a188090ece2c8c53f83d3159a0a448f58a2901322bd21e9d04514521f0419542a3967e06361d0859b0b020d741c68e730a7225dc2c0859b10e61ef41c6835d0dba1ed44228ca90c5212ac3db879f074239cc29f85430a721a0c3a18e6b0b6229544738b970fca052426480771562069c0818161031a0a8c1e982df0d9a45a203bcbe301e63efc789807687a71b7431481a7111a040c37b8161106a20ec3cd8f990aca11bc23d85630d1d05262c980c902910a8e335866f08f21ebc36882a2874f3b4430a428b9e52)) (q (ReplayFast.packedGroup 6 0x37c121859120d21332121c15914960b2469341ef9b3e1c1c6cd41e785920f640f58b4083c71c7419440b981722e220cbc13f03d6065c694419d877a450a0cbd0171add02e605c8ba4825706941c7813f04b904a612491eb11a6445205ccbb915da431c05c802b14b102e686383bd059a0e3c094905901722dac55a813d0ba22ed204ac595012a113c03b8302825304ac05ccbb915da431c1de872d01be04a482c80b9073e0e3c16682af0eb23a8c3da81971da20674180855b153e38ba0cec88d16c5065e5128243167504a65dc8aed032e431c1de872d01720e7c06f802b0eb21ed473389e90252079c52c4129876a2cec52882e30251065e86383bd0e5a02e41cf80df032e3b44576838f0eb21ed473389e9033a0c042ad8a9f1ba106760f78b14832f2bcc565838f033904a60d48ef3032d02e61de82f113920e7c1de80df017216244028e6a8173078c1da838d077a037c1ae82f1073e1cb486383c50f6e1e7c12281a9017242445f486e516be1b7c309812905b22f42122ca5714260b346d141e3873e037c12285890d5e078c58e424581be431c43b82f1077a091450e8243162909161c682f1038a0ef40f782430622295a121c72d0352165405c909117d231c483f41ef833a2eca0f1c2c105662baa0dcc0ef004d047e1278e8304f644f408f413d87421efa01ac1a7006904ae5f18ab481731cb418140b1812e047a042c589037100d61c88721074204f43db81df05e9002615c83910b460e841e381e30f6a1edc3dd829919da399c4228789016202e487181cb20f22f5c095805b006a1a34345828d051e1c5c00487450e720c8c36985dd05c207bc1ad82450486192404243198b4629641c8856116390bd62d183910b120e8409e814b0206341c3da80b90256399c01681ca84bb162405d87090ed21e841e5835105b60bd412e8372862b0e141b74311a1aa15842d18a67109a2812183d04514b10c0e848900717d10ad6128905c855f0b341b942a986321c1c60842918dea2732133c58d0b8d095e20a8f1b119d0846108851f13a9084616082b71345082e7478669015a44220f6c3551399078e1d087650ece14a47c641a197ee1d941d0802117bd067e38787110dda1b9c0f1817f0d9218dc15440df93ea419406f4117817634645fb40df81be27d208ac2e3062d037e838819f13ee275c4f389ab01be045c08a89b6822f037c08b866d1d1e02b42b189b681bf275c0d089e704221f1c7478291022e266c056810503520a141af887113561ed43db866d1cce1e3c884826b21c62c34123824b00b6037c3a9820b03da270c37082af02d627320d0c9e70342099c0d081170742095a14cc589223906860d08291859a26aa0d0c117204e068414883070f6d0a461cf8d590641099e16682d711f906864be802b1321067e4fb819f04ce279a0cfc9d70342279c0cf89b7131e0e4434985610b3e27ca144c0f30245099e8268210834327dc4f390810342084212bc9d7131e40fc4864211895e24320d0c58d042206848768eeb070508460cf86930b1a084433f870701ea079468681230e02324404b82ed046508462b9824f0e2609f4066861b055e1b9c07a82331921082638990d90199081e3558dd483fb0c1406641a18cfe1834389419f894e27720cec5a30ac1064612783b52271058e3e089d6822f1c844eb4115909a263a053c0fd03f9006e00d8a230286290a00dc13f02822cba008c1630a720064008801b04ae029c00385b10e5a0dda053c1630036004400c80070b62095c39680a71da224941f788090ece2dec5248c351741029e10883ef05321fcc104403b8766087a00dc0070032006c0cf8ba28037004400c80a702c6006c1d98011043e00641088019174e0fbc40388451872067400c8289161d006e0088019000e006c5d180a7003214e42cd81910abe099c02e8a848037004400c803b02c6029c00c8207022a081c29c8019103205440d0801a822b4114747881902a211dc268403b802200640b180a7022a084401d83ef100e20244228767187211741448a6e822b2a9c52385830075006e00c8aa88023006c40c8115022e00641488007174600443528b350ffe2d72008c1150022045e08a801b0b6e001c00c8ba30a7215f42d88819056a2dec181815123e6045a181caa910ee2cd215ac729056a1c3a133d10f16b906860b3882b0eea2cd44b887610341063e226908a80bb2f540b482668037006c38e8115003201741f1401b822a00640c781630a7200ec1f78ceb10221bd43a18aa916ba0ab400d8970855b411418e429997460fbc408874310e62cd20c7c019000e2e8c0c88f5f16f5045600c8211022a0ef400c83e3003229240038019022a2e8c29c83ef10121d9c72f813b072220443a190e1186a0cac1a7841b16ba063c5d041158032084408a419f881a2d7208ac19f022a0064148cf5f07c5067e00c8163033a2dec00385b10a72067a104c299146906761f788090ece106a08ac16304121c7400c86a109e6292455482911da2059c29c882b0ee61dd45d087670fd21d8439e84c10282218c6578621033a138408a800485230eb44078b34841300641088163040f00640c8419f8e520e9a0c8c3ef100e399c4158aa882c7001c00c8ba2821f0d741c683c0804b011c0874019804a1c8c00c401d871e0e7468740198032007408680248033) (ReplayFast.packedGroup 6 0x3b44052867d1b96410418285690ace03ac059836b017204ac072838104fe03040f0813908ad03960d5838b01ca09440f0412b831a2daa072c13901ca075a05ccfff01ae477413e40b381d630b412880b3017103ae0638c36817309441db85670ad2090445280eb03ad02ce1db8fff0506031c120812a814b026c0308ed101be007482280b3100a0292059c09b00c23b4400e803d208a037c05990ad100a137452c855503be2ebc7228141061a3502059c03d00c2007404d86c305c60edc4028c2d04a202e426e870d04ea389418b80b3066a073a059c3b704421a9c7c480410165063638082ff0aaa077c721406181be0074822871d09ba026c39691f300c22c1c50e819f162104ae171830d02ae3fac0958342814b137405240b3848221e2052c0a500c30eac0308b88814b2c1c50e8b1118c61f2201ec09b003a00f4052824f1e0a0ec415540a5831a00f400e80df01422ad45b58b1d01662ee201ec18d20b2007404d80a5007a06440c6880521b50646361867d06f6372a01ec09b014a0074396867d0d2e07dc01e418d8136007412a9019014905d637790d9062619a402b8c8a8257005c22040b983220b4c15c8b1a814b026c00e812b0d8602e433e80a51b9502e606f812b0172026c768880509ba06b40c68da303220e843e4817483232c1c15e8b86831b28dc18c8a568257007439681910e3a037c04d801d23e6137433e819714b202b4095818d050506b654b8a051556067e1d087c8832f137452c812b17120e8470d41918cfa03240dd88a3107105d61698bac82572ddc4288196813705d43ca8b4102ea026c894832901be00740ba90450256296489f809b0762093c38e819105b62ad419382051a8906465ad8a8b0b123ab48c3412b81360bec00e409b82ea026c0c88b41003a037c691857d0cfa44fc58e83ab02562dac16d81b68323026c0ba80df0f2a2dac5dc8ab503c6097204dc175075e25b40ba8795168205d41d7801d208a037c04d834f07a22e9458e8ab51772296438e858920f635545fe409b974a2ad400e8175208a296406f858922f2096c0c881e317fa1d944228e67075e438c83c83ad161a2f5c0af86f301360b640e3834c813718a45fe87690f420f2c09f839513a60be41be81d90c0e1b3404d865d051a09320aac00b02a906462c48bfd0eca211473385a306521c744158b1518062eca0bac01d033e093c06f81ad0cfa0fc403d914306ce05d40c841ad81be1cb440281ac836f04fc1ca81a513a606dc0f487650f3209f2104c6350939077e76d87e482ef0edc07981cf02ee05c404b828304fe048402188b2833f2e2458e82b922860db46c841978f922e720c8c159053234a478b8a2481db1624735407b9a1a03b403d840b032105d62c8820881431ca4050411f81ea047a095c307003902e6822801c80c329643e48bae803b2bb409580b9003a34247af87290e06037c3128ab502ea2daa00ecb89003a04ac0cf80df0742018482c8ba5032e3b445d785d10e02269c5da85550cca14d4721406181be067c00e80b9063a2e9452c8bf7215a04ac7688baf0b122ed42cf853500c1067e00e83a1033e1c745d28a5909ba2f7a0cfc12b01720ab405581e6803b2e2409580df003a067c5b581df0e3a3b44157417582ea29620efc38f051d067e00e80df0416165409580b9163a077c0cf422b853e422a0cfc0f5033d082e0d482850776077c5f4909121163a3c36c87d083bf0e3c38e828e803b0e8400e84dd174a065e8f48a58803b007409580b9163a131434c8382803b02e409583a1071e0bc412482b3003a13540a88ed121b245e438e86690d761afc16181ef1b3a36643da87b70d1a1a2c2fd87ab03be1b3c397882d0dc5007606f81970416137400e87b70ece0912105c0b902562fa437686e709ba08ac55a801d0f6a399c12341978742037c38e82c30f6e1d9c12280df017204ac1d08197123e1bb4373820b04571654115909700ed082e38e82c30f6a399c1238ab4832f0e8438e82c30f6e1e3c15982490415039e07390b2825704ac576417582ea090a095c197017204ac06f87291ebe0a4c17085910e1e1b7c17a8a2514f62acc59842f581be2964111879d0f46399c1e590f117ee2a92170c2931ebe037c157ca5904861d9473382ae85271ca47af83d50b2a06fc8178be907ae0e6409d86df069e2d041c982db05f21e7458e82490f56069c55a4197832e2daa095caed16822e24149819713ea2dac1cd8a5902562e92164c3930f3e41cc39c42afa1e22ad214cc159149634a2149caed032e460c5a0905906ce36245c4428f956a22345b5419781723a7c5c4828f06da13744fa8aed1682065c52c428f86da13748c18aed1b122d020e7c0f3039d091e2488bb4817302e45dc419b96be37ea05cc19b0f2a02e20f3c701134e00020cdcaed156a02e4147824703ce0eb44fa819b16d643c43b9876714b22fdc5d2419b93ea168c1d886a5205e422c04e83cf02760d3c3018b5f0fc22dac0b2819b19e201f4298846b153d0a3e0f389f516d643c43bb8797066e2c7212ed0f10ef2213c83d8b1c848f079c05c825d0762091c0f18b4107262dac5e98a5911562e92123cb4103520ec484587fd0716091c4fa83ad034e0e4c5b582db0e8109760f38b4116d60a4c58e4245848629620f3c0b92032079a121c62117ee2e720f3c1e71682)))) (q (q (q (ReplayFast.packedGroup 6 0x4440381f88043443c094818b00420bda016c011005a074c0ec402d8396443c00882fb0956272a00cc0090066001c008801907e201ec4de899f071e00b203dc00700220e344f9802d8d4216040e5859d0022041488781af01ea1a644e6818f13dd006600481cb0066001c008802d130226f488789b9003206844cf402d83960a14003801100f6262401689c7003206844d2407b83960044887801901ea1a64073401980f62732004c0090b2a072c019859d002202540ef8019135e26ec4f2838d0ac100660cb80330396167400881050b0203742558191003226a41c680c909f603040d789ed094a078c09740dd802212ac4da40958022275c00481cb075a00cc0d38007002216c407d89b1137a073c437838d0b02071c25289d9029226948f58249012a1ed473388450f5639745868ca920f20b7c16e805b01b905260a487e481f700444f38009039600442c080fb032226ac2ca85b1019219f441c88a309f500260e581a7002204144eb89b7131e279c43880088397072c008800703ad074e279801103a607e20efc9cf095627520ecc4ab1319075e5f18220839700444cd41b9818206e208bc397022d01762cf805c8393196c54f410d821a201207fc0c701fd021617880848183030415a41bb8b561c2a0d9c333065d062e2cd818a83230e7c1c791eb032217920d7c39f034e18e42608533100e1ec42f2919b036633ac6ff846f08e2016c3148756832304a43da418b874239ca06ec0dd0c521a2c0f840e181c20fdc42041758ade15dc12f41299cce211428590e2805b0e440f9802d0f6902561598095090a04a2085c14b07bd039e648826f076a039a04ad1eb11a60252010c39f071e16742dd8e7302160084403410b871e16742dd8f3f11060b345b6402d8b06042c1cf802d03ba0c8a09cc06f185d02ee0d7818a806700cc17880850272095411f803305e2021409c8011017616c400381d707e247cc2aa919903b104e61788085006604e419c8e74827300cc1438011039100ce019871d0022001c05d87231da204e480c89d6827327cc2d885552332266c3808183052206444e64033800e04e426481cb03ae004405d82f1010a34244eb803302a2266c4f381a1131d00ce0eb80110396342400389d701761a940e481bb0066278209cc139039605440ba41398176072c3528138806726244d28033138d072e0eb801105e2021405d8007233208fc4eb81750a4a0e844cd81cb098a06cc47d8fbd05e637fa0e5c0070396160447d829113e505d62cd8011042216ec404876702e907660c187010392353c00089c7063e07620e5c011000e077c0e541f98b32001c0fc41d7800e075c11fd0190022001c110c1c913e504e600882110b3616ec0088807101221143b3822102720a445eb4139800e072c09c89888443265c4be8bf7132108462c185811309082e2198e50840b08ec11f8daa83fb11146db41e9808645fa0ecc989065627420e4c5050e020a440004175852e279a0b7c06b011504ae37f852681ff093c86f40bb85e20754042c19f01f6021407f801102561c7428288b71a1246644cd83a90e0627bc05d89cc8257004407f819f01f602140f4829506c60b8c282812b0dde436465a83130c2e119c0b7868116be17c437e416f86c60b8c1d78174825714141d7836303b204ac4cd83a90b3246640b788070c722f0c4c3416f8a0a399c0e4815f118e216432087f7196a2174220412b86c60b8c0d490450b2a17f4747908b220205bc095846683b30b8c4cd8cf9100e18e40ec81fd02a2263a0fec9ed21fe24220fcc5bb1f5e12ac4f341e9810a067c008899b221e27320ecc50517863ebc25b83e8825717a43fb40ff82ee1c8c0bb801103b2067c07d8085133603fc88789cd23e60544095898e81ff14148cc839d13de15fc31c910f0bca13bc40380ff139a0e441c7890d069e263c4d583150b2a1764064917283c707e44ed41dfa21e27120ecc19f0a0a075e2d8810d0e5a075a0b6c16d1399075e76882a2833f001c0cf41cf800e2e8a0e5c01113c1071e1d485e4837700444cc41b78d121ada0d6c0e90935067e00889f2832f001c00889e102d712ac4f8414b82960b041598a6882972a6415b8a5e81771bd4474403381760dd2016c59d1cce434c72e81cb0296341c0b58033005906460b68d648033270400c8b32831b1c7c5a141778022275a042c0f1010a00443ca89d681ef004445b408581ee021407d417196321034580413997ee2692072c171150502160788139010a4114072859b0722158400889f682731c8c04291f3208a249433e8011000e27cc8cc82e70dea05dc4e64095871e0acc78e40858e460ef42d88139010a1cb4768818d0156025400889f3233215544e687010dea39520c6c59b18a6158452d40858272166c1c8856103620e741de801111be084404289e4827316c40958011000e26ac4c789f305660c7435289cd0e0246642aa86f51c5904ae00889ab1c2e279a07dc011136d03de00889c281e303ac008890c81d7004425689e681cb00444c740b985b60e8c8ae87a6816713a404dc43b088e112466740619ba610f46dd403d8112021c013401d803a026c01e81ab00c2093c2f680f10772302462f83e7054a03ec06380970c7a01d43a380f703fa4342030c03d0f2a0182052c7491bf1018600e803d208a026c06f84dd00c2) (ReplayFast.packedGroup 6 0x12d45d34011802206ac03c88a7023611d404e80a70256053c1ed909906121272095d08b0021029e00880a700f1027603c81ab114e11d4008828f020a37bc0504079802200ec148809d06da01e204ec0110522070a03cc28f002200ec05080791fbe037c14a8105013a07cc03f8cbc813b02741478011020a02ce1e68c56813b0a3c00880a100f210542ca8291177a218480091410f060fd203cc0110b2a0a3c01d80a101be0a5408282910b5a06ac2ad81c900f21c740ad8be9212202048558ff70cf209c43e587711f0e05ec0678367198d01e60e4855b002202742ca828f0076028414a8291035602cc03c891f0bb219cc35d86bf02560d9c1db9165177a05ec61e8c7505d6107c0bf412b9c3a078403d82cb032d01e60e4855b0022037c01d8295051e041414890ab034242b48a0812b02f2056c0408079198d04ae06f801100760a5414781050b5a2f3409580cf1d32331c192808103e10686148801100761e1a059c1c90ab600442ca828f0076028414a82910b5a06ac5f48e45212242ac7fb83670cf209c40bd80b28023004411f410f82820762008c01101420a3a008c293021e06bc0e590ad03aa0a3c1ca87c50eca06947af81e7034200440e741cba15a043c03d828f035e037c1ca87c50ed21e843948dcb0dbe088c09441af821e0a940e5410f81be0a3c14883bd06ba0754856825d021e06bc15f8e7e821f02d408782bf01cd07f62c3802882e705cc0fe41f38426090415c824483c3078471c84471c75078621d843d1c8100a61c88cbb005105ce81581f28163030407989131bf20e040b9817903c2344c05842a99da21bbc15440358ca600d2154d1e505510b761b08b8a85b70b642188cd485b3082c223842f19a5082e225844904150b5e3908b9a859315a47bb420195522dec5248201174106266a88189193d0b0e5f982968313062469742c19a96120c66e42b7a102007215ac5570122108484b85cf108220bc43042b3a2323e22158c36106b22d2a157ce3d090633da0dbc1b715290a6630c84ba850319dc14042298ad63f3209cc03720dd043e1c887dc8173067c05c810f16da0d5c14c850503060ef452d8ab709221dd40548761205a1a9409d82291761043e05c8a5b156e124473387b50ee60e7c0d3897b209a2bbc0d48505077a3a3c84580bf02760ac45d88151025e2d0c1ae8877021e1c742ff82c917d210447b582fd05b21b9437587f702720aba158c53506c239ba0b4cb430286293205cc97b17c625ec0cf82b116da296c0b4835712f6409c1de904d0a0a1c0458f8bb115de1a9437a8b4306ce319c05c42b18a6a130452d819f17c62db41f0805c855f0ed43e94171833e1cac5c5413d82b605c415782c117c61c8415889dd16ae0d5c5cb813d06e23c62158c9dd02b616346fc817305660abc3908be302e20e7415887b70ece3c0415a835714821f245ca42b5945630d45a742b3a17a0de2158cb570e420d0452042af8f2a2dca14ec58d0b8505c63ca829d204e2f8c0b842ad8b523ce214ec29d204e3c04589429da04e26dc15682af05620acc6fc815f215a409c2c688cf053a2882159c2af0ba20ac68138b18853b0e445858b010a820a72157c2ad01be1c8429a84c100ba409c5f18b00855b409c58442ab8a6a0aaa0c8c54d03210aae1ae81431cdd07ae08b81eb01ed0a9601d816c854746ec62c8f42853f34a464a81871aed0a660b3816915190a5e5fc8bc1031230020c9cdad193e064c6974295852a074a0cec07b01f6067214ac07b06ba0a4e07b829180720a3e00e8084809b0e2c63c804d018e447a146c6b30d561ad472b4287887e4372142c1b12291001e0038a4a833b001c0ce401d800e007206fc00701bd00e600380388427001c109427f800e31ca12ec00718c50956003869a849b001c7954249800e12e2123c00712a5091600389448487001c55f4241800e257211fc0071749088600384be8423001c25e41fd800e28c20fcc007164107ce0038b5a83e3001c5a941e7800e2d1a0f1c00713d5077e00389be83b3001c59b41d7800e262a0e9c00713e9073e0038ad48397001c51b41c7800e28920d7c007143906860038b06833f001c5dc4197800e2b720c8c5a30c21063e04f811d228d06361b0835912a1062e1c88fa31869034e6c880d319c905de036842282db001c52c416b891a14620a4c14907ba2e2a059c7710f95026e059809b03fa10fc726415b800e2e620a4c2d705962bba09ac00703cd04a60038b6a822f001c576410d800e2ad207dc007007225e207bc007168103c66358fc881d71fd426940e7800e2c7206ec6d709a502860038780812b001c5d74085800e25e203dc007171100ce23a8c7c805b15546964007800e03c2004c13302b5001e00380eb00110046124902880130044004402180d20602004c009121900666b58225191d00260cf871d0b620084004902f0219002638f8021003204d445b8085031a00242c18b1f1c561e5437c4021801244a400480a1010a004400c89c313ce263c4d589b703d60ac41248116803303dc38e8df100131c8c0bb4007800e00444f34007800e00444244007800e00444f9801900121ca40e58007002207140c182910e0205b46b440199d3e002600889d70022279c00480330022006401084ab13810086003801102d60e342c081cb002200b482280210b02)) (q (ReplayFast.packedGroup 6 0x3b6482680c1007a180477240d7840e366201ec5a7007a115422f8f39026212740ac83130163085c7724015856e1c1c00e800304f202c4334805704ee05fc83880c1209a03e400a80d702121064013813310460492084c4930e3a04ec06f80570b4e04a423181e51e7204943238531004e056407a813102120c4c1cc83bb069e0cc408a82d3224d045654d88ff160a0af40db40d780f204940dc81331046025e11a8144802b007424987070cd2015c33f817f20e2030482680f9032e056406b81571286217417280150626049407a81bb03660eea001c01d01f23d1c13c811501f2007482785a702fe19fc38380e104f202c483880030372025c0f280b7024a01ac0bac36d043902de7a482090ca1000e00e90710e0e09dc13c85a7209a03e400b8175034a1d1c0d0801d20e2413407c8ed9016e0bec001836d0545000e0c7800308be0db453840b781be0d9c21a8183031e117c89880b70439060e24981830b2d05d606f805506ce10d446780791a52129c00d40e18cd2015c28181950aea06e407040b1803a03e47a381b50372037c058801d209e2e9c13c867f02fe41c482680f90e3a1c1c08a81af0a0615d40ba41af835e2d0a08ac707003a41c408a836b100106d606f80b1003a413c5d3827902fe41c482680f9056e1c74383919d168606540d7c16914b616245c5835d1a0d069617682730ff20cfc38041a18aae170a0cac4cb0a05038612f80e08163007407c904f04f219a406f80b102762e9c13b80ad20e2413476c9081014a14c43838a5b0b1206d43b48761032a01f416e81a2832b04ec02b85a7209a041412d812501ea06e40998131021215ec41183bb08da065411a807904223ce43ef81590efe0bc418981f5066235cc1268d6a814b2f8c0528492816304ec13b817f003a169c060904d01f2065c0ac80d702ae2174172801511260e64236801d032e413c5d38279015a4134058801d20e203e44679081040601e438383eb062629345bf834f1c3502c600e819701be413c5d38669015a41340ca8a4d0b0a122405882031a96364c3eb8a0702ca14a45b682fb143d065e43287070b8905fe00e85a702f605fc33f8f39080d06562c48605036905d60ba80e083171aa4711417f803a05ec2d384bb1e72148a0bdc8470532100a0b9c00b001e09940c0415f81f2163407d415b807203da0a2cc97086636d209ec39f0ec504d615881ed13ad04be234817b00f104b6157848119e904a6232842b00f1046635080e30021043e1f580788207140c29b8b2a819f453c82140bb8176455a05fc65506ca3252031c3a10c7e1ed4422835d0b4621dc5eb8063020500be135826d005e092c106406382be1bcc0318674813b41c400e407982b623240878b73074204d404e896902322a840d385a302522b7c1c78b9100f22e6c166856100561d643368b0b14821ed43db80f50b4e41d48458e8f1cce21143c780ad017e2c34871907917ae44240af805b0d061a1c34286f30496127c236812d172a152409787cf019d04b63ec85850f5a122409684c307d904a608c8aa10b4602744b4810f16e6056c8268a41072204a45858561209e2e6a094c09d12d2056c82681191542043c5b9813501ea34345ab812913b9046604e896902b604f408c8b9a821f41c40ad4007800e075c0ef814503c5001e003810f038d04d60ad906505ad02765c8809d00f341940ad40718352169c2c6867100e20bbc2308823091e01e2094c3c91119041e01d807a819f1c042a8800081532f544bb404d8dde435a00ac40b009900460e98015026a00440864071a17a16b429681c303a100560cf8015003a021489480fb0b46069c0948ecf0ee61d9c073823f01ee041c73e81170c6205b200ac01d00e204a40b281c5033e03ec0ce80a906ce3d4c07b80cf02da37bc84580151d49033e0d8813f0e6501c60e2871d02fe00740c581e7048e09fc01c843506ce07e409a863f0f6a1edc3b380710602056c0b98081019e32520c5c71d00f6021401c80f7071a22320bfc729033d05ee16c820b05b633420a7c08f04c62b8a08dc5e3111104065388d6e81f3163400e40f383f63d04053c043024d01e608083b707660e6400880df01e6073412b80a701f2152403c848701260dac2cb40799e3606fc07980df0236419403c411b9e363d1c0c6871d023624743e4897281f304040e68c74814f04040e68c750022040407c80470382013c0208257039a03cc1db83b307720e6406f85ad0a923c6c24c8f470aea1c74297865920ca3a24215848702f646d4053814f095e2dba07ec97b0e42258207cc10106fe05fc07e80f882ff00442d684a308ea179a07ec101076e0ecc1dc80110b5a03cc07e81cd03fe095c267808d0a5e08640bf850706ce10d46c291c7192905fe2d68101039a07fc267852f076e0044116865901fa0ee412b87350a9203cc04683b30732037c78690651d1210ac2438c6102f5029e0538a4103162e320bdc97b122e25944ac8e8d031503e607c84df03fd05a65a1813f02d100a60a0802882570ffc7598ca2820340240bd801101be127478d80f30202095c0958f0102fe024c23e8197034210ac7fa819483430f3c24383fc832f0044395836a82ff419432b41798d4636720a7cb55147e2dc45c9839b031504ae7a3801082372dec2548960814f0e8471a8a40813b12bc5cd40798952) (ReplayFast.packedGroup 6 0x49403e8763071a2b243528077010e155a017c12b0cda0e3c166908b014a0e8409d8e8f015a41d42988203020a0f0c3da87b71cce21143c7826d03ba2ac42d18cc9027a33cc02d802e825741945db402f871e438c83c907b02c21a8c01740ef86da45ba053c0a7192e038464e40a7814e03bc6dc40778b1e01da08bc7072039035e15784850259023e7fe8401024d008e011808e817b035c6dc80bd1b85035e07080d71b69039e09f815a819b033407381170d4200441da869909b5045e0668085022e0a448c1819f059e07ac6b640cd81ce424448f824f05220332027c073009d048612783b51cea0962088c36b026a350c8a9811100ce3402060cc990182325a066c7070199047e16881d505762c2208ad1bb20463d0a011c0e1004636da047cdc9011e36e2085c6431db104262d381ac820310941104079888601e2041c08300f103fe254807881f312d403c40ef887e01e2070c43d00f1037629d807881b310dc03c40d7886201e2063c42d00f103062148078817b109c03c40a7889601e2011c44700f1004e009802280cb18bc032403180620a1a02fc72100bd026e0af82c68133172400e409782be1c4a032c0650826076a00bc01702a9023e21d807881030b1415c824280d738843568e1e80b3052c0858a6c80ab1a840084051810201e2027c635009b05ac211403d808a05ea011ce490d56387a00ac1530099000600a8023069e007400080c701be41c401e8051009e09ec40e817c802b008c00e80df20e205f4000800b002a3164011834f003a031c838904f03ee09ec88f813505660d1201ec001018e01540908023069e007406f800b015e41c407c812902fa07dc01e911f0502105c685405580460d3c000801d01be41c445e817c80a7208c0b584eb01b9008e00080c7054e00040638023008a049a011c01d0002031c827907100aa0a0c88f80f900a60224011836d03d21c1c7a34055818e029a011c0790cae008a01ec03d009e0aa4095403d80f2002c00780530252026c0a9882302d617aa011cda5087a36aa00ac0c701fe047a001c4a700f1000600180010245004e35a818a800b2ec40a08a5a800306e400e8003071205fc2d39071209a413c07c8ed92102049c298871d00fa000409d81330af6208c06f848f000a0d3c0d1875f0ece004c00a801f81ae1aa435a8d9c8027117c32b40058512041412d801319ca36946c88da71b5e1aac002401381be03d406c801280372d0c1ae8b8a802b2e9c52d8ced1715004e16e836115362c243448c6e8003007484080130e0e19fc33b8003024e03e476c81b901ea03bc144838902fe169c83880c1209a413c07080df003601542ab845f08aa000457e84990aea3f441968139067a005413a817d0201000600e80f91db2000c09390810372004c82785a702fe19fc38380e1209a0304838828901de03d400d80550aae115422f82e90712000405e84990aea3f44290862d002a007c0ba4001803a03e476c8003024e42040dc8013209e169c0bf867f0e0e038482680c120e20a2407780f5003601542ab845508be109406f86770e3a0e2408282ed0e8e1914247857b1df20c6c24c84f9115a00041a4834f04020b0401e802319c2120c6c3403d80b233a2011c50d049a103c3e682bd1d2a367c6938bf11b25006e1c483bb06d6037c00a843519ca369469484830035005604c8c788027007400180f91db205fc82780150cae004a00ac12708be004e0478ba70026366c35a8dd280271ab4035400382fe00742d380f9000612ec3888013007a047404b84251e72008c0948f8f0252037c00e80f90e221c7425d85a720e24134827810504b639640848ba7002a057431b8131022a364a098c2f104221f7c3bf848103ea064c1858d78822b325c1128d86821302dc35586b31bb502de0bc8d9a804703e400e80df0b4e3ce476c87110e3a41c4826904f082e114c2468495183e0b1c00a828d0046366a04bc01d01f200f476c80ef0816047400184bb02fe0184411816b09d6155a030c09700f100f6092801d01f23b640098003097605fc2d3904d209e00f4066824f04a6018422a8f3923161272030c0df00f2195c05b806b00c102de32380610d5a02dc21e8d2a816f2d0c09f8a5a80d736e46cc86b309022e9a01ec125003a03e476c8003097605fc2d3904f0dde1b9c376803d119e08bc119834b056900f607c801d1db2049425d86ef0aae115442085a7010e102c24e86630dce1bb4456845f084a037c00e84bb01f21c4436f9071209e0414772830b007a374c6dc8d8b1b861204124403d807a0b7411e86ad03dd00f66d38d0104aa364200ac1af174d004e00e80f9000612ec0098015007a413476c812509ee05642ab830d061e117c10e403d803a03e400184bb023a03bc76c84f701ea41340ac830d061e0a8a00ac01d000612ec0bf85a7209a03e400a80ef0372047420581331db215ec41184f708e604a431b815d02b10056009801d01f2000c25d904d1db2049405284f700d62fbc0ac83f3061a0c3c13e8381049e0d1a009c01501f20074001817f0b4e413407781b900260474205813311263c0441181bb08e605640948633058d005600e904d01f2007409288cf1e0202da001c01d209a19a433f827900ae000c15b8707002a063c01e40b790ba3e5a01ec01d01f23b64060904d209e00f405b801d01f2))) (q (q (ReplayFast.packedGroup 6 0x6603f8081003100ee00f807f010200fc00cc03b0032018201dc07f0095007e03f820f001a049c02180b3003e03c2004c0590012117c01d809d06da0104359806a8077002422f809900fe14c403d80df013a00c61b6804100622ec4033828514b500c65d88b8b1686050c55b8e6f000e0a14529400980fa016403f800902b2411401d86b3013a247c1b6804121561ab475c8e1e8013002403e80df00b201fc082805b211605a4041803100ed020e06f8169047608c404e800106da03cc69a40779a6e11646348d3b047235b202dc059013a0db402086b31b21002603e80df00b201fc00480a52116049435980b700ee020a004c125024e01f402c807f02b2011c0d4805b013e1acc35886a3198a002466140a5a11605a464340839912330435681688013020c004409f80fe0564822803b8076030203ec07d08b2026603a86ca80fb01f43508059020a00c404c906b0082369204cc09d06d901f604e836d00823252004c48f0011016604c807b01be01640c481730132049402c908b024e027c00080d480b301fc04c80df1b360494000809d00aa01ec0ac8711123e01d401d807d092603d402c4099820a115422f845b013a00041b680411a4a38fc71e8e211c8e380435a825501f2347408e80d680fb04940938c2700ca020c02381591e52001c0b38d5d00121aac2478d6680ef03d47384057810602ca011c0790046029404740238046026432b404b800201540938125013e012c02b873509da13dc09480730205015e0258081024e049404f800100aa422c06a8571001e0114211802f0bbe17a405580530d020302025c127024a023c09480570aae00bc0254057813e000402380d50352012c2ab404d80da02f2025c05502d500ee27b807b01be05648ab8055212206c45ee8105000e02e40b8402f8586037a00fc075003e03ec001401f803e03dc05e401f803e012c001401f8076019429886690e3a195c03b8069000603ec02b804d02460494056807d00da05dc04085190916037c236847504de08ac845813b003e2e9c00d8b4303461d7c3b087d90f7203846dc8d11005d038607084890b0a2ec203bc00100050136039804c807700ec32b8077004500ee01d80779d6601dc067811681f7003442340f78d7e195a00ccfc509b20492008d127002203dc00c40f982023f2c5fa40f78462086c130888b196500460088231043632e2078c283029d0076231801c81df0e448e1402f96fe043c5d34007805e001a073c10b000d036e333800681b30424003403d807a001a031c063000d01c6038800681a73bdc00340d18322001a067c2c9000d0336114800681970ab400340c9853a001a063c203000d031612b80068187099c00340c18976001a05fc8cf000d02ce40b80068157419400340a59572001a050c829000d027683b8006812b3c0400340938b96001a045cf37000d021e79c8006810b169400340838b7a001a040c549000d01fe2a7800680f7153400340798b4e001a03bc58b000d01d6393800680d31cac00340658b7e001a02dc58f000d01562c68006809700045af4045801a04a2004c57b09e20022020c17d02c500e676c8006805b3d1c0034021a0ea001a001c077000625c200ec05b193637040638db6802f087489e8b7c802332b41128df2800f001c147400d808a00b2003c0a1000e3a7c00e400b801a002c01f81bc800f00440508105000e06740e980170b26010401c836d00ea043408281870096008433a404b820a1414263854b09fe022c62b816f00da01a46808d851b4e352406d816500c90106082803903a606741b6807f1929005e01c836d03a601e4082819d1a52005c023804101a5005e01c8105002206740e980791a52005c79d8d4900aa01ec025867480f702840828e85000d015608280511bd5004605086a10021007602a80a08023007400840218042059c6a4404b82ce0432001c00300ee25ea01dc6bf004500b60258126803b007407d802d0076021406f80791d3e067c03d82d519c6033c693407b805a00ec00e808502da02d411f402d83a600740ce808500ce01e407d836d00fe0a7a003c0fb01ee074c04a805501f6001c0a1807b02b242b433a8535005901ee08c800781f601ec0ce800702b20db4694407b80f60214845819d22ae37bc38e8d75019a03dc1d0838d078a1ed47338c5d021901d6042809301063252033c0750522019a03ac067205a0204033902d029a051c32a81c101be021c05280c3046e027401d8075015604440c68d85044a3252055c03b026a3642052c087013a019c816814d0caa07042c780df007606a406280b301a2311c6c88c930146066428b40878caa021a040c0ab0149019e06f803b00ce047c040406780ce037c01d808186da03046c840679d1e019c04080bf0109031649887051c2502fe056803b046208ec05f80cb01dd02fe11d823109420d9410291171add0206033807d0925019e74780bf019207540338081020d019e0648f41018a075401d858f0942019c1b28114817f037c01d8085013a195405f836106a5019e0338fc9030a06fa060c03b02f902ce2c780f0813b02740348cbf1a2e20da04ec0b31f91021e01d836a80f3039c0b6407781f203fc5d3405b818201e406c8db4805f02745c28ba301be0d84095908b014a0e8409d90750a62080c2c7901f005e29943298abd01ea) (ReplayFast.packedGroup 5 0x2ac00083bd01fa00244b980df002e253c2e9815112ee443c4ab400981be02ac000897b001224ec39089710056247402f87b51cce007400689770032004a00ec0ab0002000a004c0ab000225ec390801d003e24b401086750012000a010c0ab0002007406f897b0e42007c49681a91daa0aac0b38957129e337c73a8948803f000406f84d500e200644bb401d815600044bd8721123a0e841de80df001e1f2200cc0ab00020ef407e80e31daa255a00bc001071a018a009c4911259004604085f6801f000401f400d80f60082004c3ad01a1000603c808b0002006403d8415018a039c06d80cf019a003467e80d901ea02243158e8680030adc03c801900d203240008013001e00241b680f303363d0a007c12501d2049c000805501be006403c808703ca044c00b802501aa329c04b800f02e60124376829700a601148768010802f006403c8087024e00040f28113004a037c09280e901aa05cc14b800f00aa1c1c00e848d003e182c0224013803201e4064845b08be1154044800100aa079400987070012044c376900f002e026c7bd802308ea0354078402380320794089808900f2021c2bd83870086250c0588c4e802f11cc30f80231dc9004e03c80c90032004c04b80088027006403c80690192117c22a80890a62000402a808703ca2d7c8e28fa90d02046c009801700660e1a00bc01903ca044c5af8079010e0c5c0128fb5042a3b92009c3bf0032022406f8079010e07940be836d0062005c009886d1ee20a8414d87fb1f6a0a2c01b80d31082028c45c402392663bd4021401d81d615ea006c023025e00743078027001a024a013c125004e02fc00c402780de04bc00e860f0032009c1f281811e5e024c44281371faa1402013c01d0032032c00688848047033c67e401f8002456c04b40198096195c0118027005a006408e83f88033012c32b8027005a1afc00c801e804f008c00c80608047008c02586570082015c31a803d1fca01cc24a860b01d2123436380651126013c01380af0a3a011c017404b8046012c01680650082006405e803d0a2a147441140198032008a025c04b0045006600c808e80af008c042805700b101de02380bb024231b203ac4f52115001600289f6802f0db400b40678156019a016c055005901ae32b80bc80cf195c053405b8dea2d72003c0070ce901662ab8022809b01fc01c404380f21262020c0190aad00fe1b08960803302cc03a807f0032000a01ec125024600ee0368268803f083c02180f0803301fc00f8019001a3e9c01d811d009500ee03f8019007a049200cc01f00fe02cc01d8019023a0244036803f07f2195a01fc04d0121)) (q (ReplayFast.packedGroup 4 0x2ac00483410bae39dc077834f00362c7c5b6833b0291000605580090002037c0038003174e29245548b7b1cee1ed43db8e670ece124461a867500222e82001c0ab000200140268002800b002400681d5000e037c00284af00122e845bd8b0f0b0e00a2006c0090156001c524800b895e296a002c0ab00122ec40028a5b171607f458f4007801a0134003800101560034005808d00da00e403a806a800f002406f800d012a001c06e8051193601d4033400d801a02fc74780ab080a019c01d806a801b02ac004800d176212bc5d0400d801202ac00380390a62003406f84c100ba003c2578b6d01c62ada007caa901c62d72006c531000e037c055800900020eb42d081a7098206a40b3882b0f163b4c3ba877b0d061cf42888409008611b42b28585174e016c87f908b1d1e01dc587400980f2030c000896101be02ac000800d001225cc007894f0d4a247486c81ab077a03f44b8897b005624ec0098957076e30b417180e51916094400a8226802702ac000800912e6003c4a786a5123a25c42c486ef077a03f41ab83411a0e1ed409d8845014202a2007c0ab00020ef407e800912e6003c4ab80df0ffe025433a400f8156000400683a1077a03f44b883b701be087c076891c801b02ac000897b077a24b4006891d12e200d400780de801b) (ReplayFast.packedGroup 1 0x63805500f2030c0558009000e000400580ab0012000c06f8001000a12bc5c540058156002405a85890a1e40ac3b387b7000a2adc1d0869c800b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27924 : (runProg 6 (evenMask 217) (s27924,get4 s27924 0) p27924).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6525 := (m.poolC false [27, 58] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h63 h76 h80 h88 h94 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s27924 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z933 u84 84),(R Z5064 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1760 u102 102),(R (R Z6234 u16 16) u80 80),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2528 49),Z7517,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z159,(R Z4156 u102 102),Z159,Z159⟩,⟨(R Z1146 u94 94),Z5247,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u40 Z1936 40),Z6724,(R u40 Z1936 40),(R u40 Z1936 40)⟩,(R Z2783 u102 102)⟩,⟨⟨(R u103 Z346 103),(R Z4739 u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1337,(R (R Z5529 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2185,(R (R Z7071 u16 16) u80 80),Z2185,Z2185⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨(R Z560 u76 76),(R Z4908 u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1490 93),(R (R Z5735 u60 60) u124 124),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2331 45),(R (R Z7410 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3813,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u20 Z993 20),(R (R Z5112 u60 60) u124 124),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u103 Z1809 103),(R (R Z6321 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2575,(R Z7638 u88 88),Z2575,Z2575⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4358 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1192,(R (R Z5274 u60 60) u124 124),Z1192,Z1192⟩,⟨(R (R u103 Z2028 103) u104 104),(R (R Z6791 u16 16) u80 80),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z2840⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z4770,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1375,Z5593,Z1375,Z1375⟩,⟨Z2225,Z7157,Z2225,Z2225⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z590 u16 16),(R Z4954 u76 76),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R (R (R Z5799 u60 60) u102 102) u124 124),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u45 Z2395 45),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z1009 20),(R (R Z5154 u60 60) u124 124),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1832,(R Z6402 u88 88),Z1832,Z1832⟩,⟨(R u113 Z2616 113),Z7712,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z276,(R (R Z4544 u60 60) u124 124),Z276,Z276⟩,⟨Z1210,Z5427,Z1210,Z1210⟩,⟨(R u45 Z2084 45),(R Z6823 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2887 u104 104)⟩,⟨⟨Z472,(R Z4817 u102 102),Z472,Z472⟩,⟨Z1406,(R (R Z5644 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2257,Z7277,Z2257,Z2257⟩,Z3337⟩,⟨⟨(R (R Z721 u80 80) u94 94),(R Z4987 u76 76),(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R Z1627 u16 16),(R (R Z5970 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2482 u104 104),(R (R Z7454 u16 16) u80 80),(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4055 u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1108,Z5212,Z1108,Z1108⟩,⟨(R Z1865 u104 104),Z6494,(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z324 u39 39),(R (R Z4663 u60 60) u124 124),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1278,(R Z5474 u102 102),Z1278,Z1278⟩,⟨Z2158,(R (R Z6933 u16 16) u80 80),Z2158,Z2158⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z513,(R (R Z4856 u60 60) u124 124),Z513,Z513⟩,⟨(R u20 Z1430 20),(R (R Z5690 u60 60) u124 124),(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨(R u45 Z2299 45),Z7343,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3434⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5023 u76 76) u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6058,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,(R (R Z5070 u60 60) u124 124),Z962,Z962⟩,⟨Z1765,Z6254,Z1765,Z1765⟩,⟨(R u49 Z2532 49),Z7556,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z180,(R (R Z4180 u60 60) u124 124),Z180,Z180⟩,⟨Z1155,Z5252,Z1155,Z1155⟩,⟨Z1949,(R Z6752 u88 88),Z1949,Z1949⟩,(R u63 Z2796 63)⟩,⟨⟨Z356,(R Z4744 u76 76),Z356,Z356⟩,⟨Z1347,(R (R Z5539 u60 60) u124 124),Z1347,Z1347⟩,⟨Z2198,Z7085,Z2198,Z2198⟩,(R u126 Z3196 126)⟩,⟨⟨Z567,(R Z4915 u76 76),Z567,Z567⟩,⟨(R u93 Z1496 93),(R (R Z5744 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2338 45),(R (R Z7416 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3512⟩⟩,⟨⟨⟨Z35,Z3829,Z35,Z35⟩,⟨(R u20 Z997 20),(R (R Z5124 u60 60) u124 124),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1820,(R (R Z6342 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u49 Z2586 49),(R Z7659 u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4388 u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5282 u60 60) u102 102) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u40 Z2043 40),Z6799,(R u40 Z2043 40),(R u40 Z2043 40)⟩,(R u40 Z2846 40)⟩,⟨⟨Z406,(R Z4775 u102 102),Z406,Z406⟩,⟨Z1382,(R (R Z5605 u60 60) u124 124),Z1382,Z1382⟩,⟨Z2238,(R (R Z7191 u16 16) u80 80),Z2238,Z2238⟩,(R u126 Z3305 126)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4962 u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),Z5839,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2412 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1044 29),(R (R (R Z5162 u60 60) u102 102) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u40 Z1836 40),Z6422,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u20 Z2644 20),Z7719,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨Z287,(R (R Z4577 u60 60) u124 124),Z287,Z287⟩,⟨(R u20 Z1214 20),Z5437,(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2115 109),Z6833,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨Z492,(R (R Z4823 u60 60) u124 124),Z492,Z492⟩,⟨Z1410,Z5659,Z1410,Z1410⟩,⟨Z2269,(R (R Z7296 u16 16) u80 80),Z2269,Z2269⟩,Z3353⟩,⟨⟨(R Z747 u16 16),(R Z4997 u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1631 u16 16),Z5986,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z7468 u16 16) u80 80),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4088 u76 76) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1117,Z5218,Z1117,Z1117⟩,⟨(R Z1869 u104 104),Z6530,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2734⟩,⟨⟨(R u103 Z330 103),(R (R Z4682 u60 60) u124 124),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R u93 Z1292 93),(R (R Z5496 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2164,(R (R Z6937 u16 16) u80 80),Z2164,Z2164⟩,Z2982⟩,⟨⟨Z522,(R (R Z4865 u60 60) u124 124),Z522,Z522⟩,⟨(R (R (R Z1463 u76 76) u84 84) u124 124),Z5698,(R (R (R Z1463 u76 76) u84 84) u124 124),(R (R (R Z1463 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2314 109),Z7397,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3454⟩,⟨⟨Z883,(R Z5036 u76 76),Z883,Z883⟩,⟨Z1712,Z6078,Z1712,Z1712⟩,⟨(R u113 Z2511 113),(R Z7489 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z983 u84 84),Z5096,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1789,(R (R Z6294 u16 16) u80 80),Z1789,Z1789⟩,⟨(R u113 Z2552 113),Z7581,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4212,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1169,(R Z5259 u102 102),Z1169,Z1169⟩,⟨(R u103 Z2020 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2020 103),(R u103 Z2020 103)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u40 Z363 40),Z4754,(R u40 Z363 40),(R u40 Z363 40)⟩,⟨(R Z1354 u94 94),Z5567,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2211,(R Z7107 u88 88),Z2211,Z2211⟩,(R u126 (R (R Z3208 u94 94) u125 125) 126)⟩,⟨⟨Z575,(R Z4922 u76 76),Z575,Z575⟩,⟨(R u29 Z1503 29),(R (R (R Z5758 u60 60) u102 102) u124 124),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3845,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z1001 20),Z5133,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u40 Z1824 40),Z6358,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2602 113),(R Z7674 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z256,(R (R Z4459 u60 60) u124 124),Z256,Z256⟩,⟨(R u20 Z1202 20),(R (R Z5300 u60 60) u124 124),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u40 Z2047 40),Z6807,(R u40 Z2047 40),(R u40 Z2047 40)⟩,(R u40 Z2854 40)⟩,⟨⟨(R u65 Z440 65),Z4802,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1391,(R Z5620 u102 102),Z1391,Z1391⟩,⟨Z2242,(R (R Z7200 u16 16) u80 80),Z2242,Z2242⟩,Z3318⟩,⟨⟨Z671,(R Z4973 u76 76),Z671,Z671⟩,⟨(R u93 Z1581 93),(R (R Z5847 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2435,(R (R Z7442 u16 16) u80 80),Z2435,Z2435⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1076 93),Z5178,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1848,(R Z6454 u88 88),Z1848,Z1848⟩,⟨(R Z2675 u124 124),Z7776,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4595 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u20 Z1218 20),(R (R Z5451 u60 60) u124 124),(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2128 109),Z6849,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u49 Z2907 49)⟩,⟨⟨Z504,Z4838,Z504,Z504⟩,⟨Z1414,Z5666,Z1414,Z1414⟩,⟨(R Z2289 u124 124),(R (R Z7302 u16 16) u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,Z3382⟩,⟨⟨(R Z772 u80 80),(R Z5006 u76 76),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1654 u88 88) u94 94),Z6014,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2493 49),(R (R Z7473 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4109 u60 60) u76 76) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1121,Z5230,Z1121,Z1121⟩,⟨(R u45 Z1880 45),Z6550,(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R Z2755 u62 62)⟩,⟨⟨Z334,(R (R Z4699 u60 60) u124 124),Z334,Z334⟩,⟨Z1307,Z5510,Z1307,Z1307⟩,⟨Z2175,(R (R Z6945 u16 16) u80 80),Z2175,Z2175⟩,(R Z2996 u124 124)⟩,⟨⟨Z550,(R (R (R Z4873 u60 60) u102 102) u124 124),Z550,Z550⟩,⟨(R u29 Z1469 29),Z5713,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2319 109),(R (R Z7401 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3460⟩,⟨⟨Z900,(R Z5043 u76 76),Z900,Z900⟩,⟨Z1733,Z6098,Z1733,Z1733⟩,⟨(R u113 Z2515 113),Z7495,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,Z5104,Z988,Z988⟩,⟨(R u103 Z1798 103),(R (R Z6309 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2556 113),Z7617,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4243 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1186,Z5264,Z1186,Z1186⟩,⟨(R (R u103 Z2024 103) u104 104),(R (R Z6784 u16 16) u80 80),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u40 Z372 40),(R Z4759 u102 102),(R u40 Z372 40),(R u40 Z372 40)⟩,⟨(R Z1359 u94 94),(R (R Z5574 u60 60) u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2220,(R Z7113 u88 88),Z2220,Z2220⟩,(R u63 (R Z3235 u61 61) 63)⟩,⟨⟨Z585,(R Z4931 u76 76),Z585,Z585⟩,⟨Z1553,(R (R Z5780 u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2383 45),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3855,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u20 Z1005 20),Z5144,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1828,Z6382,Z1828,Z1828⟩,⟨(R u113 Z2612 113),Z7690,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z265,(R (R Z4504 u60 60) u124 124),Z265,Z265⟩,⟨(R u20 Z1206 20),Z5420,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u40 (R Z2052 u39 39) 40),Z6813,(R u40 (R Z2052 u39 39) 40),(R u40 (R Z2052 u39 39) 40)⟩,Z2867⟩,⟨⟨Z455,Z4809,Z455,Z455⟩,⟨Z1396,(R (R Z5635 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2249,(R Z7231 u88 88),Z2249,Z2249⟩,Z3323⟩,⟨⟨(R Z695 u16 16),(R Z4979 u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5863 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u40 Z2452 40),(R (R Z7447 u16 16) u80 80),(R u40 Z2452 40),(R u40 Z2452 40)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4016 u102 102),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1091,(R (R Z5184 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1858,(R Z6474 u88 88),Z1858,Z1858⟩,(R (R Z2680 u84 84) u124 124)⟩,⟨⟨Z300,(R Z4608 u102 102),Z300,Z300⟩,⟨Z1254,(R (R Z5461 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2150,Z6865,Z2150,Z2150⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z508 u76 76),Z4849,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u20 Z1421 20),(R Z5673 u102 102),(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z7320 u88 88),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3395⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5015 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6042 u16 16) u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2500 49),(R (R Z7478 u16 16) u80 80),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4123,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1140,(R Z5238 u102 102),Z1140,Z1140⟩,⟨(R u40 Z1927 40),Z6578,(R u40 Z1927 40),(R u40 Z1927 40)⟩,(R u126 Z2771 126)⟩,⟨⟨(R u103 Z341 103),(R (R Z4712 u60 60) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1330,Z5522,Z1330,Z1330⟩,⟨Z2180,(R Z7041 u88 88),Z2180,Z2180⟩,Z3041⟩,⟨⟨Z556,(R (R Z4895 u60 60) u124 124),Z556,Z556⟩,⟨(R u29 Z1475 29),(R Z5721 u102 102),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2326 109),(R (R Z7406 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3465⟩,⟨⟨Z927,Z5059,Z927,Z927⟩,⟨Z1752,(R (R Z6174 u16 16) u80 80),Z1752,Z1752⟩,⟨(R u49 Z2523 49),(R Z7505 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,Z5067,Z934,Z934⟩,⟨(R Z1761 u102 102),Z6238,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2529 49),Z7521,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u20 Z160 20),Z4171,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5248,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u40 Z1937 40),(R (R Z6733 u16 16) u80 80),(R u40 Z1937 40),(R u40 Z1937 40)⟩,Z2787⟩,⟨⟨Z347,(R Z4740 u76 76),Z347,Z347⟩,⟨Z1341,Z5532,Z1341,Z1341⟩,⟨Z2187,(R (R Z7075 u16 16) u80 80),Z2187,Z2187⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z561 u76 76),(R Z4910 u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1491 93),Z5739,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u20 Z994 20),(R Z5118 u102 102),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1815,(R (R Z6322 u16 16) u80 80),Z1815,Z1815⟩,⟨(R u49 Z2576 49),(R Z7639 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4359 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1193,(R Z5278 u102 102),Z1193,Z1193⟩,⟨(R u103 Z2029 103),(R (R Z6792 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u40 Z2843 40)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z4772,(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1376,(R (R Z5595 u60 60) u124 124),Z1376,Z1376⟩,⟨Z2235,(R (R Z7173 u16 16) u80 80),Z2235,Z2235⟩,(R u63 Z3274 63)⟩,⟨⟨(R Z591 u16 16),(R Z4955 u76 76),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z5804 u60 60) u102 102) u124 124),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z1010 20),(R Z5158 u102 102),(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1833,Z6406,Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z7716,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z281,(R Z4553 u102 102),Z281,Z281⟩,⟨Z1211,(R (R Z5428 u60 60) u124 124),Z1211,Z1211⟩,⟨(R u45 Z2089 45),(R Z6825 u88 88),(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R Z2888 u88 88)⟩,⟨⟨Z475,Z4819,Z475,Z475⟩,⟨Z1407,(R (R Z5647 u60 60) u124 124),Z1407,Z1407⟩,⟨Z2260,(R (R Z7293 u16 16) u80 80),Z2260,Z2260⟩,Z3339⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4988 u60 60) u76 76) u124 124),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1628,Z5974,Z1628,Z1628⟩,⟨(R (R Z2483 u80 80) u104 104),(R (R Z7455 u16 16) u80 80),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4056 u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1111,(R Z5213 u102 102),Z1111,Z1111⟩,⟨(R Z1866 u104 104),Z6506,(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R u113 Z2719 113)⟩,⟨⟨(R Z325 u39 39),(R (R Z4664 u60 60) u124 124),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1281 93),(R (R (R Z5478 u60 60) u102 102) u124 124),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2159,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2159,Z2159⟩,(R Z2971 u62 62)⟩,⟨⟨Z517,(R Z4859 u102 102),Z517,Z517⟩,⟨Z1440,Z5693,Z1440,Z1440⟩,⟨(R u45 Z2306 45),Z7346,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3437⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5024 u76 76) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6062,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2508 113),(R (R Z7485 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3699⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z5088,Z979,Z979⟩,⟨(R Z1786 u39 39),Z6270,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2549 113),(R Z7567 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z4196,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1158,Z5253,Z1158,Z1158⟩,⟨(R u103 Z2015 103),(R (R Z6764 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u63 Z2802 63)⟩,⟨⟨(R u40 Z357 40),(R Z4747 u76 76),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1348,(R (R Z5548 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2199,Z7086,Z2199,Z2199⟩,(R u126 Z3198 126)⟩,⟨⟨Z568,(R Z4916 u76 76),Z568,Z568⟩,⟨(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R Z5747 u60 60) u124 124),(R (R (R u93 Z1499 93) u94 94) u125 125),(R (R (R u93 Z1499 93) u94 94) u125 125)⟩,⟨(R u109 Z2356 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u20 Z998 20),Z5128,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1821,(R (R Z6346 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u49 Z2587 49),(R Z7667 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z244,(R (R Z4410 u60 60) u124 124),Z244,Z244⟩,⟨(R Z1198 u88 88),Z5293,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u40 Z2044 40),Z6800,(R u40 Z2044 40),(R u40 Z2044 40)⟩,(R u40 Z2850 40)⟩,⟨⟨(R u1 Z408 1),Z4780,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,(R Z5608 u102 102),Z1383,Z1383⟩,⟨Z2239,(R (R Z7192 u16 16) u80 80),Z2239,Z2239⟩,(R u126 Z3306 126)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R (R Z4963 u60 60) u76 76) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u63 (R u29 Z1568 29) 63),(R (R Z5840 u60 60) u124 124),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7438 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1050 29),Z5173,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u40 Z1837 40),Z6426,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R Z2649 u60 60),Z7734,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z290,(R (R Z4579 u60 60) u124 124),Z290,Z290⟩,⟨Z1215,Z5438,Z1215,Z1215⟩,⟨(R u109 Z2116 109),Z6838,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z495,Z4827,Z495,Z495⟩,⟨Z1411,(R (R Z5660 u60 60) u124 124),Z1411,Z1411⟩,⟨Z2270,(R (R Z7297 u16 16) u80 80),Z2270,Z2270⟩,Z3359⟩,⟨⟨(R Z748 u16 16),(R Z4998 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1632 u16 16),Z5990,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z7469 u16 16) u80 80),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4094 u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1118,(R (R Z5219 u60 60) u124 124),Z1118,Z1118⟩,⟨(R Z1870 u104 104),Z6534,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2744⟩,⟨⟨Z331,(R (R Z4683 u60 60) u124 124),Z331,Z331⟩,⟨(R u93 Z1293 93),Z5499,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2165,(R (R Z6939 u16 16) u80 80),Z2165,Z2165⟩,(R u126 Z2989 126)⟩,⟨⟨Z524,(R Z4869 u102 102),Z524,Z524⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R Z5699 u60 60) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2315 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3455⟩,⟨⟨(R u20 Z894 20),(R Z5037 u76 76),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨Z1723,Z6082,Z1723,Z1723⟩,⟨(R u113 Z2512 113),Z7490,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3765,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z984 u84 84),Z5097,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1791 u39 39),(R (R Z6298 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2553 113),Z7582,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4220 u102 102),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1170,Z5261,Z1170,Z1170⟩,⟨(R u103 Z2021 103),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2817⟩,⟨⟨Z365,Z4755,Z365,Z365⟩,⟨(R Z1355 u94 94),(R (R Z5569 u60 60) u124 124),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2212,(R Z7108 u88 88),Z2212,Z2212⟩,(R u126 (R (R Z3209 u94 94) u125 125) 126)⟩,⟨⟨Z579,(R Z4926 u76 76),Z579,Z579⟩,⟨(R u29 Z1505 29),Z5770,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2362 109),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3852,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z1002 20),(R (R Z5135 u60 60) u124 124),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u40 Z1825 40),Z6362,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2603 113),(R Z7677 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z261,(R (R Z4460 u60 60) u124 124),Z261,Z261⟩,⟨Z1203,Z5303,Z1203,Z1203⟩,⟨(R u40 Z2048 40),Z6808,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u40 Z2856 40)⟩,⟨⟨(R u65 Z441 65),Z4803,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R Z5621 u102 102),Z1393,Z1393⟩,⟨Z2243,(R Z7203 u88 88),Z2243,Z2243⟩,Z3319⟩,⟨⟨(R Z692 u16 16),(R Z4974 u76 76),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1582 93),Z5853,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u40 Z2440 40),(R (R Z7443 u16 16) u80 80),(R u40 Z2440 40),(R u40 Z2440 40)⟩,Z3613⟩⟩,⟨⟨⟨Z87,(R Z3975 u76 76),Z87,Z87⟩,⟨(R u93 Z1077 93),Z5179,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1852,(R Z6458 u88 88),Z1852,Z1852⟩,⟨(R (R Z2676 u84 84) u124 124),Z7777,(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4596 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u20 Z1219 20),(R Z5455 u102 102),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨Z2133,Z6850,Z2133,Z2133⟩,(R u49 Z2908 49)⟩,⟨⟨Z505,Z4844,Z505,Z505⟩,⟨Z1416,Z5667,Z1416,Z1416⟩,⟨(R Z2290 u76 76),(R (R Z7305 u16 16) u80 80),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3384⟩,⟨⟨(R Z773 u80 80),(R Z5007 u76 76),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1655 u80 80) u94 94),Z6022,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R u49 Z2497 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4110 u60 60) u76 76) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1127,Z5231,Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6554,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u126 Z2762 126)⟩,⟨⟨(R u103 Z335 103),(R (R Z4700 u60 60) u124 124),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1316,Z5516,Z1316,Z1316⟩,⟨Z2176,(R Z6975 u88 88),Z2176,Z2176⟩,Z2999⟩,⟨⟨Z551,(R (R Z4886 u60 60) u124 124),Z551,Z551⟩,⟨(R u29 Z1470 29),(R (R Z5714 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2321 109),(R (R Z7402 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3462⟩,⟨⟨Z901,(R (R (R Z5044 u60 60) u76 76) u124 124),Z901,Z901⟩,⟨Z1734,(R (R Z6110 u16 16) u80 80),Z1734,Z1734⟩,⟨(R u113 Z2516 113),Z7496,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u20 Z990 20),Z5109,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1799,(R (R Z6310 u16 16) u80 80),Z1799,Z1799⟩,⟨(R u113 Z2557 113),Z7622,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4244 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1187,(R (R Z5265 u60 60) u124 124),Z1187,Z1187⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R Z6786 u16 16) u80 80),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u103 Z2829 103)⟩,⟨⟨(R Z374 u16 16),Z4761,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1360,Z5577,Z1360,Z1360⟩,⟨Z2222,(R Z7117 u88 88),Z2222,Z2222⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4934 u60 60) u76 76) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1554 29),(R (R Z5783 u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3856,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u20 Z1006 20),(R (R Z5145 u60 60) u124 124),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u40 Z1829 40),Z6386,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u113 Z2613 113),Z7691,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z267,Z4540,Z267,Z267⟩,⟨(R u20 Z1207 20),Z5421,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u40 (R Z2053 u39 39) 40),Z6817,(R u40 (R Z2053 u39 39) 40),(R u40 (R Z2053 u39 39) 40)⟩,Z2868⟩,⟨⟨Z459,(R (R Z4810 u60 60) u124 124),Z459,Z459⟩,⟨Z1400,Z5638,Z1400,Z1400⟩,⟨Z2251,(R Z7232 u88 88),Z2251,Z2251⟩,Z3325⟩,⟨⟨(R (R Z718 u80 80) u94 94),(R (R Z4982 u76 76) u102 102),(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨(R Z1604 u127 127),Z5954,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2458 u16 16),(R (R Z7448 u16 16) u80 80),(R Z2458 u16 16),(R Z2458 u16 16)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4036,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,(R (R Z5187 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1859,(R Z6478 u88 88),Z1859,Z1859⟩,(R u49 Z2682 49)⟩,⟨⟨Z308,(R (R (R Z4611 u60 60) u102 102) u124 124),Z308,Z308⟩,⟨(R u29 Z1255 29),(R Z5464 u102 102),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2151,(R (R Z6886 u16 16) u80 80),Z2151,Z2151⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z509 u76 76),(R Z4850 u102 102),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u20 Z1424 20),(R Z5675 u102 102),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R (R Z2294 u76 76) u124 124),Z7322,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3422⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5017 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6046,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2502 49),(R (R Z7479 u16 16) u80 80),(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3675⟩⟩,⟨⟨⟨Z139,Z4124,Z139,Z139⟩,⟨(R (R Z1142 u88 88) u94 94),Z5242,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u40 Z1928 40),Z6650,(R u40 Z1928 40),(R u40 Z1928 40)⟩,Z2773⟩,⟨⟨Z343,(R Z4733 u76 76),Z343,Z343⟩,⟨Z1333,Z5526,Z1333,Z1333⟩,⟨Z2182,(R Z7056 u88 88),Z2182,Z2182⟩,Z3045⟩,⟨⟨Z557,(R (R Z4898 u60 60) u124 124),Z557,Z557⟩,⟨(R u29 Z1477 29),(R (R (R Z5722 u60 60) u102 102) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z7407 u16 16) u80 80),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,Z3467⟩,⟨⟨(R Z930 u84 84),Z5061,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1753,Z6182,Z1753,Z1753⟩,⟨(R u49 Z2524 49),(R Z7506 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,Z5068,Z936,Z936⟩,⟨Z1762,Z6242,Z1762,Z1762⟩,⟨(R u49 Z2530 49),Z7546,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z163,(R (R Z4178 u60 60) u124 124),Z163,Z163⟩,⟨Z1148,(R Z5249 u102 102),Z1148,Z1148⟩,⟨(R u40 Z1940 40),(R Z6736 u88 88),(R u40 Z1940 40),(R u40 Z1940 40)⟩,(R u63 Z2789 63)⟩,⟨⟨Z353,(R Z4741 u76 76),Z353,Z353⟩,⟨Z1342,Z5536,Z1342,Z1342⟩,⟨Z2189,(R (R Z7080 u16 16) u80 80),Z2189,Z2189⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨(R Z562 u76 76),(R (R Z4912 u76 76) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1493 93),(R (R Z5740 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2334 45),(R (R Z7412 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z995 20),Z5122,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1818,(R (R Z6326 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u49 Z2577 49),(R Z7642 u88 88),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4360 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1195 u88 88),(R Z5280 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u40 Z2041 40),Z6793,(R u40 Z2041 40),(R u40 Z2041 40)⟩,Z2844⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4773,(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1380,(R Z5599 u102 102),Z1380,Z1380⟩,⟨Z2236,(R (R Z7188 u16 16) u80 80),Z2236,Z2236⟩,Z3284⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4960 u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1565 29),(R (R (R Z5808 u60 60) u102 102) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2409 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z1011 20),(R Z5160 u102 102),(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨Z1834,Z6410,Z1834,Z1834⟩,⟨Z2626,Z7717,Z2626,Z2626⟩⟩,⟨⟨Z284,(R Z4556 u102 102),Z284,Z284⟩,⟨(R u20 Z1212 20),Z5431,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z2107,(R Z6828 u88 88),Z2107,Z2107⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z478,Z4821,Z478,Z478⟩,⟨Z1408,(R Z5654 u102 102),Z1408,Z1408⟩,⟨(R Z2266 u60 60),(R (R Z7294 u16 16) u80 80),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3351⟩,⟨⟨Z724,(R (R Z4993 u76 76) u102 102),Z724,Z724⟩,⟨(R Z1629 u16 16),Z5978,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2484 u80 80),(R (R Z7459 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4072 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1114,Z5216,Z1114,Z1114⟩,⟨(R Z1867 u104 104),Z6510,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u113 Z2720 113)⟩,⟨⟨Z328,Z4677,Z328,Z328⟩,⟨(R u93 Z1286 93),(R (R Z5491 u60 60) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2160,(R (R Z6935 u16 16) u80 80),Z2160,Z2160⟩,(R u126 Z2978 126)⟩,⟨⟨Z518,Z4861,Z518,Z518⟩,⟨(R (R Z1460 u76 76) u84 84),Z5694,(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R (R u45 Z2312 45) u61 61),Z7381,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3451⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5025 u76 76) u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6066,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z5089,Z980,Z980⟩,⟨(R Z1787 u39 39),Z6286,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2550 113),(R Z7572 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z189 u76 76),Z4200,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1164,Z5254,Z1164,Z1164⟩,⟨(R u103 Z2016 103),Z6768,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u63 Z2805 63)⟩,⟨⟨Z359,(R (R (R Z4748 u60 60) u76 76) u124 124),Z359,Z359⟩,⟨Z1349,(R Z5552 u102 102),Z1349,Z1349⟩,⟨Z2209,Z7089,Z2209,Z2209⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨Z569,(R Z4917 u76 76),Z569,Z569⟩,⟨(R u29 Z1501 29),(R Z5754 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z7421 u16 16) u80 80),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u20 Z999 20),(R Z5129 u102 102),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1822,Z6350,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R Z7671 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z247,(R (R Z4412 u60 60) u124 124),Z247,Z247⟩,⟨(R Z1199 u88 88),(R (R Z5295 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u40 Z2045 40),Z6801,(R u40 Z2045 40),(R u40 Z2045 40)⟩,(R u40 Z2852 40)⟩,⟨⟨(R u1 Z421 1),(R (R Z4781 u60 60) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1388,(R (R Z5614 u60 60) u124 124),Z1388,Z1388⟩,⟨Z2240,(R (R Z7195 u16 16) u80 80),Z2240,Z2240⟩,(R (R Z3315 u124 124) u127 127)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4968 u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z5843,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2421 109),(R (R Z7439 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,Z5174,Z1065,Z1065⟩,⟨Z1846,Z6430,Z1846,Z1846⟩,⟨Z2660,Z7748,Z2660,Z2660⟩⟩,⟨⟨Z294,(R (R Z4580 u60 60) u124 124),Z294,Z294⟩,⟨Z1216,(R (R Z5440 u60 60) u124 124),Z1216,Z1216⟩,⟨(R u109 Z2121 109),Z6841,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u49 Z2895 49)⟩,⟨⟨Z502,Z4831,Z502,Z502⟩,⟨Z1412,(R Z5663 u102 102),Z1412,Z1412⟩,⟨Z2273,(R (R Z7298 u16 16) u80 80),Z2273,Z2273⟩,Z3373⟩,⟨⟨Z767,(R (R (R Z4999 u60 60) u76 76) u124 124),Z767,Z767⟩,⟨Z1639,Z6002,Z1639,Z1639⟩,⟨(R u49 Z2490 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4096 u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1119,Z5224,Z1119,Z1119⟩,⟨Z1871,Z6542,Z1871,Z1871⟩,Z2750⟩,⟨⟨Z332,(R (R Z4684 u60 60) u124 124),Z332,Z332⟩,⟨(R u93 Z1299 93),(R (R Z5500 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2166,(R (R Z6941 u16 16) u80 80),Z2166,Z2166⟩,(R u126 Z2990 126)⟩,⟨⟨Z531,(R Z4870 u102 102),Z531,Z531⟩,⟨(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R Z5702 u60 60) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124),(R (R (R Z1465 u76 76) u84 84) u124 124)⟩,⟨(R u109 Z2317 109),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3456⟩,⟨⟨(R u20 Z895 20),(R Z5038 u76 76),(R u20 Z895 20),(R u20 Z895 20)⟩,⟨Z1729,Z6086,Z1729,Z1729⟩,⟨(R u113 Z2513 113),Z7491,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3769,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u84 84),Z5098,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u103 Z1796 103),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2554 113),Z7587,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4240,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1172,Z5262,Z1172,Z1172⟩,⟨(R u103 Z2022 103),(R (R Z6782 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u40 Z366 40),Z4757,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨(R Z1356 u94 94),Z5572,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2217,(R Z7111 u88 88),Z2217,Z2217⟩,(R u63 Z3216 63)⟩,⟨⟨Z580,(R Z4927 u76 76),Z580,Z580⟩,⟨(R u29 Z1506 29),(R (R Z5771 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,Z3538⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3853,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z1003 20),(R Z5139 u102 102),(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1826,Z6366,Z1826,Z1826⟩,⟨(R u113 Z2604 113),(R Z7684 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z262,(R (R Z4502 u60 60) u124 124),Z262,Z262⟩,⟨Z1204,(R (R Z5304 u60 60) u124 124),Z1204,Z1204⟩,⟨(R u40 Z2049 40),Z6811,(R u40 Z2049 40),(R u40 Z2049 40)⟩,(R u40 Z2859 40)⟩,⟨⟨(R u65 Z446 65),(R Z4804 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R (R (R Z5622 u60 60) u102 102) u124 124),Z1394,Z1394⟩,⟨Z2246,Z7204,Z2246,Z2246⟩,Z3320⟩,⟨⟨(R Z693 u16 16),(R Z4975 u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1590 93),(R (R Z5854 u60 60) u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u40 Z2446 40),(R (R Z7444 u16 16) u80 80),(R u40 Z2446 40),(R u40 Z2446 40)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3979,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R (R Z5180 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1853,(R Z6466 u88 88),Z1853,Z1853⟩,⟨(R (R Z2678 u84 84) u124 124),Z7832,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4600 u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u20 Z1220 20),Z5459,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2136,Z6863,Z2136,Z2136⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z506 u76 76),Z4845,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u20 Z1418 20),Z5668,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R (R Z2291 u76 76) u124 124),Z7310,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3385⟩,⟨⟨(R Z774 u80 80),(R Z5008 u76 76),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),Z6026,(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2498 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z4111 u60 60) u76 76) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1128,(R (R Z5232 u60 60) u124 124),Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6562,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2764⟩,⟨⟨(R u103 Z336 103),(R (R Z4710 u60 60) u124 124),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1328,(R (R Z5518 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2177,Z6982,Z2177,Z2177⟩,(R u63 Z3018 63)⟩,⟨⟨Z554,Z4890,Z554,Z554⟩,⟨(R u29 Z1471 29),(R Z5718 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2322 109),(R (R Z7404 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3463⟩,⟨⟨Z908,(R (R (R Z5048 u60 60) u76 76) u124 124),Z908,Z908⟩,⟨Z1735,Z6130,Z1735,Z1735⟩,⟨(R u113 Z2518 113),Z7500,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u20 Z991 20),Z5110,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1800,(R (R Z6313 u16 16) u80 80),Z1800,Z1800⟩,⟨(R u113 Z2558 113),(R Z7636 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4334 u102 102),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1190,(R Z5268 u102 102),Z1190,Z1190⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R Z6787 u16 16) u80 80),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R u103 Z2832 103)⟩,⟨⟨Z380,(R (R Z4765 u60 60) u124 124),Z380,Z380⟩,⟨Z1368,(R (R Z5578 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2223,Z7123,Z2223,Z2223⟩,Z3264⟩,⟨⟨(R Z587 u16 16),(R Z4952 u76 76),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u29 Z1555 29),(R Z5797 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2386 45),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u20 Z1007 20),(R Z5148 u102 102),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R u40 Z1830 40),Z6394,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2614 113),Z7692,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,(R (R Z4542 u60 60) u124 124),Z270,Z270⟩,⟨(R u20 Z1208 20),Z5425,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u40 (R Z2055 u39 39) 40),(R Z6818 u88 88),(R u40 (R Z2055 u39 39) 40),(R u40 (R Z2055 u39 39) 40)⟩,Z2871⟩,⟨⟨Z466,Z4815,Z466,Z466⟩,⟨Z1403,Z5639,Z1403,Z1403⟩,⟨Z2253,(R Z7237 u88 88),Z2253,Z2253⟩,Z3333⟩,⟨⟨(R Z719 u80 80),(R Z4985 u76 76),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,Z5962,Z1606,Z1606⟩,⟨Z2467,(R (R Z7451 u16 16) u80 80),Z2467,Z2467⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4038 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1096,Z5208,Z1096,Z1096⟩,⟨Z1860,(R Z6486 u88 88),Z1860,Z1860⟩,(R u49 Z2694 49)⟩,⟨⟨Z314,(R (R (R Z4612 u60 60) u102 102) u124 124),Z314,Z314⟩,⟨(R u29 Z1260 29),Z5468,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2156,(R (R Z6917 u16 16) u80 80),Z2156,Z2156⟩,(R Z2942 u125 125)⟩,⟨⟨(R Z511 u76 76),Z4854,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1425,(R (R (R Z5677 u60 60) u102 102) u124 124),Z1425,Z1425⟩,⟨(R u45 Z2297 45),(R Z7338 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3432⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5018 u60 60) u76 76) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6050,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2505 49),(R (R Z7481 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3689⟩⟩,⟨⟨⟨Z141,Z4143,Z141,Z141⟩,⟨(R (R Z1143 u88 88) u94 94),Z5243,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1930,Z6694,Z1930,Z1930⟩,(R u126 Z2775 126)⟩,⟨⟨(R u103 Z344 103),(R Z4736 u76 76),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1335,Z5527,Z1335,Z1335⟩,⟨Z2183,(R (R Z7068 u16 16) u80 80),Z2183,Z2183⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z558,(R Z4904 u76 76),Z558,Z558⟩,⟨(R (R u29 Z1483 29) u61 61),Z5733,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨Z2329,(R (R Z7408 u16 16) u80 80),Z2329,Z2329⟩,Z3488⟩,⟨⟨(R Z931 u84 84),Z5062,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1754,(R Z6186 u88 88),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z7511 u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z941 20),Z5069,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R Z1763 u102 102),(R Z6246 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2531 49),Z7553,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z174,(R (R Z4179 u60 60) u124 124),Z174,Z174⟩,⟨Z1154,Z5251,Z1154,Z1154⟩,⟨Z1943,(R (R Z6749 u16 16) u80 80),Z1943,Z1943⟩,(R u63 Z2792 63)⟩,⟨⟨Z354,(R (R Z4742 u76 76) u102 102),Z354,Z354⟩,⟨Z1343,Z5537,Z1343,Z1343⟩,⟨Z2197,(R (R Z7081 u16 16) u80 80),Z2197,Z2197⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z563 u76 76),(R Z4914 u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1494 93),Z5743,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2336 45),(R (R Z7413 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z996 20),Z5123,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u40 Z1819 40),(R (R Z6330 u16 16) u80 80),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2578 49),(R Z7651 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4378,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R Z5281 u102 102),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u40 Z2042 40),Z6795,(R u40 Z2042 40),(R u40 Z2042 40)⟩,Z2845⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4774,(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1381,Z5604,Z1381,Z1381⟩,⟨Z2237,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2237,Z2237⟩,(R u126 Z3304 126)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4961 u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5811 u60 60) u102 102) u124 124),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7435 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1042,(R Z5161 u102 102),Z1042,Z1042⟩,⟨(R u40 Z1835 40),Z6414,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2628,Z7718,Z2628,Z2628⟩⟩,⟨⟨Z285,Z4576,Z285,Z285⟩,⟨(R u20 Z1213 20),Z5433,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2110 109),Z6832,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z491,Z4822,Z491,Z491⟩,⟨Z1409,Z5658,Z1409,Z1409⟩,⟨(R Z2267 u60 60),(R (R (R Z7295 u16 16) u80 80) u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3352⟩,⟨⟨(R Z746 u16 16),(R Z4996 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1630 u16 16),(R Z5982 u88 88),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z7460 u16 16) u80 80),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4087 u76 76) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1116,Z5217,Z1116,Z1116⟩,⟨Z1868,Z6525,Z1868,Z1868⟩,(R Z2731 u125 125)⟩,⟨⟨Z329,(R (R Z4681 u60 60) u124 124),Z329,Z329⟩,⟨(R u93 Z1287 93),Z5495,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2162,(R (R Z6936 u16 16) u80 80),Z2162,Z2162⟩,(R u126 Z2979 126)⟩,⟨⟨Z519,Z4864,Z519,Z519⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5695 u60 60) u124 124),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2313 109),Z7388,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3452⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z5026 u60 60) u76 76) u102 102) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6074,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2510 113),(R (R Z7488 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z5091,Z982,Z982⟩,⟨(R Z1788 u39 39),(R (R Z6293 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2551 113),(R Z7577 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4210,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1167,(R (R Z5255 u60 60) u124 124),Z1167,Z1167⟩,⟨(R u103 Z2019 103),(R (R Z6779 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u40 Z360 40),Z4751,(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1353,(R (R (R Z5556 u60 60) u102 102) u124 124),Z1353,Z1353⟩,⟨Z2210,Z7106,Z2210,Z2210⟩,(R u126 (R (R Z3207 u94 94) u125 125) 126)⟩,⟨⟨Z574,(R (R (R Z4918 u60 60) u76 76) u124 124),Z574,Z574⟩,⟨(R u29 Z1502 29),(R Z5757 u102 102),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2359 109),(R (R Z7422 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3843,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z1000 20),Z5132,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u40 Z1823 40),(R Z6354 u88 88),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2591 49),(R Z7672 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z255,(R Z4435 u102 102),Z255,Z255⟩,⟨Z1200,Z5299,Z1200,Z1200⟩,⟨(R u40 Z2046 40),Z6805,(R u40 Z2046 40),(R u40 Z2046 40)⟩,Z2853⟩,⟨⟨(R u65 Z434 65),Z4799,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,(R Z5618 u102 102),Z1390,Z1390⟩,⟨Z2241,(R (R Z7197 u16 16) u80 80),Z2241,Z2241⟩,Z3317⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4970 u76 76) u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1580 93),(R (R Z5844 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7440 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1070 93),(R (R Z5175 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1847,(R Z6450 u88 88),Z1847,Z1847⟩,⟨Z2666,Z7750,Z2666,Z2666⟩⟩,⟨⟨(R Z295 u102 102),(R Z4594 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1217,Z5448,Z1217,Z1217⟩,⟨(R u109 Z2122 109),Z6842,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z503,(R (R Z4835 u60 60) u124 124),Z503,Z503⟩,⟨Z1413,Z5665,Z1413,Z1413⟩,⟨Z2279,(R (R Z7300 u16 16) u80 80),Z2279,Z2279⟩,Z3375⟩,⟨⟨(R Z771 u80 80),(R (R Z5003 u76 76) u102 102),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),Z6006,(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2492 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4097 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1120,(R Z5226 u102 102),Z1120,Z1120⟩,⟨(R u45 Z1879 45),Z6546,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2753⟩,⟨⟨(R u103 Z333 103),(R (R Z4698 u60 60) u124 124),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1304,(R (R Z5503 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2171,(R (R Z6944 u16 16) u80 80),Z2171,Z2171⟩,(R u126 Z2991 126)⟩,⟨⟨Z536,(R Z4872 u102 102),Z536,Z536⟩,⟨(R u29 Z1468 29),(R Z5708 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2318 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3458⟩,⟨⟨(R u20 Z898 20),(R (R (R Z5039 u60 60) u76 76) u124 124),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨Z1730,Z6094,Z1730,Z1730⟩,⟨(R u113 Z2514 113),Z7494,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3773,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R (R Z5099 u60 60) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u103 Z1797 103),(R (R Z6306 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2555 113),Z7612,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,(R (R Z4242 u60 60) u124 124),Z194,Z194⟩,⟨Z1174,Z5263,Z1174,Z1174⟩,⟨(R u103 Z2023 103),(R (R Z6783 u16 16) u80 80),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2820⟩,⟨⟨(R u40 Z369 40),Z4758,(R u40 Z369 40),(R u40 Z369 40)⟩,⟨(R Z1358 u94 94),Z5573,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2219,(R Z7112 u88 88),Z2219,Z2219⟩,(R u63 (R Z3234 u61 61) 63)⟩,⟨⟨Z581,(R (R Z4928 u76 76) u102 102),Z581,Z581⟩,⟨(R u29 Z1508 29),(R (R Z5776 u60 60) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2382,(R (R (R Z7427 u16 16) u80 80) u88 88),Z2382,Z2382⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3854,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u20 Z1004 20),Z5143,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1827,Z6378,Z1827,Z1827⟩,⟨(R u113 Z2605 113),(R Z7687 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z263,(R (R Z4503 u60 60) u124 124),Z263,Z263⟩,⟨Z1205,(R (R Z5307 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u40 Z2050 40),Z6812,(R u40 Z2050 40),(R u40 Z2050 40)⟩,Z2862⟩,⟨⟨(R u65 Z447 65),Z4806,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5633,Z1395,Z1395⟩,⟨Z2247,(R Z7228 u88 88),Z2247,Z2247⟩,Z3321⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4976 u60 60) u76 76) u124 124),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1591 93),(R (R Z5857 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u40 Z2449 40),(R (R Z7446 u16 16) u80 80),(R u40 Z2449 40),(R u40 Z2449 40)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4006,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1083 93),Z5183,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1854,(R Z6470 u88 88),Z1854,Z1854⟩,⟨(R (R Z2679 u84 84) u124 124),Z7833,(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4603 u102 102),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1221,Z5460,Z1221,Z1221⟩,⟨Z2145,Z6864,Z2145,Z2145⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z507 u76 76),(R (R Z4846 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1419,(R (R Z5669 u60 60) u124 124),Z1419,Z1419⟩,⟨(R (R Z2292 u76 76) u124 124),Z7311,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,Z3390⟩,⟨⟨Z776,(R (R (R Z5009 u60 60) u76 76) u124 124),Z776,Z776⟩,⟨(R (R (R Z1658 u80 80) u88 88) u94 94),Z6038,(R (R (R Z1658 u80 80) u88 88) u94 94),(R (R (R Z1658 u80 80) u88 88) u94 94)⟩,⟨(R u49 Z2499 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4112 u60 60) u76 76) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1131,Z5236,Z1131,Z1131⟩,⟨(R u40 Z1925 40),Z6566,(R u40 Z1925 40),(R u40 Z1925 40)⟩,(R u126 Z2769 126)⟩,⟨⟨Z340,(R (R Z4711 u60 60) u124 124),Z340,Z340⟩,⟨Z1329,Z5521,Z1329,Z1329⟩,⟨Z2178,Z6987,Z2178,Z2178⟩,(R Z3023 u60 60)⟩,⟨⟨Z555,(R (R Z4891 u60 60) u124 124),Z555,Z555⟩,⟨(R u29 Z1474 29),(R Z5720 u102 102),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),(R (R Z7405 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3464⟩,⟨⟨Z926,(R (R (R Z5051 u60 60) u76 76) u124 124),Z926,Z926⟩,⟨Z1736,Z6146,Z1736,Z1736⟩,⟨(R u113 Z2521 113),(R Z7501 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3799,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u20 Z992 20),Z5111,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u103 Z1808 103),(R (R Z6314 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2574,(R Z7637 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u65 Z221 65),(R Z4336 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1191,Z5271,Z1191,Z1191⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z6788 u16 16) u80 80),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z2835 u127 127)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4769,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1370,(R (R Z5581 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2224,Z7127,Z2224,Z2224⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z588 u16 16),(R Z4953 u76 76),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u29 Z1556 29),(R Z5798 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z1008 20),Z5153,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u40 Z1831 40),Z6398,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2615 113),Z7700,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z275,(R (R Z4543 u60 60) u124 124),Z275,Z275⟩,⟨Z1209,Z5426,Z1209,Z1209⟩,⟨(R u40 Z2056 40),(R Z6822 u88 88),(R u40 Z2056 40),(R u40 Z2056 40)⟩,Z2877⟩,⟨⟨Z471,Z4816,Z471,Z471⟩,⟨Z1405,(R (R Z5640 u60 60) u124 124),Z1405,Z1405⟩,⟨Z2255,Z7273,Z2255,Z2255⟩,Z3335⟩,⟨⟨(R (R Z720 u80 80) u94 94),(R Z4986 u76 76),(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1624,Z5966,Z1624,Z1624⟩,⟨Z2473,(R (R Z7452 u16 16) u80 80),Z2473,Z2473⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4040 u60 60) u124 124),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1107,Z5211,Z1107,Z1107⟩,⟨Z1864,(R Z6490 u88 88),Z1864,Z1864⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z323 u39 39),(R (R Z4662 u60 60) u124 124),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u29 Z1261 29),(R (R Z5470 u60 60) u124 124),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2157,(R (R Z6932 u16 16) u80 80),Z2157,Z2157⟩,Z2946⟩,⟨⟨Z512,Z4855,Z512,Z512⟩,⟨(R u20 Z1427 20),Z5688,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨(R u45 Z2298 45),(R Z7342 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5022 u76 76) u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6054 u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2506 113),(R (R Z7482 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3690⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4147,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5244 u60 60) u124 124),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1931,(R (R Z6716 u16 16) u80 80),Z1931,Z1931⟩,(R u126 Z2778 126)⟩,⟨⟨(R u103 Z345 103),(R Z4738 u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1336,Z5528,Z1336,Z1336⟩,⟨Z2184,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2184,Z2184⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z559 u76 76),(R Z4906 u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1489 93),Z5734,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2330 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3489⟩,⟨⟨(R Z932 u84 84),Z5063,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1759 u102 102),Z6210,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2527 49),Z7516,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3737⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27924 ok27924)
