import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s28852 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1597524) (lf 90117) (lf 90117)) (node (lf 57728185999369) (lf 85770229153820) (lf 57728185999369) (lf 57728185999369)) (node (lf 15638012101) (lf 747687708499165220) (lf 15638012101) (lf 15638012101)) (node (lf 132507192107241) (lf 129756868476998) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 900812293645844612) (lf 1008900885470511148) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 4362461225) (lf 918826691282436136) (lf 4362461225) (lf 4362461225)) (node (lf 1108007568621101266) (lf 140750642962500) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 2056315)) (node (node (lf 98966046916740) (lf 112160789856286) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925158) (lf 8855355989767643299894) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305049) (lf 972859992011096072) (lf 15101305049) (lf 15101305049)) (lf 3375389)) (node (node (lf 352291) (lf 12885590080) (lf 352291) (lf 352291)) (node (lf 12953559213) (lf 85221546967052) (lf 12953559213) (lf 12953559213)) (node (lf 7584161833) (lf 747680006213517334) (lf 7584161833) (lf 7584161833)) (lf 3162467))) (node (node (node (lf 1597587) (lf 774708756574732316) (lf 1597587) (lf 1597587)) (node (lf 1044936279962452104) (lf 783713202218582046) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1679437) (lf 1107975678689460260) (lf 1679437) (lf 1679437)) (node (lf 16577880275) (lf 9076861061328427384936) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293049483) (lf 900827139937992756) (lf 95118293049483) (lf 95118293049483)) (node (lf 12282388627) (lf 8264952087519248678956) (lf 12282388627) (lf 12282388627)) (node (lf 1810643) (lf 138004280311912) (lf 1810643) (lf 1810643)) (lf 14093884496544902529118)) (node (node (lf 118209782145159) (lf 123156577386536) (lf 118209782145159) (lf 118209782145159)) (node (lf 4362543157) (lf 963875881695756352) (lf 4362543157) (lf 4362543157)) (node (lf 1892547) (lf 1153022668803866632) (lf 1892547) (lf 1892547)) (lf 3227943)) (node (node (lf 99517145063557) (lf 13691224140) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575607) (lf 828747553117241358) (lf 12953575607) (lf 12953575607)) (node (lf 16040960235) (lf 9002758795676143108132) (lf 16040960235) (lf 16040960235)) (lf 3244399))) (node (node (node (lf 13221568645) (lf 878301993499017246) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 1080950779504394270) (lf 59926403915789) (lf 59926403915789)) (node (lf 1679561) (lf 1130534359494672422) (lf 1679561) (lf 1679561)) (lf 16443539636)) (node (node (lf 9961448981879698046982) (lf 1144024269602144328) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 101716973625493) (lf 7527091332868290822190) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510321741) (lf 1130538761970434152) (lf 6510321741) (lf 6510321741)) (lf 141304291786976)) (node (node (lf 1269907) (lf 98967723868206) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 1130484879457419272) (lf 499763) (lf 499763)) (node (lf 7852564517) (lf 1153051256106614792) (lf 7852564517) (lf 7852564517)) (lf 3440961)) (node (node (lf 88859811120682653817520134) (lf 17046683772) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1153027620231151800) (lf 747682760227078164) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307497500845) (lf 9076626837863919976486) (lf 130307497500845) (lf 130307497500845)) (lf 3506557))) (node (node (node (lf 2617434119) (lf 900827139132686376) (lf 2617434119) (lf 2617434119)) (node (lf 7449468943) (lf 7379481348182792060968) (lf 7449468943) (lf 7449468943)) (node (lf 64327135158341) (lf 1107986673805738040) (lf 64327135158341) (lf 64327135158341)) (lf 140204310323383)) (node (node (lf 12013723795) (lf 105563585773596) (lf 12013723795) (lf 12013723795)) (node (lf 65424633159703) (lf 9372026949020989390894) (lf 65424633159703) (lf 65424633159703)) (node (lf 8523603999) (lf 5460875831733246869512) (lf 8523603999) (lf 8523603999)) (lf 3547567)) (node (node (lf 86441664369572064459407374) (lf 117659824472116) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1466523) (lf 1071941932593037320) (lf 1466523) (lf 1466523)) (node (lf 7986864231) (lf 1153051256509267982) (lf 7986864231) (lf 7986864231)) (lf 3424597)) (node (node (lf 31338833174565) (lf 7527055294175667142684) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878649893058) (lf 1130494776001740822) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 132507192058031) (lf 1108004267937939512) (lf 132507192058031) (lf 132507192058031)) (lf 13087604776)))) (node (node (node (node (lf 1138821) (lf 15033172035) (lf 1138821) (lf 1138821)) (node (lf 101716168335497) (lf 6715371534432717832222) (lf 101716168335497) (lf 101716168335497)) (node (lf 15638143177) (lf 90170355925028) (lf 15638143177) (lf 15638143177)) (node (lf 16175194345) (lf 1108015258624950342) (lf 16175194345) (lf 16175194345))) (node (node (lf 1006739467) (lf 107213927448620) (lf 1006739467) (lf 1006739467)) (node (lf 7583670313) (lf 9371909852132142661672) (lf 7583670313) (lf 7583670313)) (node (lf 1108007568621101206) (lf 127553751547974) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 2089211)) (node (node (lf 2080563219) (lf 131951999451166) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 8265105215404137693238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2105569) (lf 972867688592605192) (lf 2105569) (lf 2105569)) (lf 3522845)) (node (node (lf 1400995) (lf 12885917760) (lf 1400995) (lf 1400995)) (node (lf 12684992669) (lf 1044920335097200652) (lf 12684992669) (lf 12684992669)) (node (lf 128108608430249) (lf 972878684648570902) (lf 128108608430249) (lf 128108608430249)) (lf 3178857))) (node (node (node (lf 1409359877) (lf 918841536836894748) (lf 1409359877) (lf 1409359877)) (node (lf 11745468587) (lf 819741999237611550) (lf 11745468587) (lf 11745468587)) (node (lf 15906480325) (lf 1130504672680280102) (lf 15906480325) (lf 15906480325)) (node (lf 2007157) (lf 9076897092324469669996) (lf 2007157) (lf 2007157))) (node (node (lf 112710479093893) (lf 100066497888310) (lf 112710479093893) (lf 112710479093893)) (node (lf 1482805) (lf 7527091331768779194412) (lf 1482805) (lf 1482805)) (node (lf 1827027) (lf 138004682965102) (lf 1827027) (lf 1827027)) (lf 115457101795695841518534718)) (node (node (lf 963870385950048390) (lf 95669054717996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 532537) (lf 1144024264971616328) (lf 532537) (lf 532537)) (node (lf 1925283) (lf 1071931485487415304) (lf 1925283) (lf 1925283)) (lf 3178801)) (node (node (lf 125906229502117) (lf 16107044948) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292335) (lf 137998239318030) (lf 12819292335) (lf 12819292335)) (node (lf 1941613) (lf 1153022670682914852) (lf 1941613) (lf 1941613)) (lf 3211639))) (node (node (node (lf 11074183301) (lf 107212987596830) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884133) (lf 1080950780309930014) (lf 130304812884133) (lf 130304812884133)) (node (lf 1974473) (lf 140748629696550) (lf 1974473) (lf 1974473)) (lf 7986896951)) (node (node (lf 96217938911371) (lf 1144026468625399884) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 819750798014988334) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6241820701) (lf 1130534364192292972) (lf 6241820701) (lf 6241820701)) (lf 1157564758318907584)) (node (node (lf 10478164998020038606868) (lf 112161863598126) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 417835) (lf 1130494775062216712) (lf 417835) (lf 417835)) (node (lf 15638241477) (lf 1153011673955860492) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 100616656707719) (lf 7084261378811794538524) (lf 100616656707719) (lf 100616656707719)) (node (lf 680003) (lf 85222083837972) (lf 680003) (lf 680003)) (node (lf 1080994218401956012) (lf 9076861025044543668262) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 1144006675268616232) (lf 10134560903) (lf 10134560903)) (node (lf 131403384971431) (lf 810740297540993064) (lf 131403384971431) (lf 131403384971431)) (node (lf 12544308438262509879316) (lf 138001863196740) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1144050111280365750)) (node (node (lf 1220629) (lf 117658213859356) (lf 1220629) (lf 1220629)) (node (lf 101717107957927) (lf 7379562419573154644020) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 9002650693891923230728) (lf 1827031) (lf 1827031)) (lf 3227913)) (node (node (lf 12953313437) (lf 139650057355316) (lf 12953313437) (lf 12953313437)) (node (lf 9224227824150015983770) (lf 1130538755527983112) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7986798631) (lf 972859992816402452) (lf 7986798631) (lf 7986798631)) (lf 3424599)) (node (node (lf 2751782921) (lf 819740899725983772) (lf 2751782921) (lf 2751782921)) (node (lf 1026932878448541828) (lf 137998776188950) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17114718443) (lf 9003074058645175894072) (lf 17114718443) (lf 17114718443)) (lf 13087653934)))) (node (node (node (node (lf 1138823) (lf 1015843) (lf 1138823) (lf 1138823)) (node (lf 128105521160357) (lf 9371702681051725103134) (lf 128105521160357) (lf 128105521160357)) (node (lf 1044953874296242312) (lf 1044925283906158628) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17248952557) (lf 1099005866923688040) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624254603) (lf 819750800632234030) (lf 13624254603) (lf 13624254603)) (node (lf 11216124835161132335144) (lf 783720898799976492) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 14564376776) (lf 130852286480454) (lf 14564376776) (lf 14564376776)) (lf 68727329366077)) (node (node (lf 47830836371475) (lf 95668786282536) (lf 47830836371475) (lf 47830836371475)) (node (lf 3825655861) (lf 918839882737614912) (lf 3825655861) (lf 3825655861)) (node (lf 106994141370981130044981282) (lf 6789149491433807593480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3490079)) (node (node (lf 88253503491431971867082756) (lf 117661166649416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362592287) (lf 1071941932861472780) (lf 4362592287) (lf 4362592287)) (node (lf 1080992019110461640) (lf 1044953870872936470) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3342697))) (node (node (node (lf 2483134469) (lf 1144003926019784732) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 864777995511398430) (lf 15772016811) (lf 15772016811)) (node (lf 130305886822541) (lf 137999849930790) (lf 130305886822541) (lf 130305886822541)) (lf 8389566517)) (node (node (lf 918820095354028164) (lf 105564055699520) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 64324987297813) (lf 864785694777147436) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728715) (lf 17181925592) (lf 1728715) (lf 1728715)) (lf 9445881521099734106302)) (node (node (lf 3825393673) (lf 109962706092076) (lf 3825393673) (lf 3825393673)) (node (lf 106115288719529) (lf 963882478765523020) (lf 106115288719529) (lf 106115288719529)) (node (lf 1876069) (lf 1044953869933412360) (lf 1876069) (lf 1876069)) (lf 3424565)) (node (node (lf 8412490009117514285188) (lf 131955757547606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1071941932995690510) (lf 17114325167) (lf 17114325167)) (node (lf 68727060930605) (lf 1153049058962374692) (lf 68727060930605) (lf 68727060930605)) (lf 3449251))) (node (node (node (lf 1105927) (lf 1144021518340046878) (lf 1105927) (lf 1105927)) (node (lf 1062944631225090188) (lf 6715389554328785485864) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16175079625) (lf 101165472202808) (lf 16175079625) (lf 16175079625)) (lf 7986667575)) (node (node (lf 10671480967) (lf 139648916504700) (lf 10671480967) (lf 10671480967)) (node (lf 9002857884217955877012) (lf 8855301942174068244526) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101304989) (lf 1130537662861443182) (lf 15101304989) (lf 15101304989)) (lf 3195139)) (node (node (lf 14832345237) (lf 131953073193006) (lf 14832345237) (lf 14832345237)) (node (lf 1548459) (lf 1130511267736879112) (lf 1548459) (lf 1548459)) (node (lf 15906676901) (lf 1153052355886694412) (lf 15906676901) (lf 15906676901)) (lf 3342661)) (node (node (lf 127005875364007) (lf 6346436651858344083484) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 1044920335634071572) (lf 1613893) (lf 1613893)) (node (lf 69826572574767) (lf 972885284000137272) (lf 69826572574767) (lf 69826572574767)) (lf 107214463729699))) (node (node (node (lf 11208417415) (lf 810742495423397932) (lf 11208417415) (lf 11208417415)) (node (lf 855780147877691534) (lf 819747496795750440) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 65426780905495) (lf 1130531062973005892) (lf 65426780905495) (lf 65426780905495)) (lf 9372058511608756486326)) (node (node (lf 5704491029) (lf 139648446742556) (lf 5704491029) (lf 5704491029)) (node (lf 135802102669463) (lf 918833288352202804) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826975) (lf 666607516339306504) (lf 1826975) (lf 1826975)) (lf 3195149)) (node (node (lf 12886196380) (lf 12214501430) (lf 12886196380) (lf 12886196380)) (node (lf 8389140541) (lf 698140415009931276) (lf 8389140541) (lf 8389140541)) (node (lf 15638257831) (lf 1044953870738718740) (lf 15638257831) (lf 15638257831)) (lf 3318163)) (node (node (lf 57727112241161) (lf 7896071240443822080028) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 1130531059885998102) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 17114718383) (lf 1153052358839484472) (lf 17114718383) (lf 17114718383)) (lf 12885450816)))) (node (node (node (node (lf 1204363) (lf 17046986878) (lf 1204363) (lf 1204363)) (node (lf 1044936279962468516) (lf 9371720695450234617886) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 13758980235) (lf 1071946881670430756) (lf 13758980235) (lf 13758980235)) (node (lf 7986913395) (lf 140753327816812) (lf 7986913395) (lf 7986913395))) (node (node (lf 42334217805837) (lf 1080971124630487086) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 7084360466799689891884) (lf 3691421747) (lf 3691421747)) (node (lf 761939) (lf 135250333057094) (lf 761939) (lf 761939)) (lf 114852565098911132447113276)) (node (node (lf 118209782145171) (lf 109962437656616) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655849) (lf 9371864829330008408128) (lf 3825655849) (lf 3825655849)) (node (lf 1876163) (lf 9002758780282980319240) (lf 1876163) (lf 1876163)) (lf 3309861)) (node (node (lf 88255274414894044026257412) (lf 139651399532616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 698140415144149006) (lf 8523341879) (lf 8523341879)) (node (lf 1080992019110232232) (lf 1153056754604359702) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3244397))) (node (node (node (lf 4630814725) (lf 878296495940796446) (lf 4630814725) (lf 4630814725)) (node (lf 7315234859) (lf 7896125284738862252062) (lf 7315234859) (lf 7315234859)) (node (lf 1826959) (lf 1130531060959739942) (lf 1826959) (lf 1826959)) (lf 134706416615604)) (node (node (lf 918828892453707908) (lf 963880284506996808) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101716973740197) (lf 918828890305691692) (lf 101716973740197) (lf 101716973740197)) (node (lf 1663131) (lf 1130534363923857512) (lf 1663131) (lf 1663131)) (lf 141304358904033)) (node (node (lf 237595) (lf 123156845821996) (lf 237595) (lf 237595)) (node (lf 101717040857256) (lf 139646433460308) (lf 101717040857256) (lf 101717040857256)) (node (lf 7047258149) (lf 9003056017858387312648) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 30239724216359) (lf 15033401440) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953575609) (lf 140747891392526) (lf 12953575609) (lf 12953575609)) (node (lf 132507057873069) (lf 1153055656032239652) (lf 132507057873069) (lf 132507057873069)) (lf 3375485))) (node (node (node (lf 4764803079) (lf 819747494782369827) (lf 4764803079) (lf 4764803079)) (node (lf 1433647) (lf 7895981175048344272936) (lf 1433647) (lf 1433647)) (node (lf 16309215443) (lf 1130531062167699512) (lf 16309215443) (lf 16309215443)) (lf 140204310421719)) (node (node (lf 1543675923) (lf 94568469331996) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 1080959575597416494) (lf 31339772698647) (lf 31339772698647)) (node (lf 8523620447) (lf 1130538762775740532) (lf 8523620447) (lf 8523620447)) (lf 3350935)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 1564843) (lf 138003205914632) (lf 1564843) (lf 1564843)) (node (lf 1892455) (lf 118756785831950) (lf 1892455) (lf 1892455)) (lf 3293511)) (node (node (lf 8486322021408760414342) (lf 9371702679952213475356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 1130538756333289492) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13503521126143666995246) (lf 140749836959800) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 10940039198))) (node (node (node (lf 110512261111943) (lf 918828892922937388) (lf 110512261111943) (lf 110512261111943)) (node (lf 1071961176664227982) (lf 7896107275837910876200) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748119) (lf 1130534361507938372) (lf 119311441748119) (lf 119311441748119)) (lf 7852597305)) (node (node (lf 99516339626117) (lf 98966650126366) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015642742935) (lf 7527136373262611120182) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818524) (lf 1153002877594271752) (lf 193520556818524) (lf 193520556818524)) (lf 3244303)) (node (node (lf 15033958558) (lf 12214829110) (lf 15033958558) (lf 15033958558)) (node (lf 4094009373) (lf 747682759690207244) (lf 4094009373) (lf 4094009373)) (node (lf 1908841) (lf 9076861015148939018260) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 31338833158153) (lf 7896125283639350624284) (lf 31338833158153) (lf 31338833158153)) (node (lf 40136939708425) (lf 1130537656955863062) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211053) (lf 140751985475652) (lf 7584211053) (lf 7584211053)) (lf 13691543628))))) (node (node (node (node (node (lf 90119) (lf 14362001443) (lf 90119) (lf 90119)) (node (lf 101716168335525) (lf 1144000075715477532) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490495625) (lf 1130494776941264932) (lf 13490495625) (lf 13490495625)) (node (lf 141303419363565) (lf 130856380121158) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 900812293645844612) (lf 1080958479508570156) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7583686697) (lf 9371864816135868874792) (lf 7583686697) (lf 7583686697)) (node (lf 999917878962176150) (lf 140754334285892) (lf 999917878962176150) (lf 999917878962176150)) (lf 1024123)) (node (node (lf 810733704834072708) (lf 10603888670) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9076653869361651925142) (lf 918834387863830582) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821465) (lf 1153003977105915912) (lf 17248821465) (lf 17248821465)) (lf 3391773)) (node (node (lf 417827) (lf 117660629778496) (lf 417827) (lf 417827)) (node (lf 12953559197) (lf 137998105100300) (lf 12953559197) (lf 12953559197)) (node (lf 7047028777) (lf 9076545764274534137878) (lf 7047028777) (lf 7047028777)) (lf 3195235))) (node (node (node (lf 7158066364012550996100) (lf 878296495806578716) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400875) (lf 783713204902936606) (lf 1400875) (lf 1400875)) (node (lf 59928551710789) (lf 1130538757407031332) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880243) (lf 1153055660595642472) (lf 16577880243) (lf 16577880243))) (node (node (lf 112710479093899) (lf 1144021519816441908) (lf 112710479093899) (lf 112710479093899)) (node (lf 16308953267) (lf 8855247897879028072492) (lf 16308953267) (lf 16308953267)) (node (lf 1810635) (lf 129756868862060) (lf 1810635) (lf 1810635)) (lf 14093884496544902529086)) (node (node (lf 819742003734659206) (lf 131952670539816) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362543157) (lf 9371909865326282195008) (lf 4362543157) (lf 4362543157)) (node (lf 1892515) (lf 972885280778911752) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 125906229469349) (lf 139651667968076) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575599) (lf 1130504671069667342) (lf 12953575599) (lf 12953575599)) (node (lf 15906726091) (lf 972878685588095012) (lf 15906726091) (lf 15906726091)) (lf 3309935))) (node (node (node (lf 10000375941) (lf 878307491057238046) (lf 10000375941) (lf 10000375941)) (node (lf 95119232770189) (lf 86869740781598) (lf 95119232770189) (lf 95119232770189)) (node (lf 1843405) (lf 1098969578946330662) (lf 1843405) (lf 1843405)) (lf 2023543)) (node (node (lf 1215988393071165446) (lf 1080976073842098252) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 134702591025317) (lf 819750795330633774) (lf 134702591025317) (lf 134702591025317)) (node (lf 8389402717) (lf 140753058881640) (lf 8389402717) (lf 8389402717)) (lf 141304291786944)) (node (node (lf 1269899) (lf 100067235512366) (lf 1269899) (lf 1269899)) (node (lf 499739) (lf 1130485978969063432) (lf 499739) (lf 499739)) (node (lf 6778560549) (lf 9003083039456151584776) (lf 6778560549) (lf 6778560549)) (lf 3506497)) (node (node (lf 100617059377319) (lf 6198817663272125448220) (lf 100617059377319) (lf 100617059377319)) (node (lf 565315) (lf 1130494775867523092) (lf 565315) (lf 565315)) (node (lf 1080994218402152652) (lf 1153022670817132582) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539325))) (node (node (node (lf 4764917767) (lf 1008898681950502947) (lf 4764917767) (lf 4764917767)) (node (lf 61026049810447) (lf 9371729708147047514152) (lf 61026049810447) (lf 61026049810447)) (node (lf 64327135043605) (lf 1130538758749208632) (lf 64327135043605) (lf 64327135043605)) (lf 140204310192311)) (node (node (lf 14161207443) (lf 109961632350236) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1144009971320455214) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101321431) (lf 6051171642093026263048) (lf 15101321431) (lf 15101321431)) (lf 3383707)) (node (node (lf 10671546511) (lf 123157382692916) (lf 10671546511) (lf 10671546511)) (node (lf 2056371) (lf 1130534357481406472) (lf 2056371) (lf 2056371)) (node (lf 7449927751) (lf 1153052356020912142) (lf 7449927751) (lf 7449927751)) (lf 3490133)) (node (node (lf 22542605918217) (lf 8855220867485170778140) (lf 22542605918217) (lf 22542605918217)) (node (lf 918844288368394372) (lf 1130504671606538262) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114734831) (lf 140751985377336) (lf 17114734831) (lf 17114734831)) (lf 11544059948)))) (node (node (node (node (lf 1204357) (lf 15033983072) (lf 1204357) (lf 1204357)) (node (lf 128105521160359) (lf 7379454321087469649950) (lf 128105521160359) (lf 128105521160359)) (node (lf 14564270217) (lf 137999715713060) (lf 14564270217) (lf 14564270217)) (node (lf 17248952559) (lf 140753326932038) (lf 17248952559) (lf 17248952559))) (node (node (lf 2885787659) (lf 1144008874291871788) (lf 2885787659) (lf 2885787659)) (node (lf 7583834157) (lf 6641611587432091074604) (lf 7583834157) (lf 7583834157)) (node (lf 1108007568553951382) (lf 138004279394374) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 2056435)) (node (node (lf 3691241495) (lf 10604216350) (lf 3691241495) (lf 3691241495)) (node (lf 1515577) (lf 8855401025763917086774) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 8781388844198808289288) (lf 843877) (lf 843877)) (lf 3359007)) (node (node (lf 1466531) (lf 139650862661696) (lf 1466531) (lf 1466531)) (node (lf 1564735) (lf 1130531059214909452) (lf 1564735) (lf 1564735)) (node (lf 132506789388457) (lf 9076626829067826954262) (lf 132506789388457) (lf 132506789388457)) (lf 3211625))) (node (node (node (lf 2483101701) (lf 107212853379100) (lf 2483101701) (lf 2483101701)) (node (lf 11611234443) (lf 8264961087021922041886) (lf 11611234443) (lf 11611234443)) (node (lf 13758931085) (lf 882796796832153638) (lf 13758931085) (lf 13758931085)) (node (lf 8389566579) (lf 1153055660864077932) (lf 8389566579) (lf 8389566579))) (node (node (lf 112711552835717) (lf 107214598537270) (lf 112711552835717) (lf 112711552835717)) (node (lf 31339638464533) (lf 7896026213243641315372) (lf 31339638464533) (lf 31339638464533)) (node (lf 1827019) (lf 138005085618292) (lf 1827019) (lf 1827019)) (lf 141304358953199)) (node (node (lf 963870386419851398) (lf 98967589650476) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 466985) (lf 963882476215369804) (lf 466985) (lf 466985)) (node (lf 1990851) (lf 1098953083654291464) (lf 1990851) (lf 1990851)) (lf 3211569)) (node (node (lf 125905692565637) (lf 1015892) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819292319) (lf 1044920335231418382) (lf 12819292319) (lf 12819292319)) (node (lf 68727060930667) (lf 118758262226980) (lf 68727060930667) (lf 68727060930667)) (lf 3252619))) (node (node (node (lf 13221666949) (lf 1080971123556745246) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 1144001175227432990) (lf 130303739076749) (lf 130303739076749)) (node (lf 1974497) (lf 140754334040102) (lf 1974497) (lf 1974497)) (lf 8523800663)) (node (node (lf 10671480971) (lf 131954482479188) (lf 10671480971) (lf 10671480971)) (node (lf 9002857885867424759972) (lf 9371765740242601426990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8389369933) (lf 1108015261108060268) (lf 8389369933) (lf 8389369933)) (lf 141303352131776)) (node (node (lf 10478164998020038606860) (lf 11677630510) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 94905178124558540946620442) (lf 828747552714588168) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15638241445) (lf 140751985016844) (lf 15638241445) (lf 15638241445)) (lf 3195205)) (node (node (lf 127005875314855) (lf 711654508668895260) (lf 127005875314855) (lf 127005875314855)) (node (lf 1614019) (lf 137998641971220) (lf 1614019) (lf 1614019)) (node (lf 1067481769849749676) (lf 1153051258119880742) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3441023))) (node (node (node (lf 11208302727) (lf 783720904101576748) (lf 11208302727) (lf 11208302727)) (node (lf 105015105872015) (lf 810740300225347624) (lf 105015105872015) (lf 105015105872015)) (node (lf 12544308434414017740820) (lf 118760410406980) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1144050111280234678)) (node (node (lf 1946329107) (lf 123155772080156) (lf 1946329107) (lf 1946329107)) (node (lf 105015777091751) (lf 7527136372163099492404) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587351) (lf 1152999579059339272) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 15100797085) (lf 105565330604086) (lf 15100797085) (lf 15100797085)) (node (lf 4362575925) (lf 140754333794312) (lf 4362575925) (lf 4362575925)) (node (lf 6912794663) (lf 1153003977911222292) (lf 6912794663) (lf 6912794663)) (lf 3490135)) (node (node (lf 7046766631) (lf 819740902410338332) (lf 7046766631) (lf 7046766631)) (node (lf 12027736550504451858498) (lf 118757658902550) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 16040943791) (lf 9076861034940148318264) (lf 16040943791) (lf 16040943791)) (lf 12080930868)))) (node (node (node (node (lf 1204359) (lf 1335420) (lf 1204359) (lf 1204359)) (node (lf 128104447385737) (lf 6715389548831227346974) (lf 128104447385737) (lf 128104447385737)) (node (lf 7181279307) (lf 1130531060825522212) (lf 7181279307) (lf 7181279307)) (node (lf 17248952553) (lf 140753059381352) (lf 17248952553) (lf 17248952553))) (node (node (lf 11476787339) (lf 900827139535339566) (lf 11476787339) (lf 11476787339)) (node (lf 1369155862459154472) (lf 8855220876281263800364) (lf 1369155862459154472) (lf 1369155862459154472)) (node (lf 123159866687688) (lf 138004682096710) (lf 123159866687688) (lf 123159866687688)) (lf 14020088513050675347548)) (node (node (lf 47832447049751) (lf 98967321215016) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558569) (lf 7896125303430559924288) (lf 35737953558569) (lf 35737953558569)) (node (lf 1892581) (lf 747672309632122888) (lf 1892581) (lf 1892581)) (lf 3178789)) (node (node (lf 88255274414894044227608610) (lf 123158724870216) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358271) (lf 1098963530625744908) (lf 8523358271) (lf 8523358271)) (node (lf 1080992019110461608) (lf 140751985098774) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391851))) (node (node (node (lf 4630618117) (lf 1144021518205829148) (lf 4630618117) (lf 4630618117)) (node (lf 8633859947400709554314) (lf 8855301933377975222302) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854107422429315212) (lf 118758397141030) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 7852433461)) (node (node (lf 918828891447050372) (lf 105564056027200) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93091568025198314593337380) (lf 8855337969871575646252) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 2056403) (lf 1062977065811017832) (lf 2056403) (lf 2056403)) (lf 9445881521099733975230)) (node (node (lf 3825377289) (lf 112161729380396) (lf 3825377289) (lf 3825377289)) (node (lf 106115288703145) (lf 9371909871923351961676) (lf 106115288703145) (lf 106115288703145)) (node (lf 7315726437) (lf 1062968268442927112) (lf 7315726437) (lf 7315726437)) (lf 3359031)) (node (node (lf 8412526037914533249156) (lf 14362312790) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 1130534357884059662) (lf 17114325151) (lf 17114325151)) (node (lf 62129722466349) (lf 9076861023945032040484) (lf 62129722466349) (lf 62129722466349)) (lf 3506553))) (node (node (node (lf 1006706695) (lf 774711505823563816) (lf 1006706695) (lf 1006706695)) (node (lf 1062952877763674252) (lf 7084324435803647606824) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131956429390024) (lf 138001057890360) (lf 131956429390024) (lf 131956429390024)) (lf 69826975260759)) (node (node (lf 11745222791) (lf 139651063988348) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424645268) (lf 864786794288775214) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14832738461) (lf 1108016360619688046) (lf 14832738461) (lf 14832738461)) (lf 3219847)) (node (node (lf 14832345229) (lf 11677958190) (lf 14832345229) (lf 14832345229)) (node (lf 1548443) (lf 85221278531592) (lf 1548443) (lf 1548443)) (node (lf 16443547845) (lf 1153011674090078222) (lf 16443547845) (lf 16443547845)) (lf 3162439)) (node (node (lf 6715398561535624495238) (lf 6715371533333206204444) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 46734412161093) (lf 1130531059751780372) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438324271) (lf 1153029269094957112) (lf 69826438324271) (lf 69826438324271)) (lf 10940022812))) (node (node (node (lf 747680011046158471) (lf 819749701120606252) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1071961176664260774) (lf 7896026211044618059816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12618104422856248672278) (lf 1062957274601717828) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 7986913385)) (node (node (lf 5704687637) (lf 92369580261406) (lf 5704687637) (lf 5704687637)) (node (lf 100617327796375) (lf 1080962874937835572) (lf 100617327796375) (lf 100617327796375)) (node (lf 17114587295) (lf 972858892499451912) (lf 17114587295) (lf 17114587295)) (lf 3244301)) (node (node (lf 15033680028) (lf 117659958689846) (lf 15033680028) (lf 15033680028)) (node (lf 4094074925) (lf 1130485979237498892) (lf 4094074925) (lf 4094074925)) (node (lf 16577847527) (lf 1098997066267262996) (lf 16577847527) (lf 16577847527)) (lf 3375457)) (node (node (lf 3825541157) (lf 864776898684125212) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504384708614) (lf 1130533258909286422) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9372026984762366017710) (lf 1153055657374416952) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 13087801408)))) (node (node (node (node (lf 1335435) (lf 17047249022) (lf 1335435) (lf 1335435)) (node (lf 1044928033423917192) (lf 6715398556030482104350) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1925323) (lf 1130534359360454692) (lf 1925323) (lf 1925323)) (node (lf 7986896979) (lf 1108019663248212084) (lf 7986896979) (lf 7986896979))) (node (node (lf 9887652997285959254020) (lf 1144009973803499566) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12282405043) (lf 7379508371979579588652) (lf 12282405043) (lf 12282405043)) (node (lf 778323) (lf 138005219033158) (lf 778323) (lf 778323)) (lf 2089087)) (node (node (lf 100615985488007) (lf 112161460944936) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655849) (lf 963875879145603136) (lf 3825655849) (lf 3825655849)) (node (lf 1876131) (lf 1153012773199069192) (lf 1876131) (lf 1876131)) (lf 3326245)) (node (node (lf 99517413531813) (lf 13690896460) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228243487) (lf 738675560569667598) (lf 4228243487) (lf 4228243487)) (node (lf 1080992018976014504) (lf 6789149506826970382372) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3309933))) (node (node (node (lf 9463472261) (lf 783715955963707422) (lf 9463472261) (lf 9463472261)) (node (lf 3020201997) (lf 8855355976573503766558) (lf 3020201997) (lf 3020201997)) (node (lf 1958031) (lf 1062940781927301158) (lf 1958031) (lf 1958031)) (lf 16443654324)) (node (node (lf 1171471) (lf 1080973874818842696) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 94566322176044) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956932425629850) (lf 1099005862830047336) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304358904001)) (node (node (lf 253979) (lf 131952938975276) (lf 253979) (lf 253979)) (node (lf 105565532897448) (lf 138004279394331) (lf 105565532897448) (lf 105565532897448)) (node (lf 7315693637) (lf 1153049057083326472) (lf 7315693637) (lf 7315693637)) (lf 3350935)) (node (node (lf 88858040197222780681601030) (lf 139653010145376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248559295) (lf 140754333843470) (lf 17248559295) (lf 17248559295)) (node (lf 130307900154029) (lf 972878685722312742) (lf 130307900154029) (lf 130307900154029)) (lf 3391869))) (node (node (node (lf 1543626759) (lf 819747502097350696) (lf 1543626759) (lf 1543626759)) (node (lf 3154468903) (lf 8855211866882985787432) (lf 3154468903) (lf 3154468903)) (node (lf 14430134419) (lf 1071957876786708536) (lf 14430134419) (lf 14430134419)) (lf 140204310421687)) (node (node (lf 10134659219) (lf 95667980976156) (lf 10134659219) (lf 10134659219)) (node (lf 65424767508519) (lf 95665833803822) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338079) (lf 140754334679156) (lf 6510338079) (lf 6510338079)) (lf 3449251)) (node (node (lf 10551960965571011592206) (lf 109963242962996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1564827) (lf 1044920334828765192) (lf 1564827) (lf 1564827)) (node (lf 7449944167) (lf 140747018387470) (lf 7449944167) (lf 7449944167)) (lf 3342663)) (node (node (lf 8486322024707295297670) (lf 6641602571436743295004) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115941660810297348) (lf 140754333892628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175194347) (lf 1044953873154637880) (lf 16175194347) (lf 16175194347)) (lf 10603749406))) (node (node (node (lf 110512261111941) (lf 918841537910636588) (lf 110512261111941) (lf 110512261111941)) (node (lf 3154485289) (lf 8265042157312772997160) (lf 3154485289) (lf 3154485289)) (node (lf 122610110881943) (lf 1098986071620747332) (lf 122610110881943) (lf 122610110881943)) (lf 206716105818168)) (node (node (lf 810733704834072708) (lf 100066161770526) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505322663) (lf 7896107283534492270646) (lf 135802505322663) (lf 135802505322663)) (node (lf 193520556818524) (lf 6124994647185017716744) (lf 193520556818524) (lf 193520556818524)) (lf 3375385)) (node (node (lf 15033958556) (lf 139650191573046) (lf 15033958556) (lf 15033958556)) (node (lf 8389107757) (lf 1130494775330652172) (lf 8389107757) (lf 8389107757)) (node (lf 7584161895) (lf 1153055654958497812) (lf 7584161895) (lf 7584161895)) (lf 3490145)) (node (node (lf 3825541129) (lf 8855355975473992138780) (lf 3825541129) (lf 3825541129)) (node (lf 57729259986953) (lf 1107970730551590934) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211049) (lf 9076861041537218084932) (lf 7584211049) (lf 7584211049)) (lf 13691805772))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 14362894422) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 1144000075715805212) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906181) (lf 828752501791981604) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194349) (lf 135254426697798) (lf 16175194349) (lf 16175194349))) (node (node (lf 109962438189190) (lf 1080971124496269356) (lf 109962438189190) (lf 109962438189190)) (node (lf 7583834159) (lf 1144006672785244200) (lf 7583834159) (lf 7583834159)) (node (lf 9076798002144061571222) (lf 14496784454) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1040507)) (node (node (lf 98966516703364) (lf 117658348077086) (lf 98966516703364) (lf 98966516703364)) (node (lf 9076626847213796245654) (lf 9371864823832450269238) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843417) (lf 6125057697579801018376) (lf 1843417) (lf 1843417)) (lf 3440925)) (node (node (lf 1351843) (lf 123158187999296) (lf 1351843) (lf 1351843)) (node (lf 12685058221) (lf 118757658820620) (lf 12685058221) (lf 12685058221)) (node (lf 108807456308923179341512744) (lf 1153012774138593302) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3309923))) (node (node (node (lf 1089541) (lf 878297595318222876) (lf 1089541) (lf 1089541)) (node (lf 3154485291) (lf 7527082316872943042590) (lf 3154485291) (lf 3154485291)) (node (lf 42336231399437) (lf 140754334023716) (lf 42336231399437) (lf 42336231399437)) (node (lf 16309182643) (lf 9076870070726705397868) (lf 16309182643) (lf 16309182643))) (node (node (lf 112711552835723) (lf 900827140072210486) (lf 112711552835723) (lf 112711552835723)) (node (lf 16308920467) (lf 810742499248603180) (lf 16308920467) (lf 16308920467)) (node (lf 2056413) (lf 138004548747372) (lf 2056413) (lf 2056413)) (lf 14093884496544902398014)) (node (node (lf 963857191810515078) (lf 11275305000) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 466997) (lf 1144019866925105216) (lf 466997) (lf 466997)) (node (lf 1990891) (lf 118756383178760) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 125905424130181) (lf 14362001492) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575583) (lf 882790748645785614) (lf 12953575583) (lf 12953575583)) (node (lf 16040943787) (lf 8560118002699601379364) (lf 16040943787) (lf 16040943787)) (lf 3342703))) (node (node (node (lf 11074117765) (lf 918823944785068062) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125925) (lf 1144001175227105310) (lf 130303739125925) (lf 130303739125925)) (node (lf 1974477) (lf 1130537658029604902) (lf 1974477) (lf 1974477)) (lf 8523800691)) (node (node (lf 1215997189164187654) (lf 112163273277516) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 134702591025301) (lf 7896026214343152943150) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510321693) (lf 140754334580840) (lf 6510321693) (lf 6510321693)) (lf 141304291655872)) (node (node (lf 1286173) (lf 105564793733166) (lf 1286173) (lf 1286173)) (node (lf 1007677) (lf 738675560167014408) (lf 1007677) (lf 1007677)) (node (lf 15906709733) (lf 1153052355618258952) (lf 15906709733) (lf 15906709733)) (lf 3522881)) (node (node (lf 96218610196615) (lf 6346391615862070296604) (lf 96218610196615) (lf 96218610196615)) (node (lf 581699) (lf 828747553519894548) (lf 581699) (lf 581699)) (node (lf 1080994218402152620) (lf 118758396444710) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 92367298560035) (lf 4765048839) (lf 4765048839)) (node (lf 61026049777679) (lf 7084360464600666636328) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509879364) (lf 140754334187576) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 135805189939383)) (node (node (lf 14161436819) (lf 112160655638556) (lf 14161436819) (lf 14161436819)) (node (lf 93696104703966975552176150) (lf 7084369478396991160372) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1843423) (lf 639585918575034376) (lf 1843423) (lf 1843423)) (lf 3178761)) (node (node (lf 14966579351) (lf 131953475846196) (lf 14966579351) (lf 14966579351)) (node (lf 1400987) (lf 1130537656016338952) (lf 1400987) (lf 1400987)) (node (lf 7449927719) (lf 1153055654555844622) (lf 7449927719) (lf 7449927719)) (lf 3539285)) (node (node (lf 57727112241189) (lf 7527082315773431414812) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412634141899923931268) (lf 882790749182656534) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140203907735727) (lf 9003056044246666379320) (lf 140203907735727) (lf 140203907735727)) (lf 13087637548)))) (node (node (node (node (lf 1335429) (lf 16107462768) (lf 1335429) (lf 1335429)) (node (lf 128104447402121) (lf 7527028273677414498334) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012041) (lf 118758262923300) (lf 15638012041) (lf 15638012041)) (node (lf 141303419347177) (lf 140753461166150) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 9597722763) (lf 1144021519279570988) (lf 9597722763) (lf 9597722763)) (node (lf 7583834153) (lf 6715398563727063498796) (lf 7583834153) (lf 7583834153)) (node (lf 123709622509769) (lf 129752774836294) (lf 123709622509769) (lf 123709622509769)) (lf 2056427)) (node (node (lf 5838725143) (lf 139648580960286) (lf 5838725143) (lf 5838725143)) (node (lf 35737953558581) (lf 9371909859828724056118) (lf 35737953558581) (lf 35737953558581)) (node (lf 876645) (lf 9002749773083725561864) (lf 876645) (lf 876645)) (lf 3408159)) (node (node (lf 1351717) (lf 112163608428616) (lf 1351717) (lf 1351717)) (node (lf 4362592311) (lf 1062934733606715404) (lf 4362592311) (lf 4362592311)) (node (lf 128108474212521) (lf 1153022669743390742) (lf 128108474212521) (lf 128108474212521)) (lf 3228009))) (node (node (node (lf 4630585349) (lf 1080971123422527516) (lf 4630585349) (lf 4630585349)) (node (lf 15772000427) (lf 9371765731446508404766) (lf 15772000427) (lf 15772000427)) (node (lf 15906611405) (lf 1130511269750145062) (lf 15906611405) (lf 15906611405)) (node (lf 7852679253) (lf 1153056760375722092) (lf 7852679253) (lf 7852679253))) (node (node (lf 112711552966797) (lf 1144021519950659638) (lf 112711552966797) (lf 112711552966797)) (node (lf 64325255864357) (lf 7527136367765052981292) (lf 64325255864357) (lf 64325255864357)) (node (lf 2056415) (lf 138005219836022) (lf 2056415) (lf 2056415)) (lf 141304358887647)) (node (node (lf 1543675913) (lf 100067101294636) (lf 1543675913) (lf 1543675913)) (node (lf 106115288719541) (lf 112158508220492) (lf 106115288719541) (lf 106115288719541)) (node (lf 1990819) (lf 1107960283043250184) (lf 1990819) (lf 1990819)) (lf 3244337)) (node (node (lf 6641602578041397330052) (lf 17046683732) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325175) (lf 1130531059349127182) (lf 17114325175) (lf 17114325175)) (node (lf 68726792478765) (lf 1098968476817080356) (lf 68726792478765) (lf 68726792478765)) (lf 3375481))) (node (node (node (lf 13221798021) (lf 89620801880094) (lf 13221798021) (lf 13221798021)) (node (lf 846771849111306380) (lf 6420241649148895789096) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15101173961) (lf 882806692436803640) (lf 15101173961) (lf 15101173961)) (lf 8523800631)) (node (node (lf 11745222795) (lf 13087244372) (lf 11745222795) (lf 11745222795)) (node (lf 9002857885867424759956) (lf 7379562416274619760686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6241755165) (lf 1130538762238869612) (lf 6241755165) (lf 6241755165)) (lf 3162371)) (node (node (lf 85837127663780156267462668) (lf 117659421818926) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564861) (lf 1130504670667014152) (lf 1564861) (lf 1564861)) (node (lf 16443613413) (lf 9076861010750892507148) (lf 16443613413) (lf 16443613413)) (lf 3227973)) (node (node (lf 127004935774343) (lf 8855148809891132719132) (lf 127004935774343) (lf 127004935774343)) (node (lf 1663171) (lf 118757658886164) (lf 1663171) (lf 1663171)) (node (lf 1080994217999302828) (lf 1153052357631524902) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 3506559))) (node (node (node (lf 10134610055) (lf 878297596391964716) (lf 10134610055) (lf 10134610055)) (node (lf 131404458746023) (lf 7379517376979811090472) (lf 131404458746023) (lf 131404458746023)) (node (lf 12544308438262509764628) (lf 138003206406212) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 1112522164304265398)) (node (node (lf 46731190509587) (lf 131951865233436) (lf 46731190509587) (lf 46731190509587)) (node (lf 101717107859607) (lf 7896125296833490157620) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967038111) (lf 6051198663690790535176) (lf 14967038111) (lf 14967038111)) (lf 3326217)) (node (node (lf 15101075615) (lf 109963377180726) (lf 15101075615) (lf 15101075615)) (node (lf 4362575917) (lf 698136016963354636) (lf 4362575917) (lf 4362575917)) (node (lf 16040927463) (lf 972878684514353172) (lf 16040927463) (lf 16040927463)) (lf 3359067)) (node (node (lf 31338833174537) (lf 7527136358968959959068) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664485213765386246) (lf 138003206029334) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 17114718439) (lf 1153051259327840312) (lf 17114718439) (lf 17114718439)) (lf 12215148598)))) (node (node (node (node (lf 1335431) (lf 1015875) (lf 1335431) (lf 1335431)) (node (lf 128105521160329) (lf 7527046288075924013086) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679563) (lf 1062939682415673380) (lf 1679563) (lf 1679563)) (node (lf 1153054011731837160) (lf 1099008065946943596) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 7453250302387237781643) (lf 918841538044854318) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667114024) (lf 783720901484331052) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 15034163400) (lf 134150821412934) (lf 15034163400) (lf 15034163400)) (lf 14020088513050675216444)) (node (node (lf 100615985488019) (lf 100066832859176) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362543159) (lf 8855355995265201438784) (lf 4362543159) (lf 4362543159)) (node (lf 1925349) (lf 972868788104249352) (lf 1925349) (lf 1925349)) (lf 3195173)) (node (node (lf 88255274378863047984037892) (lf 131954818023496) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228309039) (lf 1107970729880502284) (lf 4228309039) (lf 4228309039)) (node (lf 8855486620552901755048) (lf 9076861016248450646038) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3178861))) (node (node (node (lf 2483200005) (lf 756694358199435294) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 864777998195752990) (lf 1417261) (lf 1417261)) (node (lf 1663119) (lf 138003206160422) (lf 1663119) (lf 1663119)) (lf 68727329169461)) (node (node (lf 918828892453707914) (lf 107215269625920) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 93091568025198314593337364) (lf 918828887621337132) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728667) (lf 1130533264412213352) (lf 1728667) (lf 1728667)) (lf 9445881521099197104318)) (node (node (lf 153935386165268) (lf 11543412780) (lf 153935386165268) (lf 153935386165268)) (node (lf 864792845495992488) (lf 1080976069077368908) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 7852597349) (lf 1071975467697684488) (lf 7852597349) (lf 7852597349)) (lf 3408183)) (node (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 1130537656418992142) (lf 1581121) (lf 1581121)) (node (lf 68726792233005) (lf 1153051257985663012) (lf 68726792233005) (lf 68726792233005)) (lf 3187075))) (node (node (node (lf 1543577607) (lf 783718697226534947) (lf 1543577607) (lf 1543577607)) (node (lf 8707709974640019669132) (lf 7527046293573482151976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728595) (lf 138003206307896) (lf 1728595) (lf 1728595)) (lf 69826975031351)) (node (node (lf 11745353871) (lf 86871887822876) (lf 11745353871) (lf 11745353871)) (node (lf 1499191) (lf 8855355985369596788782) (lf 1499191) (lf 1499191)) (node (lf 123160135041180) (lf 1130538762373087342) (lf 123160135041180) (lf 123160135041180)) (lf 3227907)) (node (node (lf 14832607389) (lf 139649654702126) (lf 14832607389) (lf 14832607389)) (node (lf 2056381) (lf 137997836664840) (lf 2056381) (lf 2056381)) (node (lf 16443547813) (lf 1153012773601722382) (lf 16443547813) (lf 16443547813)) (lf 3211591)) (node (node (lf 8486322024707362447522) (lf 7379454319987958022172) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 55531042086981) (lf 1071941933398343700) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826438291503) (lf 118759604404280) (lf 69826438291503) (lf 69826438291503)) (lf 10469531676))) (node (node (node (lf 1122313) (lf 900827139401121836) (lf 1122313) (lf 1122313)) (node (lf 1071952929991475342) (lf 819747499480105000) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12618104422856248573974) (lf 1130533261996294212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 7986913337)) (node (node (lf 46732801187861) (lf 94568603549726) (lf 46732801187861) (lf 46732801187861)) (node (lf 135801968418983) (lf 1144013269855338548) (lf 135801968418983) (lf 135801968418983)) (node (lf 1843297) (lf 8707529810309797806088) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 123158188507292) (lf 123157516910646) (lf 123158188507292) (lf 123158188507292)) (node (lf 4094074909) (lf 738675560435449868) (lf 4094074909) (lf 4094074909)) (node (lf 16040911015) (lf 140751985082388) (lf 16040911015) (lf 16040911015)) (lf 3408225)) (node (node (lf 2751766537) (lf 900805695703154716) (lf 2751766537) (lf 2751766537)) (node (lf 1646665) (lf 1071941933532561430) (lf 1646665) (lf 1646665)) (node (lf 1974385) (lf 118760409710660) (lf 1974385) (lf 1974385)) (lf 13423108168)))) (node (node (node (node (lf 1597579) (lf 734173611149213724) (lf 1597579) (lf 1597579)) (node (lf 8560118005452542083208) (lf 7379481342685233922078) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1663115) (lf 1098968479434702884) (lf 1663115) (lf 1663115)) (node (lf 16577896691) (lf 140753864687732) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887797112474035109892) (lf 864790095440904244) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 104576584825608356753915930) (lf 17181925446) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 69826975227999)) (node (node (lf 118208171532423) (lf 11274977320) (lf 118208171532423) (lf 118208171532423)) (node (lf 466999) (lf 105561438453824) (lf 466999) (lf 466999)) (node (lf 1925351) (lf 972878683709046792) (lf 1925351) (lf 1925351)) (lf 3162407)) (node (node (lf 95119098552453) (lf 117661435084876) (lf 95119098552453) (lf 95119098552453)) (node (lf 8523341871) (lf 747682759824424974) (lf 8523341871) (lf 8523341871)) (node (lf 7449976939) (lf 972868789983297572) (lf 7449976939) (lf 7449976939)) (lf 3342701))) (node (node (node (lf 10000343173) (lf 878300893987373086) (lf 10000343173) (lf 10000343173)) (node (lf 7315234853) (lf 918821193724297246) (lf 7315234853) (lf 7315234853)) (node (lf 16040681615) (lf 1130533259983028262) (lf 16040681615) (lf 16040681615)) (lf 134706416615604)) (node (node (lf 25840603750411) (lf 109964250021960) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702322573477) (lf 8855401020266358947884) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810525) (lf 1130537662458789992) (lf 1810525) (lf 1810525)) (lf 141304358772929)) (node (node (lf 1286299) (lf 11543740460) (lf 1286299) (lf 1286299)) (node (lf 105565532881064) (lf 698134917183275016) (lf 105565532881064) (lf 105565532881064)) (node (lf 7315693605) (lf 9003074032256896827400) (lf 7315693605) (lf 7315693605)) (lf 3375425)) (node (node (lf 88859811120685952419553314) (lf 16107143280) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 17248559293) (lf 1130485979774369812) (lf 17248559293) (lf 17248559293)) (node (lf 132507057823917) (lf 8560118003799113007142) (lf 132507057823917) (lf 132507057823917)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 900812289282998307) (lf 2617368583) (lf 2617368583)) (node (lf 3154436111) (lf 774711503206318120) (lf 3154436111) (lf 3154436111)) (node (lf 16309182611) (lf 1130534360702631992) (lf 16309182611) (lf 16309182611)) (lf 135805995245751)) (node (node (lf 12013707411) (lf 98966515908636) (lf 12013707411) (lf 12013707411)) (node (lf 65424767508503) (lf 1144009971320127534) (lf 65424767508503) (lf 65424767508503)) (node (lf 8523604055) (lf 140754334695542) (lf 8523604055) (lf 8523604055)) (lf 3482023)) (node (node (lf 10551960982613777399830) (lf 112162266251316) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056383) (lf 1130531058946473992) (lf 2056383) (lf 2056383)) (node (lf 7047274567) (lf 140751985033230) (lf 7047274567) (lf 7047274567)) (lf 3375445)) (node (node (lf 1384489) (lf 7527046286976412385308) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 738675561106538518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 132507192090799) (lf 1071975470918910008) (lf 132507192090799) (lf 132507192090799)) (lf 13087522846))) (node (node (node (lf 92368171745412) (lf 94568939421740) (lf 92368171745412) (lf 92368171745412)) (node (lf 4362461229) (lf 900812292772921384) (lf 4362461229) (lf 4362461229)) (node (lf 135804250415255) (lf 1130537660042870852) (lf 135804250415255) (lf 135804250415255)) (lf 206716105719864)) (node (node (lf 85771907383428) (lf 105563719991326) (lf 85771907383428) (lf 85771907383428)) (node (lf 135801968320663) (lf 900819989354315830) (lf 135801968320663) (lf 135801968320663)) (node (lf 23623114846) (lf 6789077433839769534472) (lf 23623114846) (lf 23623114846)) (lf 3408153)) (node (node (lf 303139) (lf 109964048269376) (lf 303139) (lf 303139)) (node (lf 8389107741) (lf 828747552983023628) (lf 8389107741) (lf 8389107741)) (node (lf 7584161893) (lf 6789140491931134230550) (lf 7584161893) (lf 7584161893)) (lf 3514795)) (node (node (lf 7046897705) (lf 918820094212669468) (lf 7046897705) (lf 7046897705)) (node (lf 57729259970569) (lf 1130538756467507222) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584194665) (lf 1153051260133146692) (lf 7584194665) (lf 7584194665)) (lf 1335380))))) (node (node (node (node (node (lf 1106053) (lf 15033720928) (lf 1106053) (lf 1106053)) (node (lf 128104447402149) (lf 6346436652957855711262) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502109321) (lf 882795697320525860) (lf 119310502109321) (lf 119310502109321)) (node (lf 141303419363561) (lf 17181638726) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 109962438189188) (lf 94568939749420) (lf 109962438189188) (lf 109962438189188)) (node (lf 4362444841) (lf 963862687556223016) (lf 4362444841) (lf 4362444841)) (node (lf 1108004270019068054) (lf 16846094406) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1007723)) (node (node (lf 1237015) (lf 123155906297886) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 100063880314934) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821465) (lf 738665110377365512) (lf 17248821465) (lf 17248821465)) (lf 3490077)) (node (node (lf 1368227) (lf 131954281152576) (lf 1368227) (lf 1368227)) (node (lf 12685058205) (lf 138003205947404) (lf 12685058205) (lf 12685058205)) (node (lf 132506789404841) (lf 828744799506333718) (lf 132506789404841) (lf 132506789404841)) (lf 3342691))) (node (node (node (lf 872488965) (lf 900827138327379996) (lf 872488965) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 7527091324072197799966) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 828753601303609382) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224480056519836713138) (lf 1153052362329145452) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 95118293049477) (lf 963877534855512118) (lf 95118293049477) (lf 95118293049477)) (node (lf 8929043885775664726162) (lf 9371756731943835041836) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1810587) (lf 130856380489838) (lf 1810587) (lf 1810587)) (lf 14093884496544365527102)) (node (node (lf 963870386419851410) (lf 139649252048936) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362543145) (lf 109959484964936) (lf 4362543145) (lf 4362543145)) (node (lf 1925315) (lf 1062924286098456584) (lf 1925315) (lf 1925315)) (lf 3309867)) (node (node (lf 99517413499013) (lf 15033172052) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114341567) (lf 85221681184782) (lf 17114341567) (lf 17114341567)) (node (lf 9224444023324234301610) (lf 9076626836764408348708) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3457393))) (node (node (node (lf 13221601413) (lf 918841536971112478) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 8265105202209998159902) (lf 103915460010125) (lf 103915460010125)) (node (lf 1843401) (lf 1130538757541249062) (lf 1843401) (lf 1843401)) (lf 7986896983)) (node (node (lf 1215997190170861574) (lf 1144026466477916236) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 134702322458773) (lf 8855256906177794457646) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369941) (lf 1071986464089030764) (lf 8389369941) (lf 8389369941)) (lf 1157564758318907584)) (node (node (lf 10478164980977407000588) (lf 109962840309806) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 516147) (lf 747682759421771784) (lf 516147) (lf 516147)) (node (lf 16443580645) (lf 1153055654153191432) (lf 16443580645) (lf 16443580645)) (lf 3547567)) (node (node (lf 127005338443943) (lf 6715326497336932417564) (lf 127005338443943) (lf 127005338443943)) (node (lf 614467) (lf 882790749048438804) (lf 614467) (lf 614467)) (node (lf 8855504637150434525356) (lf 140751985229862) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 1144006672784883747) (lf 9597689991) (lf 9597689991)) (node (lf 96218744414351) (lf 7379508369780556333096) (lf 96218744414351) (lf 96218744414351)) (node (lf 12544200348022960848916) (lf 107762541969476) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1144050111280365782)) (node (node (lf 7748434236364146507923) (lf 10469670940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 7379517383576880857140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 17114603743) (lf 972855593964519432) (lf 17114603743) (lf 17114603743)) (lf 3211529)) (node (node (lf 8191210140077751713934) (lf 12080611380) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056363) (lf 1107970729612066824) (lf 2056363) (lf 2056363)) (node (lf 7986798663) (lf 1153056754067488782) (lf 7986798663) (lf 7986798663)) (lf 3359063)) (node (node (lf 3825541159) (lf 7527091322972686172188) (lf 3825541159) (lf 3825541159)) (node (lf 1026930679425286276) (lf 85222218055702) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194287) (lf 1153049060304551992) (lf 16175194287) (lf 16175194287)) (lf 11678277678)))) (node (node (node (node (lf 1597573) (lf 16107724912) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 756691607138664478) (lf 101716168319113) (lf 101716168319113)) (node (lf 128107668906121) (lf 138003206144036) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175177961) (lf 140753863868486) (lf 16175177961) (lf 16175177961))) (node (node (lf 11476770955) (lf 810743601377476654) (lf 11476770955) (lf 11476770955)) (node (lf 1369129474180087848) (lf 7527055302971760164908) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 15034163414) (lf 138004547862598) (lf 15034163414) (lf 15034163414)) (lf 68727329366109)) (node (node (lf 5838921751) (lf 94569274638376) (lf 5838921751) (lf 5838921751)) (node (lf 3825655861) (lf 9371846814931498893376) (lf 3825655861) (lf 3825655861)) (node (lf 843811) (lf 1153011673687425032) (lf 843811) (lf 843811)) (lf 3440927)) (node (node (lf 29140078370853) (lf 13422461000) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 1130533258238197772) (lf 4362592303) (lf 4362592303)) (node (lf 132506789159081) (lf 140747555258390) (lf 132506789159081) (lf 132506789159081)) (lf 3309929))) (node (node (node (lf 1409392645) (lf 107212853706780) (lf 1409392645) (lf 1409392645)) (node (lf 11745452171) (lf 7527136360068471586846) (lf 11745452171) (lf 11745452171)) (node (lf 15906480269) (lf 91269867552806) (lf 15906480269) (lf 15906480269)) (lf 8389566549)) (node (node (lf 774704907278172292) (lf 918841539252813888) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 64325255864341) (lf 864785692092792876) (lf 64325255864341) (lf 64325255864341)) (node (lf 1826971) (lf 17181638779) (lf 1826971) (lf 1826971)) (lf 9445881521099734106334)) (node (node (lf 3825393685) (lf 105564659515436) (lf 3825393685) (lf 3825393685)) (node (lf 101717107974313) (lf 1144026463994544204) (lf 101717107974313) (lf 101717107974313)) (node (lf 8929278100447367282850) (lf 140746615734280) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391797)) (node (node (lf 8412526040113757855906) (lf 123159664394326) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 1062934733740933134) (lf 12819226783) (lf 12819226783)) (node (lf 68727060930637) (lf 140751985213476) (lf 68727060930637) (lf 68727060930637)) (lf 3424633))) (node (node (node (lf 7231862348606289805445) (lf 107212987924510) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1062952877763674276) (lf 6641602578033813061672) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16175079629) (lf 1130511270958104632) (lf 16175079629) (lf 16175079629)) (lf 7986798647)) (node (node (lf 96217938911367) (lf 131954482577520) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002839869819446395028) (lf 7527136368864564609070) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369885) (lf 140754334613612) (lf 8389369885) (lf 8389369885)) (lf 3187075)) (node (node (lf 10537312397) (lf 123156980039726) (lf 10537312397) (lf 10537312397)) (node (lf 1548467) (lf 882790748243132424) (lf 1548467) (lf 1548467)) (node (lf 15906676933) (lf 1153051256375050252) (lf 15906676933) (lf 15906676933)) (lf 3293509)) (node (node (lf 100617059360903) (lf 9371657643955939688476) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 138003206012948) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1153055656166457382) (lf 1957999) (lf 1957999)) (lf 3539327))) (node (node (node (lf 11208351879) (lf 810742501865848876) (lf 11208351879) (lf 11208351879)) (node (lf 131403384938639) (lf 7527091329569755938856) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 1044942876092203076) (lf 1761367) (lf 1761367)) (lf 1144050110474928310)) (node (node (lf 3557007381) (lf 10469998620) (lf 3557007381) (lf 3557007381)) (node (lf 135802102669479) (lf 8855355988668131672116) (lf 135802102669479) (lf 135802102669479)) (node (lf 2089183) (lf 6124985639985762959368) (lf 2089183) (lf 2089183)) (lf 3178765)) (node (node (lf 15101075613) (lf 112162400469046) (lf 15101075613) (lf 15101075613)) (node (lf 4362575901) (lf 698139315498287116) (lf 4362575901) (lf 4362575901)) (node (lf 16577798375) (lf 1153022669609173012) (lf 16577798375) (lf 16577798375)) (lf 3391835)) (node (node (lf 57728185999399) (lf 864776895999770652) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 1044920335768289302) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16040911023) (lf 9003083065844430651448) (lf 16040911023) (lf 16040911023)) (lf 12886237248)))) (node (node (node (node (lf 1597575) (lf 1597564) (lf 1597575) (lf 1597575)) (node (lf 828755251310133384) (lf 774706002963824670) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 15772262603) (lf 1130533259848810532) (lf 15772262603) (lf 15772262603)) (node (lf 1990771) (lf 1108015265201700972) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 1080959575597277230) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 9371729710346070769708) (lf 1466419) (lf 1466419)) (node (lf 778333) (lf 138005084799046) (lf 778333) (lf 778333)) (lf 14020088513050138345532)) (node (node (lf 118208171532435) (lf 105564391079976) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543159) (lf 918839885421969472) (lf 4362543159) (lf 4362543159)) (node (lf 1990885) (lf 8560036922513145774088) (lf 1990885) (lf 1990885)) (lf 3227941)) (node (node (lf 88255274414891845003001860) (lf 13422788680) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4228309023) (lf 140754333827084) (lf 4228309023) (lf 4228309023)) (node (lf 1049465172316979368) (lf 1153055655092715542) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195245))) (node (node (node (lf 4630683653) (lf 774708756708950046) (lf 4630683653) (lf 4630683653)) (node (lf 3020251173) (lf 918821191039942686) (lf 3020251173) (lf 3020251173)) (node (lf 1958111) (lf 1044926383417786406) (lf 1958111) (lf 1958111)) (lf 16443654372)) (node (node (lf 7527046286980775231620) (lf 109964249694280) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93091568025198314593222676) (lf 7896125292435443646508) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2056395) (lf 1071984265065775208) (lf 2056395) (lf 2056395)) (lf 9408965512754617893054)) (node (node (lf 153935386165256) (lf 117659287601196) (lf 153935386165256) (lf 153935386165256)) (node (lf 105565532897460) (lf 1144026463994871884) (lf 105565532897460) (lf 105565532897460)) (node (lf 7047258181) (lf 140751984984072) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702584) (lf 1130538755930636302) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 110016382146554406048989228) (lf 1153052357497307172) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3219847))) (node (node (node (lf 2617319431) (lf 783718705078321192) (lf 2617319431) (lf 2617319431)) (node (lf 1062952877763625100) (lf 774711500521963560) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5839167571) (lf 1044936279022436408) (lf 5839167571) (lf 5839167571)) (lf 113039213249465437307715638)) (node (node (lf 783713206178758790) (lf 92369446043676) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772796951) (lf 918829989817319470) (lf 31339772796951) (lf 31339772796951)) (node (lf 6510338135) (lf 140754334629998) (lf 6510338135) (lf 6510338135)) (lf 3293443)) (node (node (lf 8117414155484147122316) (lf 100067638165556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564851) (lf 118757658787848) (lf 1564851) (lf 1564851)) (node (lf 15369543845) (lf 1153022669206519822) (lf 15369543845) (lf 15369543845)) (lf 3227975)) (node (node (lf 8486285992611741450374) (lf 7895963154052764991516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 46734412128261) (lf 1107970730417373204) (lf 46734412128261) (lf 46734412128261)) (node (lf 13503584177088541573222) (lf 1098979471933358136) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 13087506460))) (node (node (node (lf 9740205152082650513412) (lf 918828887084204067) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664260750) (lf 9371765736944066543656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415315) (lf 1071964473856475204) (lf 135804250415315) (lf 135804250415315)) (lf 7986815033)) (node (node (lf 99516339626131) (lf 95668115193886) (lf 99516339626131) (lf 99516339626131)) (node (lf 135801968418967) (lf 7379562420672666271798) (lf 135801968418967) (lf 135801968418967)) (node (lf 193520556818524) (lf 8781316786604770230280) (lf 193520556818524) (lf 193520556818524)) (lf 3162383)) (node (node (lf 123158188507292) (lf 131953610063926) (lf 123158188507292) (lf 123158188507292)) (node (lf 8389107765) (lf 1130493675819008012) (lf 8389107765) (lf 8389107765)) (node (lf 16577781927) (lf 9003056024455457079316) (lf 16577781927) (lf 16577781927)) (lf 3440993)) (node (node (lf 7046766629) (lf 918820091528314908) (lf 7046766629) (lf 7046766629)) (node (lf 57729259987013) (lf 1130534358420930582) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129856946281) (lf 1044953873959944260) (lf 62129856946281) (lf 62129856946281)) (lf 13423370312)))) (node (node (node (node (lf 1335443) (lf 878294296783290396) (lf 1335443) (lf 1335443)) (node (lf 1044936279962468488) (lf 7527055295275178770462) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772246155) (lf 1130537657895387172) (lf 15772246155) (lf 15772246155)) (node (lf 16443662547) (lf 140753998905462) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887797121270128132100) (lf 878307492533633076) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 810742496564248620) (lf 16308936883) (lf 16308936883)) (node (lf 1827037) (lf 127557845606504) (lf 1827037) (lf 1827037)) (lf 69826975227967)) (node (node (lf 118209782210711) (lf 117659019165736) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953542185) (lf 1144019866924777536) (lf 35737953542185) (lf 35737953542185)) (node (lf 1990887) (lf 8560117987306438590472) (lf 1990887) (lf 1990887)) (lf 3211559)) (node (node (lf 125905692598437) (lf 131955086458956) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341855) (lf 1130494775464869902) (lf 8523341855) (lf 8523341855)) (node (lf 109412288176133265261412394) (lf 8560036937906308562980) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3162479))) (node (node (node (lf 11074084997) (lf 819744752982736926) (lf 11074084997) (lf 11074084997)) (node (lf 7315234829) (lf 9371864810638310735902) (lf 7315234829) (lf 7315234829)) (node (lf 130856783528078) (lf 1071947981182058534) (lf 130856783528078) (lf 130856783528078)) (lf 134706416615604)) (node (node (lf 25840603750407) (lf 1144024267454660680) (lf 25840603750407) (lf 25840603750407)) (node (lf 103916265447589) (lf 7527082325669036064814) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510321749) (lf 1108013062084804712) (lf 6510321749) (lf 6510321749)) (lf 141303419248833)) (node (node (lf 1302683) (lf 139649520484396) (lf 1302683) (lf 1302683)) (node (lf 516157) (lf 698139315229851656) (lf 516157) (lf 516157)) (node (lf 7852564549) (lf 9076861008551869251592) (lf 7852564549) (lf 7852564549)) (lf 3408193)) (node (node (lf 88859811084653856798556166) (lf 139654083887216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248559289) (lf 738675560972320788) (lf 17248559289) (lf 17248559289)) (node (lf 132507057627309) (lf 9002839861568947552294) (lf 132507057627309) (lf 132507057627309)) (lf 3441021))) (node (node (node (lf 4764852231) (lf 900812295390167080) (lf 4764852231) (lf 4764852231)) (node (lf 7449468967) (lf 9371720700947792756776) (lf 7449468967) (lf 7449468967)) (node (lf 1089988771729391762) (lf 1130537659237564472) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 140204310323415)) (node (node (lf 14161191059) (lf 100066027552796) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258007) (lf 1080959576402952238) (lf 65424633258007) (lf 65424633258007)) (node (lf 6376054815) (lf 8707493781512778776584) (lf 6376054815) (lf 6376054815)) (lf 3514795)) (node (node (lf 10551960982613777399822) (lf 12080283700) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1466539) (lf 1062934733338279944) (lf 1466539) (lf 1466539)) (node (lf 7047274535) (lf 9076861011850404134926) (lf 7047274535) (lf 7047274535)) (lf 3391829)) (node (node (lf 2751782949) (lf 7084333436405832597532) (lf 2751782949) (lf 2751782949)) (node (lf 125907571875973) (lf 747682760361295894) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175194343) (lf 1098997068683182136) (lf 16175194343) (lf 16175194343)) (lf 11275624488))) (node (node (node (lf 109960357789828) (lf 107213927120940) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583686701) (lf 9371846801737359360040) (lf 7583686701) (lf 7583686701)) (node (lf 135804116164759) (lf 1130538759554515012) (lf 135804116164759) (lf 135804116164759)) (lf 206715971502136)) (node (node (lf 98966516703378) (lf 109961766567966) (lf 98966516703378) (lf 98966516703378)) (node (lf 7010591510958326464662) (lf 9371846809433940754486) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23623114844) (lf 675614715594063880) (lf 23623114844) (lf 23623114844)) (lf 3424537)) (node (node (lf 319523) (lf 112163071557696) (lf 319523) (lf 319523)) (node (lf 12953559221) (lf 882790748511567884) (lf 12953559221) (lf 12953559221)) (node (lf 7584161865) (lf 9076536757075279380502) (lf 7584161865) (lf 7584161865)) (lf 3539297)) (node (node (lf 7046766601) (lf 9371864809538799108124) (lf 7046766601) (lf 7046766601)) (node (lf 14564270277) (lf 140754333909014) (lf 14564270277) (lf 14564270277)) (node (lf 1657386792662171752) (lf 127557845188678) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 688195))))))
set_option maxRecDepth 524288 in
private def p28852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf2c1f34f95807a01f27c9c3ef0eaf031437c8756895712c425584809ef3164c29782310bba09da3a5c74b0f6e01947bc4729807601f238ec7290e393e4601d807e9f030f2c0238f809f1f0bc419d4f0b82fe3c2a7c6c59d0b6d3e2e31186689f13053c0b84f878a42148c0114f85878a0b847a28f6b1eaf3d5c3ac4f838ace0fba7c0c43107c93d867b087249eff158c1f74f7d829e010c058448989121c9217dc05907dd0bd617a82fb06d13dee28587528f071edc3c1851083b3061c0ec42c5858a18f27bcc7551e0d3da62a48f689eef05fc02b8f0b8ad23c2a7bac5a10b8d3dce17781d89ee30f0c01683da9ed30f2c7b44f6f8ad61d4a7a6cf4d0b853db6381870c9deb3bd43a54f6980963da27b5c17f0ad6070275dc5711d753da620283e69ecf09740df4f6585aa11bc3364f638eb23d5c0df4f618e761d6c7834f5f829e3d760218ed49eb7141c24a4f599cf21d527abc7710e453d562b986ab1e3a11ee29285f288f311ec23c84ba9ea70fbc76f87889ea3053c07e4f4f84be06fa7a6c5250c6d3d2e37684898e761d6c1f743ed878a0fb2243c487095212227a4c61d0aa614ba203c553080d38e61e58e389e8f010c0a78f109e8b159c23883f08dd71dc4375430780d2020a182c30506ae0c1a7a1c03b1e453d062a385969e7305fc79c4f3f8e421be63d586f89e7b002c00381229e77001c0924f398abe01840e042d3842a103c04242cf85a60d3c1674f3789d2120273fc3b11cfd190620085490b2104ae1b8836b06da2a92093c12b0026049a31dc185008a06b22e6c6410a2e18ea2e4c5cd0a2a172279ac55703693cce04680ae9e6318742a986389e5f0ea417f4f2d81b60492795c5130a2a17ca3c8c73b0f2106560be803104820652794c61d1e393c9e06d81009e4b023406b4f23811a02ca337c6890d8919ae335851f0cdd3c860c381db8aee076a78fc3a31d053c762b986ab0cd13c6e1e5851707d13c661e5855707d13c5e1278257045602c278ac6690cce0bf42414f1385e2120a788c08d01613c3e0a1813d01613c360c4822b00451d4e02c87529e170b6c0e04f09802a14ba783c56b07df0f141f74e1b9c3619e46f04f05878a01941f84f0380ae01946954f0185360da277fc35306ca093277ec1870aea14ba77dc7450dc93be60338ed69def3bdc4b3862f12bd3bde318863313551c5603b87151deb1edc373478d8f1a1cb63d5872c9de716140df87450f111ca63da87288ea70f141f780770ea61ed43724ef1845209c2777c62f14d13bb62328eeb8f7e1d863d88760880f0f2c203804107cd3ba620285909dcf15b42c94ee5863a0ca457b47af8f7e19ec36dc6db0f5d3b8e261869287b30f0c1ec43eb878a0faa770c7131dbf1ed43a94edd85b629b276dc17d03293b66034807e8d271a0c349461f8d16187c25d4ed78452024c06b4ed581b603f205cc4f307661ad205ac0b5001202e2769c68909d6198c3594ed182760e5c085815c9d9f1a1432586a09d9b0dec2da86969d971dec3be87428ed30e9c35a410588e61da438740ff81fe002c0824087830a00fc2aa82c3041e06ca042c087000e0212369c04b07c51b4600286d30da13b2623f84ba9d8f13ec3538ec58f8a1dca761c7770dff1ec437f4ec187621ada75fc54907c13af62a582070b293aee0c382ed0416076275cc53903293a7e17e8e9e84cf024c13380d69d6f05e426881709d6b0a8c1b44eb385360c02757c1631d5e035a758c04b02013abe00c81249d3704f474d46b78d121ada754c3cb1d513ab61e58185009a008a755c5210a263aa61f4844107cd3a9e114824c8f3f1ed43cf4bb197662ec425d4ea58aae01341f2474f8ee21d3a751c1630246006406b4ea18f6e1c5274fc61d0cd93a7606e83688e37036c02482c702011b6636c871a812b050c04a4e9b89760d540ab4e89833a008a385ce890e153a662e782768dc71c2c371877309f53a5e34481db0aea15dc35b4e958aee0762749c18703b53a4607081229d1f036c0914e8d8be23a2e06a82769d131f1c3b94e878a4a18e2742c0d51d0708a413b4e819cea13ea73fc68909de17c435a4e7d8e9a1bce3d586f28f331eac3cc4e7b8c3a18da73cc7b70e951d9e3e387669cef1c0c3ba4e758f761dd23b5c77d0ed51da636d87689ce71d3c3b887189ce30e0472d4e6f8e621ec438246b18d121ac2566c393073a2b32736c63106ee1a52735c7310f621efa734c22904e5399e2b785909ccb08a42e0819f049d166e28986688b331664289859a9cc713fc3e04e61812e16a472d47a78ae619a236ec6dd0f4d391e1bc8e469cbf1f143dc4e5786ea395a72ec18903160da272dc22904a538ee3418e3a9cb31b8c39982e29caf1a0c26786310d29395671e83b69ca71cfc381c7bd0e0539460cd8e4f870a0932397c7bd0e5d39361e683cf09751fd63fb87f50045392e22b84689c93115c2394e47899e16c434b4e458536390a4fac37106de27d2721c229070a0da2720c139099e052271fc28b126138f63dd873e9c77133c34a4e398aa60f9a3c0c7130e8b1ed438e46e18dc21d12367c6cf0f02144271bc3b107461b0a3ddc7bd0f7538d639e8e338f8e1c2a718c7cd0e231df438847c58f8e1f12383c385049d1b7e3e287c70e7913fe36f870689fb04e4262836f0291125e27f849709f938be2d383650975) (q (ReplayFast.packedGroup 6 0x40f401380890f56415e8188d3f00ee04cc70b8d791ed238241fc8dfaa0ab150c1ec50538a82065a828c3f907dd413e2b1904d804e1d4a825c4170b4d412614d8302a03340c469f901907f2011c6fd5047826635e281fc25901ad40f681e903f1c4240c469f81e903f607d46e48deb1b663aec024903b1b2941162048598a0871ce41f747ab8f561b92820c071202540fe81881ff1a7d40f68188d3f207a07d46d95019a06234fc1fa83f9203140f68188d3f207e37ac81e81e91b9140fe81881fb1a7d40f60ee90311a7e07fc710854b1d7606cc6ca82c1207704b46bc4247857e091a81cc06b0e5140de21583e28ddf1b34377809ea06b11bc819c505092540c67168e170a06102c24a502f8aba3822018c03104763b6a816c46f07e540ae03082d9038140a60358f96a04f15540d9502585360ea41815023870a396a810c54b0361407e750878b0b094076032856b1e9d406e7f18712848f091c0d650199bf615243e3501780ce3e427e3c56d1f8d405601f807ea02715c42a581d903ae06cc72281b09323264408688fea02309f44a6500f88160212806c03f00f9402e2af81f1037d40262b5806504be3c52803c26f200b15d47494ef384de3bca801c45d0c46039a74fc5771d3d400621085c29fff0e841e04ffd88620fa23abc05f1efe09843ab4ffb85360b22118c2310a5d3fe62788166811f023c1194ff782121b427fac3bf1fe713d40bc4e7d8a760224019823f013e39f41ec4ff18ada151430085929fdf0eb41b44fed89ea05ca7f5c06900f93fa62a783e89fcf05140bd4fe5829e03fa7f1cedf1e0d3f86310845e8f2716843c9453f8a7e0f6a7abc1c11eae0fc27efc10f07e11e8627883ab02cd1c8612e81be8a1b06fc39087450f421e2428685d8800b00140624fdd85360b2a7edc21901093f6608683f29faf25b408989909fab0a740734fc78c0e16427cdc20d1b4b01ac0404d9f8ade3e6a6cdc2a101cd1be66cf8da503d6366a002c6f900093d667ac83f09f6713cc0b34fa7883202527cccc09181612ea7c6cf3f0a6e00dc3c58e7907b53e1602e825d0abe06fa79fc5370b09031e02e825d037e3cfc0634f679e0e3d267ab8f6a9e8b017c78c4f159e2a3c1a78dc54907cd3c66783856b04ba3c563ad8725037d367e0fe81e71b3d3bce2ba81d69dd3131427c4ecf8aee3c52766c55f1de53ae62998fa684cb158c1324eaf80163c6a751c04d1e313a5e0368ea29cdb01b47574e47830e3a5a717c68d1c5d1f1e1e58fd48f7b01c47e347b780a63eca3dac5f91f191ec602b8f668f270f2c7a4478780ca3e123c2c3c51e891df60328f988ef705f475c47718d063b323b7c4dd1d9d1db62a48ee8829304e40a4415f8276057a34cc6830d31064e0be8192833305f40cc419182fa06420cbc17d032d052e09c814a829b04e40a641478272051a1eec3c307b9058609d816082bb04ec0ae415b8276056a0ddc17f03750fc61e283f0837f05fc0df41bd82fe06f2351c6850d451aa634286a88d4b1a1435246a18d0a1a823b1c6831c8d1d1e3418e6c8d2b1a0c34a43f3878a0fca34bc6830d2d1a9e34286a68e131d1c38447598efa1dea39dc77d0ec51bb639d86ec8daf1dc436b47398ee21d6237ac7710de91cc63d887308b3f1ef42cf46d58f7a1b521a5c7bd069512763e3849c8e671f1c39946f18f6e1bc2366c7b50d99167e3c9859e8a231e1c28847278f0a144224ec76d09391b563b7849c86971ce41a542278e4e089a002c6d500091b3636680048daf1b5c0024f7f80be3dfa7b5c0651ed53cd60c28f34832b14f40ca4f0780ca3c1a369c3cb0da51da634487689d7f0f2c75f4ebd8ae23af2133c06f04cd039e0a080e68c4f1a2c3134233831208ca357c6890d5d1ace34486b28d6b1a2435a41d7830e075a0eac18703a9055e09e8156836b06140da41b3830a06ca0d7c185035d06c60c281b083a7061c0e943e387960f8a1f4c3cb07d1169e34685a6854f062c153445f879e117a0d6c1850359059e09f81669c770df471d43e587960f921f0c3cb07c13a560388e949d8313bc7604ebb80e23aea769c3ad1da502e634480b89d4b0f2c7524fd588560f927e9c35f06b20c0212bc2a9028a03fa128c25106a2095a7e8c08901893bce0f58ef29f9f08240424fcd82b205e27c0c54f1f0139161d48e449f8f036c7e34fcb88de123a7e4c06b04123dca392c73b0e493e9e0fe8fa69f8f0bf40944fc5807a3b627e1c2e906d13f06033807e9de705fc12f85fb1de512262ae84889d2b061c17e8e949f7f3d4c2c24fbd8962122a7ddc18705de15dc0ea4f73830e3dca7b1c7750ebf1ef43af43db87860f6a0e0c17f038109960bf8f7f04ca3d8a0edc071030e0bf40ed4fb98a9a39ea7dbc55d07dd143628685849f6b03340114f4f82fe3d3a19ec3bf06793ece2af8f668123024425d4fb18a6e156c2fd85849f5f15747a942c58c3a154c1624f738aee3dca7d6c54d1f5716842e147918dda1e442c24fa98f221bb2760c5f11d813e9e2fe85849d8f13647634fa5876a05c23cbc7b70f2d3e8e20a84ba8f57031437bc7b50ded1e863d587a09f1b08fc29d84271f193e8638e82928f4b1764392873b0f493e7e0b181249f3b13bc72647378f8e1cdc1a54f6782fe07a47b34f9b8c3a199a7ccc2d91ed53e5e01e807e9ec301947b08f0a87cf) (ReplayFast.packedGroup 6 0x1aa63d78e3a82c31aa471881609d3302ec74c46a38ba21a8a853c4bf09ed38a626c8e28869316d426586988567132c3b84237869208dc15950a58c5e19ea851c76108d142862de85b90a5d421e26e90869eaf1f0c7ab509f86ee18d434a509d9c2e11ca84dc7590f6542662b88590a12f174435350958336085a849c29b059942462a783e6a11f072417f508d89c238e2710c4c70cf6388434a4e6b86ee39ac34a508b8aea0752844c7090ec9421e32586a4a10309342a881b2a0ff1604711507d83360b2a839c629059941b60378022a0c316bc34947cb8c9a38e431787ca943b0e741cf8a1ca0bf025c2d48252a0b703bc0a44e6b9cd60ad282bc7c9208f1eec3a3504185a240ee1af824ea0630d64127502f898e18bc34a4f578c5e38ea3e5c67b0db61f2a779c6550d493b9e08782e29c730e64714c64d0d49388636d87be9c2f1dac3e64e098f7e1b6c33f4dfb8c5e38526f5c24d1b0308b42e141ad809206b267fc1070c860c0a67dc1c304e101866c0806100ca018c67d40619b02344c0308cfe9b03015402b80591b0137262a180309b6700fc0d84d798a8e332a3d5c56b037d027604e843b0f55357e06e82a69a9b01bc8034d3f80561c548174ccb8ada181c2c9453f8c121652215c4630a7d09b623782d51ead095e2ab83ff0f8d091e0378ef2813b40c469f82471b9209b404e81e304ae01246d9409d885640c469f8d5f00a602746fd802d00ee1b9476f824719963722215c09d1bf640c469f83f91c11027613682471b9240c469f8d5f00a6012c04e8d4d04ae385c7b48e211af236cc0158deb00ee0fd421586d29bd71b943a287b69af3091c6e4826d0096095c6af855707ce38241fa8f4484af09b41238dc9206234fc0f181ed03e236cc6f5905f1c4102766bc8e2104da012c81d8e391c5214d41238dc9206234fc0f88d5f0112009c02983e707c6155c2108db3013a1b9c773409da06234fc01386f11d42027412b8196a0770fd41238dc9206234fc6af8d791c42157c0f890790dca1d143d84d79a0b609b68188d3f1af209b48365037808a06c2136cd7904da38841238dc9206234fc0f880291abe014c7c287230dd63b9e81b807684db40c469f8029048e37246af80530f5615b41368db303c638242b587210e461bac03b83f91bf63656304864099973c1c704426d8422152c3d5856d206234fc01482471b92357c02981e91c1215ac3d885970e460fd48394247a06234fc1368e21199637ac75d8d95207609b47108ccb1bd640c469f8ccd1b6607d41234ccd8092417a123c26d1c42332c6f5820b20c2091c8188d3f1abe014c66687190dd601dc1fa8598999b1eac123826d1c42332c6f58ee71c5215048308031032e35341548fe4999740c469f907d206234fc0fd8ccb1b6600ac1368e211abe014c82b86e71d4204cc70b8d791ed237ec7af854300623532665d0311a7e09b47108ccd1996081c83f90410092411a83fd03120fa34fa773c54704163b9a7dfc07105da0762136c26d1c1138b602383e284db40c469f826d1bf638b401580271b6635342158ea29c5b15748188d3f07f607fc3a9426d8aba40c469f83fb03fe4062123d0311a7e357c02985f5048e07741368e2d1c12385c8188d3f00a642147df8db2a05f14e40184e2d83ba17d48188d3f1bf60ff401680770dd61e3c8178f3e84db09b43d542479abe1eac123826d9c42181c71642478f5615d4123826d0bce075a136d0311a7e01c483e4247a06234fc0ff85f50f5615d40298ccd199637ac83f81d503b209b41348e090026001c8428db3048e0da415c82a70a2e06ca83fcdeb206234fc0ff85f50f56179c83f4247a06234fc02990851b66091c8408d4ca10b15741fd9084a0ff0ba417587ab0aea40c469f805303ae00440038e0907f6157483f8db3210b00ac841c53920e141fe6668ccb20fe42046a6824720c942062ae90311a7e0fec826507f835a06c415f851504660da283ec1311b2941ee29c855b0bf6407c0185079804e014c03b506d826637aa81ec0db058204027dfc55720f1389602b8f4e8f5740c469f906d1f7e353471287ab1c42156c81e904d1c1141de2ab9076a0f30ffc83bc04d07cd41d63c790738dd601da838c79100ed41be03b86e71d4200c2836c7ab1c4240c469f903787f638227dfc7ab1c4240c469f8fbf07ea0ff46fd8047206d419e21083d89f7f3efc704506584860da207dc2c101f53efe8188d3f00b238943d58e210ab640f483280471bf614dc7df87ab1c4217ec7125065a06234fc71287ab1c42156c81e8753206234fc015802d1b6637ec2ab842b07d1404e2a484010f8d1eae8328e251c1240f43d590091b911eae8338dfb1c4a38242b190311a7e1eac81e8ccd199601bc8098db320d700ac3a95013809a404a834c04b1c711f1e02387c6a0cf38947048563206234fc81e9019805a1d4a809c20720253d3e2b28f4e9e67053c79947ab9c4a40c469f8d5f00a609843d58edf0dee031404490191a991eae3d58deb20c240c469f8053207a1b9403b906587ea385c831c505092941868188d3f004a00ac0148db31af2417e108854b20bb0b040d947aba06234fc3d5802d005237ec6bc905b9ed2385a3d5c7ab1a9a40c469f8e2500a640f482b86e51dbe406670490191efd414e1569052a0b3151c2c847aba06234fc712826100a6))) (q (q (ReplayFast.packedGroup 6 0x2df42ea8b7f078621c436786170a5e151c2c58b9305960ab455148718ac62e022eacb7d16ea05f4006800f06a60d84025854916de0b2429782ab0c2e21c454586cf0ac217545ca865b154d29362ad858507f62e0244cc35306ca094c0a1813f182a29323ccc35306ca094c41287a511262ebc3cc8b75113207740fb81df171221b45bc48998a7a17e4012813d027e3b6c38b872d10f22db41308fa505211e6625384b9104a0104219835306ca094c3d288930bf22ebc0a1813f11322e340ca87170f321cb43da8c3b01ae2e9261dc26105252e360208143027e301c2138a8f04c22d7e06b8b9a9133010444c8895180d22660ee804103ee077c499842718de21b46154893975e12e42538b91183222645af8b61008210cc63b842714aa07dc0ef889296bf22640fa890e967f109c52a48998a7a2e440ee81950e321d3c44c804100962d845ea8141027a04fc099812d18b6329c5fa850502460cc40ba48999722009425c813d094e10cc63b842713ba0f641ee889916c200f40788bd491330fe464847a5904a0d4c1b282530972050409e84a702863ab401f804908661e9463b8b9116c22f54213823f13ba22640d080ef1539226652a81e903fe224e61f8cb710db15c40eb47a5894e12e40a181411d5a10cc412803f06a60d94129859d0bf221b44498b3d0f4a2de40eb85590ae22e240ff90e08f4b07a43d24893847e224c44ac4271265224e11f8b4f112630ac0eb857118de07fc487489384be07a4526486d8bf2012401f814302823ab401281dd034221b411f8893169e2f1c44a8c2b0e3b097c2b2805705261c740df489582860504756820302663132449c23f027a109c29d87b5151e277454e879b04be1d3c1ec83dd01ea2f0459f820707fa2f42436c1dd0bf2167401f8b3d0f4a2de41038b890ab643823d2c25f0aca015c3d281be904b0d4c1b2825302820d6c0a1886d207e06140c68ead21e6008c8728825047e43ac5c88b7f17022de487482730bf2097c5c488990426163c59e83f91125209625384b908660d9409e835b171a331c6398c8d16be09cc61d825f112a02644124b5f8ac600cc0ee8205040e2d7c65983f900b201dc2fd8fa91e7d43961a9836504a640fc0a18141030a1f94011503f90da0d4c1b2825302820d6c0a1903f04e6061c0118baf0fc940fe43c9021897212bc21f4c1584c2035c5b64baf975e43945c64baf847608fc60a48839106098412e8c3e910712e425784a7096a2e7412f8bb090f3050c09f80d690db0d4c1b28253097205041ad84a7028643b45d7843b04e2220c8108ead21e610cc4368b7916da2dfc5c0805d1e320fdc1fc8b8904262cf2436c23f10f221b2810c35b06a60d9412990ed087609c45d784b90282129c0a1903f047e40844368023079610cc43cc879084e30ac12e8ba4a07f2de45b68b7504ba08f4436502186a60d941298baf047e1f8a441d0ed0282050c0ee9021047e21b414190f3207e43dc0118609110543de3048884a1e705040a190f2a04307745bc81df03d62dd48108b88a1eb3bec03b50f38362061428c8022a1df0e441db48798282050c43c887b00452d1e87781df03ea2d1a877cc0103d22d1281fd03f03ee07ac600503f9822077c61b4baf86a60d94129814102862ebc0118b8d030a305411d87e2975f0d4c1b2825321da30ec5c683cb18e63234019856b00ca40fc60a823b0a86077c76d87130e8a1c8421d8baea07f30ec646856b079631cc01985190362077481f8cb304262d7c821c3f90ea540fe0ee8c3b191a01942b583cb18e60fdc82180650ad6050c09f87231f0a06fc81f8baea1db05040a1818700460f2c28c90ed171a31cc646803321de30540d881dd040a081c5af8cb307fa43c62ae8752a1df08ec3f250ed894e12e41e5843321d608f429e887b21da2dfc5c0803921de2e242fe855d07ee407e0fb901f0ef543be25384b9079610cc11e90ef10f543b611e83cb084e43b463790ef8c1222142d78888a1db08f41e585fd110a182c64050eb8a3243ac11f87e4a1d7050409e8b750362080c1028b7d167a04cc07e8b6ea1d32e445c6853306a60d94129814106b6050c5bc827304be21b411e8b751d5a2dfc5c090e780ca0fdc766486d8282050c436886b0045439611e8b74a1c7061c0a0814321c607740ff8b3d007e008c28c81b0a1c7050c0a08ead16fe156c0c390e1004614645c081b107ee081417d8b3ca1c3050c0a08ead16fe00fc0248b3d16de0ff47c68463172615540998b7d040606ba86fc10d02b506be16181aea1bb02640a550db879e120a86cc4c31caa1a5a86bc4c520b5435608b811d0045434e24a8486a1a308bc13b50cf89b238a476284f89647135c26c8b229c530e6471450cd8aa641a41f380a98152055a865c6e302bd43263e28e33073e42d40af85cf017610fa7dec4e91f7a10fa7bac6051ee93bae0e182748d33131c31a86991dd6392a859c32b2165431e274843e84f317c413ac27906b209d23b8c4c11d021dc2862c1c30609430e35c90bf8bca42fa573c323062e2b9a860cfd304e542fe1d886b483ab15dc0ea50bd89861d1a85dc45b01cd42e603781d2a147428c3df50b78ba242d61cf84e10d4d42ce2c0867ea163107404a50af8aa206c2839c0e920e511ee28f847aa15b132c34b50ab838a073c19c4d5f8c46357a854c0f31af5) (ReplayFast.packedGroup 6 0x129c25a81431cf23a840ca8f991d5a319c14ac42707fa0f620d7c1af03ea14f401887190dd605dc4128025052a41bc83c805908762e9a14ac60906a60a540fa853d00621c4c3a2856d047e0d9412983d107f217543208c6a8bab18242b685d50eda31ea2eac0590c1207d42b685d5208a082c3b68c2b0ad61c8421d8ba48bab129c1a9818d09720d841658797055a175454e876d08651e5e3b68c4c87a30d4c0fa853d00621c643a7823f004a0d941298c95190a12e4253876d0866319c21383dd0c5e2ae214ac1f50a7a00c438b86f30ada08fc0128547052a027c001906f07ea18242c84295804a0a5420084211d7d0a56213853d0ada182482c81f507ea41bc02c8c66835f05dc11f882506a60d9412984b90282129c0a18295035e0f447568049034208442198797084e31340998bc68f2f2a743cb832517891e5e09e80ef13b9175655185af15490f4611f802506a60d941298c0100ae175460e83d10ada12e425386090f2e19042194797957218bc55a45d583ba151c1e8856d0c1219042c88c0707ea14ec1ec8ef500ed0f462b684271b2a301a0d7c295047e01d41a9836504a606bc5a3890e835f08fc0bb882506a60d9412984b90282129c0a18ead0092152c21983d10baa06bc3cb81e918562f04621842708c62ad23cbca5514ba16bc3048a5a8bab08fc6138c4d03d22cfa1e8c23f03f61e5a14ac23f02ee20941a9836504a612e40a084a702860a540fd85d507a23ab42a584330f2f2954665842719010f4612383d08bab05dc103843b052a20941e8cb9b011207ec11f802511321b9c378809f084e175214ac295040e082c602429582ee15b4412800d001e0d4c1b2825306b6091c0eb83d10a960a543cac5251ef11c762138e7c87a318248228c0c852b091c2b6800f0282050c756854b1dfa06645d08c4d084e39f41fa859683330d8425a8f730f2d05de412800d001e0d4c1b28253097212bc1ad84a706c212d4717817704e61c740ee819903ea07fc0fd86cf052a306465b83d118b51b3e1b084b516ea2e245be83d18a9615c47b98798852b129c25c8825095e12d4717836506b605dc139871d03ba06640fa81ff03f60a542198025001a003c1a9825307a21b3c2138c668d9f08fc49943d187a231bc29d87b5084e0fe430bc79b0e9e0f621e8c563078a08fc2ce857107a23014626854b0a761ed4213852f0f2a21dc30b86ce87a315c41b084b51d763dcc1e8854b0f3314bc3cbc1af0c4d0f4625784b50916301c5ee8c21084e11c455b4295809a0a520ccc71d03ba0d941ad817704e6129c25784b9096a38bc412800d001e0d840cc879707a221c40fb81f316b62d2c2b885491ee614bc31384011e811e5e0cc8b3d047e0d4c1b282530972129c2198895169d066641280410e3a1e5c0cc887103ee07cc6378c4d05a631aa0ccc36506b605dc412803f175e129c25c8041086600f438e827304b200941a98253033222545ba41998bf207741a9836103ee07cc0cc842717122dbc20685711e8216de5c982d108c60ac454f41998a76167409e89dd0b6e1e543cd879d0f3e1d3c36c85d907ba06642ac856101ea07645e282ef17ad1e5e5b0879903ee07cc65b8c5b05a6329a38ec36502ee0964412835304a61c743cb479996c200fc60c4797804a1e642fc8797167a010401f8b7f175e2dd429d82931db63a8439547978bf208fc149872b0f2e3a843da819510e321c40268041168921c65a7803f180d1e6625c84a717222d8411f80410866225463b471d86ca0d6c0bb827304b220940128799175e1c7429e8edb0e2e1cb414985f50bfa17e465b8b910ae2324402c906f07f2329c3b68c768f330d941ad817704e620941a982530972050425381431d5a10cc3cc47a38e721e8a3ccc049028605047568259004a04fc3cc88710bf22a2c5af823f05261cac3cb87b5178e04b40998be5189a2e361768f3c96bf2dfc1fc8b80951717e40a181411d5a01dc37386e50dd239e476f872d052608fc5bf8b6f08562e145c990e31712081c2b8889388123d02438cb9118ee08fc2138a550342070c1018a9d15520c4462d47998286050475687988f4b048c1768bc9026631423ccc059170232442fc823f05261cac3cb87b518cd1c765d78b75183217e4149872b0f2e1ed42eacc07052b012c5df8141027e04cc0968c0517ba0bb40914177904a0d4c1b282530f4a2ebc44985f90f3205dc5a282950baa1c7460045d58f4a1e640bb8295168a0d4c1b28253104a224c2fc8baf004a050c09f890f0baa3a4c438820b180a2264374872d18762d7a526c4db2195226601284b9095e129c25a889900ee01647cc489982662efc0258c0707f23022438c025168a088460882ed17ba0154438807707fa04b4603804b177d21c62ad85330bf212e425784a7096a1bac3c7858507f63e622eac5590ae2302460880590a660fec8384295968a07745a381ff03ae15c460841778f321e940bb81dd168e07d40fb81d70ae22d6a0bbc5d506a60d9412988250f4a224c5d785f9032a1c5c3968c3b052a050c09f80d7076a04f409f81770a122ee22eac79906a60d9412988250f4a224c5d784a7095e12e425a8e2f004a2dd459e853d03ea3b6c3898745113217547128b788bab16742fc8b750a7a00940fa8edb1d421e2c389817d001a003c1a98361149a2e242b8820b1d26)) (q (ReplayFast.packedGroup 6 0x2ee629981f10b092ebe267837d0d2d2e860f48c48973b044c32a8bfa971b38d41db4b7f821a2faa5b0c1e903fe30da5afc4e1211a38c47684b5383f6309a5a7c56f168b183c2c9482584be3e847a74425884a12723fac13d027e05ca2cac7370ee5100e2a2859481f7050409e80290e2e03ec5b740ed8ad60fca075c0ed080603ac5a2836506a604f41ad813f02e205cc228844d0a120f0410787f488072094075835306ca03b4201803f049a04f409f8173089617225a3cc6b193e0fdc642440380fe03b21f2c54f0082100c1f24b4581da04f409f8173167f111c042469981e61a6259ec4b9095e129c25a8b8104763e6255bc5e704e52ad60f48f6e8b8f151430085c694b701dc3738e791ef60f6244acc1918b633345ea47f5849a17222eac13116f9066603b8efb1e9d03b607685d517120664075836506b6322452d8273112a32dc644856316b6009c63783f90fea0a4c2084a9f83f6315a3fac141028604fc3fa875303ea07ec6088c5700922f440968a8b971a2fba52dc0ed0baa2d6c0cc8cb71712050c09f8a5b18de0fe43cc80d71755296e07588958a9e10a464f83ff07c117562ea8199204121de5bc8c3f185e1e645ce46c9804e00b45bf45d582860d4c1b286c9049a03ac3078199027a0d6c09f80d704e6175475e46c98d92209609e813f088605ca3c8c7910f4a1f46497827f130d1e9613e828512751e46494879112a11e5e74385c48f230a2c4a246c981d6183c2e4428f8ac61d4a0ccc0eb0c0a0a3c36481988e5b32141fc8c6a8e2f00ac0138b748d9315147ba856d088216422cbc1f51b910666075828f0f2203b45c48b5b18de009c0cc85971822150c37486c920dd1ba61fc8c888b2f2d6c30285510e2e165c364c0591911165e2a88f75084206643c88c6f00ee1b9c73c83d90a161d4c64441998b4207740f481f503f630dc6088c57030e15d42a890f30332003c297428f81d61814076836506a608d412685510e2e1e943e88b89193e009c0a181411d5a31bc6448059051e15643048575009230dc5e881e9025a01dc5f786e50b2e3b7c237876c851f322402c8027051e32fc2b386c903ba07a461b824703ae2eac12c80891f251b262b38059028204fc03b86e51dbe1e143b6879717dd0a3e64483c30c0a1ba414783b519861aac28186c88dd307740f481fb186e3dcc62b428f80b2009c03b88250dd20964396828e904b009c02c80770dca1bdc76f86e708762eac3a983ed1e0e0224061850f186e1b440ed811117dd1f46075835306ca09342b685510c0a16842c887b78882170a3d2c0ed01d62d6c5ab856d0b6d1c5e0a181411d5a0fd438b85c716b51c5e1fa871707f2171c644471787ea31bc2e3c56d0b2103b607683f501d6171c1fe83fb02ef05dc63345c781da0fd40758b5307ee2d3c0bbc54f0e2d040e04c892881fb0ff41fd8c6681db1e740ff889502ee009c07690f1004e050c0a08ead03fe04fc6488c671f621e3c375807700ae015407e8c2f0f4a2f9a076c79d112a05dc013814302823ab40758551030a20940ff813d0b4221dc63383c30a6e10ec5d3808900a641e437386e51cf21bc43a286f707b60f643db80c5084230bc12c85c70aea075c11a819d0336026c0118103179203b407a87d10da121de3ce889510ee05de0a181411d5a05dc5bf4a559dbe0bea0bbc02d02ed22563ce889516ea00ac0bbc177170122665bf87918a9e1e4244ac79d10ee07fc2bc84b9095e129c25a8f991a7e41ec02b805300aa32446178ba717ce091c80382ed0441224e6338871180d20962fa879d01d61814149882490ef009c0bb487180b24212412c1ff0282050c5c28ca7190a009c2ad907b00b2303403b8ead0dd631ac3c78f3e8f3b0a4c5ab479b80ca3b323ccc0890ead1e5e23781248f2b017c7c9479188523dd23b6c05907e103f60a0813d009203f2395c5a11df91c761e584108e2f10a41f046cf8a9e0ffc1f2c42907c9190628383bf02e918260a081431f0d175622381728b6f151430784090b21165e0a0813f02491016202859681d703ac0d7c293194505de0ff90f081d720941a9836504a605dc07582930b6e129c020803d097210cc0d7823f0baa109c55a8bcd027a03c44ee45d5808231aa2dbc29301d62d5a1e8c089013d0a4e09e813f0a0a05ca0d7c025167a010401f803d16fe2ebc5ba81af17120a4c2b6840d0c124162149cb6f16ea2dfc1a983610b6d06be29d85fd03ee1dec750878b17020fdc2ae858481d703ac5c080eb02ee2094012843b16da06545c4856d052606bc1fc8b7f170a18243b641af804a06545c4805900ee1b9c3728e791d421d140d783d1040e2de42b58720835f2dd429e81ae87a300940a081431d5a01245bf8b6f08562e144498b9285272e24412800d001e0d4c1b2825306b607740f481f503f62de45ba86cf03ae152c3ca41af975e3b6c5ba40eb82ee2094012835306ca094c0d7829301d6065421d8baa832b01642fe853303fe0fec2ae907081d701641e2823f004a02241e885d518de01340258c1117a205f40fa81950e261c5c36686f301d6026a2eac3f90e390f462fe853303fe0fec2ae879120f10a4e012823f191217f40ff83d10e3e1cac14982590baa012c5e4843b174e3e14617812d026615d47498be705da31422eac4b9094e10cc44a8c6687a314cc25c8141095e) (ReplayFast.packedGroup 6 0x6bc5f280fa851f005c78440fb835e014c14780fb033315142d086010f6d03ee02c879d00ee1b943a286e701d60f1402984b9095e129c25a80fb033201c43a9850b0a1e158c5c88bb117ea41bc04486d101b204c444a428f835e014c2e380590f3a01dc37287450a8a183c07d9099033321dc44187aa81f703ac0378ab501f505c61ec8e731db503f62188f0e816f10048484047835e014c023857106a604f41ad813f0c1e05cc0b884470a12100c10583c0808f02dc00380eb008a011c012879d027a30ac6008c2f00b20fe403b8bc10dce08d473c8bc681f70a3c61f40b7800e03ac02380530f3a06bc0db805701fa1cb405b80fb1106066437287451e9e06fc2b58c908333009403b41778ad63c5207ec1af00a606dc07e40b78c0215142d08007016e03aa07ec007097212bc2db856d087e03ee1b2835b04e621e205bc5c301561712039c0f301e22372029c1af00e6014c1fa8f8101fa014c03981af07ea3e043748c6e80a71e7402980b7186e322407d856b02ed03ee02980b7186e015c03980fb18de00b403a879d035e066403b8c110dce15445f5824b036a39e410f82c105862f442158cba858b06140228022816f014c03980fb18de00b43ce81af027a050c6448059058a30441258045016e108452d42c580b203ec637819900862f442a18059005a1e740d7813f00ee04cc37386e518ae39e47508edf0856065c65d82a90a9a18f430e8cbf0f0a2a2a0ccc0fb18de150c016879d027a050c03b8bc10dce08d473c9067016d03ee0d780c58a9e011c7fe405380e603140298025005a00ac0d7813d028610bc05b824b1fd2301a029c1af17ca06bc029842f01f5014e02280070f3a12e425784a7096a08d40298ea10ef60b147cc405380a61b9c03b4053828604fc02c805700a630bc5d3826f01ad03ee09e80b4818b01cc3ce8141027a04fc062818703320b14648855b0bf603ec7d8878f0dd601dc028805517ce048c1768c5102663d745e440fb8f3a06bc0a0814318ce0f2c023802301f6014484142c58f3a43c20ccc1870f3a06bc0a0813d02860094000802d00560b142fd80fb0eae066403780230796224c061c24b018503ee25c813d095e129c25a81431f3203ec63342c5827a050c63b80fb1831066609e8143174a2e6c07dc431049602da062c0c50abe01cc3ce80fb192204440bbc0250ea504465f281ae81f7157c02b879d04be17ec28640c580e61e740d7813d028630bc61f85fb10e230041258045018710bc05b40738f3a06bc075807300de03140bb80c316f230bc8278c3e81871e74075807300de03140d7817701f601b408886c9004e00a45c08b7101862e445b7879b026214d45be82c51725044607580510f3a01dc37287452016097c07580510f3a157c03b86e50e8a070416a8edf06b601b42578c9117ea329c3c383f10262334c2378c5b0cd6190435a40fb81d601445c48c37196e009c0cc40c5887601ca061cb8916e22de45ca83fb0f0d01ce0758051002e1e740d781110aa201cc6448ba71702022401380fb20f21b9c37286f10e8a1bdc7c28c2f00e22f9c06180c504b2098464885a10aea3bf42ea81c90c0a168402884af096a1e4c2e1848b08823f5a2eac1af0aa203ac2d08007036208d43029001013d03ee1fa83fd0852319a039c0eb00a2001c3ce807307f615743d88071209a15741fd879d16da3d2c5b880fb0ba91ec61fd80eb00a21e743d8802716da3c645bc47b18aba0fec3ce87528f331084366c53707b101ce0758051000e1e740d78b891756009c5a980770dca1d140398bef00e230dc2b587b080e706bc5d58b8901d6001c5a98799196e1684028879d004e01dc37286f71dbe02240888551002e01d4083878500e632fc2ba8efd0d9a096430287938b4217cc2e184410cb619647eb80c28e2f168435586030be51b360d7800716a601443ce802700ee1b9437b8fd0822303ac028879d035e0d941ad813f1dfe1c5c0bb80770dce1b947508edf167a0f143c9825904e2073c13b8071038a1b346088b8917562fbc0be906f04760224368850b140e04441f846cd878a03ac028879d0e2e01dc37286f71dbe3bfc2ae83f111322e6c5ba8bdd01120304088811310b21b3244cc0eb00a21e742ae81af1a7e406444c4b3d99122cf43bd8c088f272d3c3ce8717035e05dc87880eb00ea086c0e6807100a21e7438b81af02ee01dc3728edf0dce3a8400a8c1117122eac5f78dc920de1e643c28c6f0a8232dc65f8793197505de075800716a60fd464483fd02ed2d4e1fd83f9193e1b3c6374b4fa04206bc302879d12223bfc487827f124503ee03b907901f52d167408696885310a4752479d835e07745a2879d16a62fac0758b6100de2d3a5a9c1ff03ea30425a7c79d097212bc5a7843e8f3b2f343ce4b4f968a07745b08575153e3efc0ff81f517de30442a88beb01d6001c0d982c1025a2f4254fc1ff153d2d165a281dd0a8a2d3a5a2cb4506b615c4257856d0d6e2f343ce8b53174218341df86c297432f343ce8b450ae22e825a9c1e916a52d160ee854516892fae0228bea97f71bc404d4beb8aa2092c0d84be5885e3c3a5e6cbcd17af00ec00380ea97ab183c8224bcd83ba021403e840b081a01ac61981eb193d2f1e82a842101692f1601d80808c8304f409f86409783150c01c87158e2a3b6a5dfc4e102bd)))) (q (q (q (ReplayFast.packedGroup 6 0x10fa7a5c415087d3cd625b843e9e5f15bc35b4d1b9dae3c9412941e583ca346a779c4cf0f2603c47794eff80ce3bfc03e4f198ade19a278ac37d1c823c263848f569dff002406b4efb89be0e7c26e8113193d3bce8448e4a9d9b0e748434ec7870a069c07c82c89d8b378c6c981311a6d3ab601d824c9d3f01b476b4e31845209c473480bb0b9e38c45df440183521002358d08b03aa1ac274cc06b1e413a2e03590049c6338c485a4e878236423a73ecf3d1fd539ce1148cba9c5f0ebc7214b6d8b7a2db265dc3af19753896053824c9c43047c1814e1b82160b8a6cac4e9075a198c6614d4d89c23b4269dc0711f79343e00381d283cb343c0f28d3a9a7f0ea4114838503360cbc0e1824f1cd2180410c4cff871a0c541db4b939c8238ec0748b9299f713cc1d98c0899a70d7c1684ccb86e21a52663c6630d6d330e2f186b69977179c74546a38c9a1a8a65bc19b04a132ce2df8250994f06841644c0d8c863b02604cc0d18122e52637c5e318dd1b261ab835f0d91328e3d58c9f9c62057264ac7ab19fe0572648d077191b128425884329913062c5f242b184520ec42f282b1083215dc73446f787261bda642d0b51d322efa5f7c5f117dd32061ab82c898f70d7c82f4c778d1a08b41b446f78f721f0c37b8b8498e7019c0404bdf815a2f7a637c4ef0d6931ae3148898982303446084c67833616a4314840098b7066c10c4c57899e1a5a628c2970e6d31363dd86969893034c7da4c4382820a747214c33899e0df461981488193033c0644c3f8cc60c0a61dc62f1c4130de1c3829d01ee0b348018636815303e40544c339cc638ea617c62b0f0530ae31b82ca8bbf0e1412185de84ab0e142de81a904a9309e03881d6984318dc1664c1d81ee03e40114c1986be09ca5c6c39106522e342ad4c158b42093a15dc38506be0aec126445f88be12ea608c0cb004530360ed8e4700de0992604cd4d1c8e01c40b34c07821e04d2602c4ef0d6508c61af835106ca08c2600c35f06a20b2a064c0c900452c261e6843e94572c240868a2a97eb0b2c166804903612fbe1d88e8497cf106c2d34be5853a008a5efc4d302ad2e4e31482d08cc319845c94bdd838a033c13a441984e62f7413b4417882e106411942319cba08c41b44bdd80de07625ebc3b11d052f4614f8368979b145c289866c96df2dbc1684bc986d23974116852e97370e145cd4bc780e2391a5dcc1a904a12eae7268f0c974f006409446218c4214ba5d2c06704c92e8604982329737093c5ccc2b906d12e5627983b30d6d2e4e32d852e9723142c0bc4b89845a412a5c2c6e1076d2e061d5836896ff066c25382c896fb044c26f815c96f316bc8564b75834608825b8c22f0a192dbe1af82548bbf053c16445db8bb6177c2974b6d870a06a45b0c229049d17762ee85e10a5d2d5e0fa906e96a71a147634b4f8abe2ee25a3c37121b12cf625f8468846f0dcc11b472d8aa61cb255ac39d212d150626b8e48808f15040234a8b80b2414234cc3770d31296e26f90de880b1524202499186ea416a44cc38520f922560fb907a8e4301b47cf468780ba1c822cfc6870b3d089e0c0822690b30de442c47ab89c21eaa26ec39909b90b9e1be82e68e2f15cc38b4893898e427a215c03708550d261bd8348910711f474f487983d63e123c2c0630f0921de70d86730cee377a374c4f10dd121c60268f3490b3133486e4855898a1ede1ba84f91cee435a3d8c26121691eae1cf86a48f430df426787030f7605248398e3a8f27131c078837d02911d5e0e18f2e89bb1374779472d87c2134c86646f789c238cc3e2815d05ba1a92374c3af01aa059a368c4d909f11b2614e84028c83071c2f08e688c7b1aec3b445d58d9639fa2e3c6cb017116de26b8ee88b2f047c3d04105820a05722adc4df021a05722a7c4db0d0a13ec76387730b9e38cc78f80bb02bd143e27c8ec50d4914361d48cfa8a1713cc1d986b28973178c05c44a786be0d3c0cd824e880709cc13b808d20d910061c2903b05950d6e1b8902e85cf133c0a542e582961c243e18696858b01bc79042b187621794358429383360882132c3b31f6506661018f7282ef1534395417185ce0d1c172411180ae402a07ec14102860b1207dc54d1e99030e28186c0808f0ac40cb402980520a4c5ab8bd7035e011c5f280ea808f011c149879d095e12d4035807900ce01a4241835b06ca09c409f891111e6247c0868110808f0a4c06180eb06b601ac1b2806704e203ec02384af096a01a424181af027e03f44c8811197be09745cc40fd87ca2d1a07dc4af096a01a4241813f129a2dfc47b4047818603ac0d785c7008d02de2a180b681872f5c08840c180ca05da05bc03902e1014e032826480a300e42a18eda808f12e42578067087d00a60d780470052014c14980b70e5900a60d78053008e1004014879d022203ac02880770dca1d14060806f185e3d3c21d8c90818312bc01484a7097212d40d78053008e02dc6338111170210043ce80eb00a201dc3738ea10b2e3e6437286f70e8a0f0c1b2835b174e030c0448c9104ee3d3c1308c2f0182081c03888551fee2f9a061c1990b8d00a602980fb004e00a406186c916de3da45c240c3835e011c07d802b005a030c07e8c06818706bc023813d0286030a200c02b005a04f40a180b70d92030c60340fb808e) (ReplayFast.packedGroup 6 0x178c5ca84ef23020a6c32d8369227a0354374822f16120bc48c38114a27b04f41c386890766460414d83690bc62e5432d8e5d0d7613bc3f9913d0616461c8c49051a0a209928c4c1631742304428a8c36a0a3414408a5187870e03e4610d05f184144f62f18b950c8644f28c2c31d12d5460e06a85e3172a0e1c27780f9089210fc251861302ae41f48838045044145fe8bf867aa303178c5ca86430d7625ac18e913d8d7644f28bfd09b092d45f682890d4974f1aec19d917d002300445d3517d8bc62e5428e84ef076630241c3813d0d1245ec1198bd106d219b415c8f2f043545ee224907aa2f3254c1ad894aa2ef09f4140890ea2d314ac290866ca2a309ec497513d93122604497837b1875386e1cd855a8dfb04fc8b481668df704d437d86fd0e661c0c17183411fad315e1be87030f760b9c62b809722791cd670d829922a21cd28bac10d1ee6156a15ac633056945ce55a8e5f16f145c644989a6a18b0da41748270948f0e0c8624a2b948e28aa8b7c26705e945b61988333054d45868a191610a5d45ae2aa863ea2d303841b4503fa2c640fa8b3c545043138960ce8e24a2cb0fec7b340e185ee03828b1c0190026035a310ce4d0c4212ea8b0c28f003a035a8afc2a706d10386070915d8c460a9a5efc38917bd456e0388e90a21b0ea48865159809209328abc11f0dd145561b88696a1e743cc7c8515381e6392a8a8c22506e60d2a70dc299061e386a8a7c5130aa2412a822c39f2089453600480190201452e053815699470ea40e1839f09c21d5c6518300a273067489c5149833e08628a3c06f1e4945162a885c2856b0dd415a9108a287006c00a80d6a2770eb4277913b0bd21ada8a0c6510cf544fe247847d224144f62d48250a27713bc29786610bda1ada89cc0ab049944de312845b054d442e1d18381221543ae1cf90eaa26b0a8c180513383860ea4718513183860ea4734512f8d160a941b4512d9c661f146424e6b8c6a131c0798e6aa23f0dac88f512b88761852894c7032211449e1bb8b78a24b442473188928f9f0df43e487cf1c822e12891c185030e0862890c43b1ff10ad607a82b4a23f0e4c88ec323076d446e3e29086a233043409a4cc7875a331a88bc3a1218b0cc41e050c18be209ca13ac1c30a1a09d42f5c35f0bd51c461d481c30662431438887cd0f5642d432185cf21814316198839f09c22efc0ae80bb020e445c2864c1982b6041c86287570d56306288bc35f0ead39061be8e40a22b070c7e990c502c614323cbc54d0f2d444e0e78270a223093c022854b03652f5e2f88bd6a21f1aec73f510d9c661f1464a835f1909442e1148e610f921c346424e578a96094237ac4cf21fa395a113c6f5044d44261ba84c901ea0522883c6e91d2a4372730c37d099e1c0c3dd8e60a2070e8c8814c85873e3212881c22922052df61cb8b7ca20b1ee43a351039ef217c47344e6185ce398434b51018452425e1d790969c831c0c3dd8e41055e38ea87fc5470c7139be1d183c0856b39bc15a50fd8f8213fc4c85027808a409a87dc04500860b22746c3af1d1943e61b482d1045e068405950f78b4610fa118c3af197643740e38230a06f053c81b50f38022001c05950f189c20e7c0ae4bbf873e2efa874c58121d240ba876cf3d1db143ae1db8e351a9943a63178e08a1cb13cc06a85f11e95028e11780a31f4d438e2a58547059d437606a90dca1c303dc85d4a47821e042c52350df8b9e02ec13a50dd8bce09d228ec5250a3a19b286cc5770cd917ae35585eaa1a3070c10c50cd8312061c139508d98924232856c4eb0d6d06c6164905f0361427e1c3813d17a209cc0e3852ea13315442e245eb84d20c0208dc5eb0bde14ba08ac11b022a008a84bc0d50dd24246841807104e1423e0248ed4a11b09d486881cf00450b7e1cc84e10f560b7c0ae4bd18d162f42842c043008a0b3a841c27704e215d40ec507d870e41ec07c803b02ad41ee5d2807e8153134c1c380a8a0f3039c7ae4f959f2a1ca40ab50738c3a166c31b4c3f8766047c61f4ee78ca23b9a838c45b0975329e1c380f9194d41be2748f4a9ee73dcc387461f859a417c30f8636a0db1aec0bc50678c5203a47255037a0be40dc1644c9589c20e7c71987c51929417e16485550599416e321848aa0ab112424a5051883a10fa743c3ab1d0d2e0614d8b80a09f38cc52d504d86f640ba825c219044201ac7494417882e0da2822d0870f9a1c442ad503f80da048a818c4ed02cd40860b983a50781388614d8e20a03303c478a500b8aee19a2803c3a70d760f02802c3a70d7631ba801c107026940062798e4c9e5f15b47974e539ca60eda7fec6511fef115c082c4df02093f5e2648fd69fd313241b78fd781e205227e8c06700d609c215ec35f057a093a7dfc24b02ad3ed681883c08d470e543514f6f870a0ae47b74fb381e2392a7d4c1070dd13e861c281a71c493e7e1c281a71d593e662ba85f29f2713bc35a86b30bd219827c3c01103a5328e321810719453e1605080949ef707ec0ff81e91b79327e1be8e4096b742845f3852e96970e7c2708c9f21692a7e54f8b5b03fa2d2a7bcc5f11d8215dc20c4e31873e38c27bac29b05fd2e960348ba497270df45c942e586fa133c17247058e0a3dce37f81349edf09141b44f5d98223fe27abcb4d03fa2d727a6c49f0946)) (q (ReplayFast.packedGroup 6 0x13d4362837f064e087c24a83bb02d2099c5f3821f00de08840d08f2301d6099c5e881a3213602ec24b87750f761e8c1b48a0f05363a4484f90db209e1d02507c0bb22c2072c2bb903f090e413c480866d8cda23d2396c4350c26184421c844522d2112400884f5092a1b141dd872d140f28348bc48399d4a0f843698553059d1cb61bf832709ea1fd424a80bb02d2298c06980cd0e5a099c24b87750f7620e414d8e91083215dc2438a07141b28340fd81fd1a61283668e81ff1bb520e681b83690f47321c5c38b59194a0654650472d892e1dd43dd8c09064e13d424a827306be0d9c41c8a0f03620b34506872d140e3dec3d14a0f82a2393460e4a0d81f23cf43de8486940f413c5038a0f0566283241ccc091eea0c0408387bd10723072531c32709ea12545d090e707c6298c049c49701261dca531c06f03ae42e4289829b0c6e2fd2049c7c509ea1fd405d80931bba347c53184d9219238a4504409385aa0a6c7dc80d701260da46438b59194230d462a91651a3f07f468f518da19e25ba8c3c5470a960b2a8b4c4f5002245fc1df9168a30713643b847a39a2a34d46928d230f4634c28b4c4f522d145fe19986c4a2fb39d434a4ba7927e255413e898a94c7298c5d38a10a2f700448bd42bd870a0af28bdc4f50d89296680c89ac940f294452f8a591df6281a541c927219e2452287c4d90a1d29be54190cf14dd34467bd8d1f03d607f46884d1f9ef6345c0f38d1e88bf0a7422f517991ae249480c891c88bf0d8c14f845ea2ef0e1c64482cd0596061460e516982f2035428a504f89b6293427c839f072e1dcc8278b0ca2a30e6c83e509b830a426a89ec7e704fa1f8a6d9c5511b65056e26d86e302b5441e4a18b7d129943e626184c5098227f2873c009000e035a5e4c3851791438626184c5097e2802865c33b059d426e0c38216a12b0e6c5675041870a410232dc3ad0cb644d26eecddd1ba236ec6ea8ddb0f4714dc87345d78f46175a83ec4db0dc60572639c6610d6d2e6601f8c72857f0afc5cc4fef8d120a6c7f7507989ae13e2836c16301cd41462a9863699a7152c2a38f1704a2093c0218cd29f7301b40378f748023004435d8f8f89ea05ea2d3c4c3098228f228ac5a70a293d0e26184c1162d2f961c3813d14a739745f283688a2b25148a8851514a530de28f8c2b8a2618da604c185031614b428d8c2a97bb0d6c1b88e54968f0c545a34bab89b60e448654195804e06525d0c387027a14945d08bd0974f0e6c52648398ee61dd471987bb0e82136c0ad4741908e20e4159884e8cdb0acc485451584f6245a193c4c3098212fc59642e382ae008c25080e6802313d4008906c833312c421f40118022066428a866d0d761d048bd84ef07662fbc604909509de178c5ca83870d1204f41d98e5d161209948be810717de0b8c07484970eee1bfc09a9185064e0c5448a42e3820e190c3de829705c6125c3b98767130615044c042e3892e1dcc3ba87330f7645e41c78281122a0c5c17147bd859a187461047418022066428a866d09de0ecc2f18b95070e1a2409e8e5d09ea058c3a0907920aa436a3a0cbcd186e45a4608466d89de0ecc5f78c090d760cec0cd90e08a2b066400883870d1204f41d98e5d0bc62e54277829b0cb62e9c1b480d10cda1454610466d8022178c5ca8bef0c861aec185832f0cda36544c489831302130c26b90a5213613e2336cf43050224748c489248a2b04f407b8151175508c63ac8496833300442f18b95070e03e40d380a7049a0d7c1688fb904a100461c38689027a0ecc72e85e3172a1aec277801101aa1ba4584851522fa2e9c5e6819909de178c06a8b090dd22e541d9868921ba441c13b87bd04620d7c30e82cc83331ba47c7823121ba2f7414f861d03321ef4168451589de178c00880d50dd243945ca83b3070e04f435d868901f2460c1858f8f087e09dc251835f02ae43e43148b950c8645fa008d13d070e1a2409e83b31cba178c5ca801105360da43368ba70a2a11143a04ba78bc613bc58490508a2b032c5d085270a2a304408a8c368e8304f41c3868907660a6c1b4865b1cba0bc41328ba11e46149c28a87411eba18dc07b82d08cdb0a6c2f18b950cb6190c8c3830b065e46322d3d17712520a1c4884011888a44f419484ef0766302489e85e3172a190c1c38689027a39742d38b0904ca41f48be851d00222e9c119917b17a219b4797821f231941f61d984ef0bc6302489e8b950c860e1c07c843f09461124309815720fa011410d918da2ee3d0a2d3c4ef0766302489e85e3172a190c2d38f23231a112483d8f4322ee184c10f518d89de0ecc60486890d760cec3a090e1889241ec309821aa0f3304414e90e08e830e1c09e8e5d05720b041b481571742058c250852720f1169e89e85e3172a190c07c85a71e860e3c8c083b70e821b6c8bb81a1059e18a433d518186da0dc449e4f4392a646244a545a7870e1a2409e83b31cba03e435d84ef02c60cec2f18b952302197c32c8c0909ea169c7a1807b02ae12542508482a31709f449e45a7801e068410d85e30b16183429786370836334c2d3518986e230ea8c0c3b3227a178c5ca8643070e04f4344851d17420da414b84970ee61dd43bb87330f761b6c8bc838f0cf646044bc8ee7136546063178b47126a16d44cd513d870e1a2409e83b31cba) (ReplayFast.packedGroup 6 0x6fc02f4717990e0fdc63643efa0ee31a20dec05f037a06fe1fa803f1db106f610982051872083c62c8bf105b20d741b381dd007e017c1fa8c8b06c60bfc3be8fc104e22eb412e84ad02ce286c39187390ad601947ec405f8426017c645805f04261c5c1028fe31871017e38b8edf0e8a083c0ee805f037a06fc7838be8837f157c8158f0718a506f6102805f0e2e3b7c5f0919f1862018c1f7405f840a467c0ee87170e8a017c0de8879037e070412c8b9f1dbe07743a28f4f03820b540df825910f212dc34584ad094a1a242598ba30ce215cc74b8bb0974711bc1f88e9717512e7e16a820f173e3a5c5d14b9f83ba1c5c3a28f0b1d2e2eda0dec05f040a1c5c76f83ef1861017e8ce81dd040a1c5c3a2805f00ca46945cf81bd04be10ec64941bd83ba06f416a8e96973f0d9c345835d0d12096413981bd0ae60b5433883eb88fa321a02fc2050e2e3b7c1b3835d07d609cc618805f08762e7a736c47d0ccd0fae618805f173e0fac736519d840a083c38b8edf0e8a46748d28c3100be2e7a8d2c87900ca2ea28ced1a503ba467412c91a700ca06f416d8c9aa34f0d8c1ae83011862058c09383eb88de0faa8cec36306ba46728d2cc5300ca30a28cec3011d2d3d8633b8c548e2f1e2410782050426077438b8c591872322c7b08213040a077410787890e2e30e464580c104263304645820518720774345868904be32e47b382d50f4d3dfe346868b030a0f2c2ab852e8e2f0d9c1ae8f7f233a1c5c8d1c43b04e1468628486c08e2f467c38b8c53185210ec7a28ba2a33f15742af8c308e2f1a343448eb9233e15cc2f985f51e7e31d438b8c82a33f3ae43448677013a32b40238cdca33b1a3434581850796155c2978573233a315463184070ce6317a8cec679233a19dc656519d880e19dc66c4f7f9efe314c6498fb10cf231a464b8407190d3dfe2ae8f7f18ba3ae466486891952011c66b4f7f8aba17ec7d885850a6a3dfc8048c2c9eff4024622840718692ece7bf8ba9173e1e6c5d94f7f9dbe1d1443c8c411efe30c28cdcc8b18e20fe45ae51998a6e14d463e47818ad6077c343878100a1465e11e8eda810301ac01f820501013fd62d78ff4a32b46544de85b5133d46562d985b113410fce031847107e5464e07887051fad1b261c984c30d9146462e88b52a31f0dec2d88ff498e70ea4639517b81e2327c73bce770b6d45a60858ed1061e3dca5e2c40b1789409e1619026a25f44bc70351659a6e04cc6ba512f9a6e0fe46fc4f05804e3c1288ec0571e0b07a403b47b58ad63c1230bc4270066185c3da51159dbe0fca883ce1d08c635d230fc37f0c3e0f027dac3811f69436e1ac83c0a1af042c1cb907ca19313440ab4b6f870a066c5b74f6d993e3db40ae46c986e21b4428787750efe1eec3708ccb0cea0eda24ec7af19950d0e31784cb0d06115c26b90a70ee61dd43af87bb08ca1a5434983430846127214fc29f02361b22851c3b70f6708c43a1476b8ed61eca84fc39f210d42161b5911ca09f224c31a90a29edf0e742874a07827a3dbc2528a069d0b0cc488a4375875e3a12023c611018500d601a804686cb0dd486b435386ca00a42d4835304a5153e1cf854e88074334201503789c243227fac4c316893efe1c38c1d19120b42796c36f1e593dee0a0912e9eeb406452244018a8e10027abc37b0d293d1e26184c5105d31361b88c4c9e5b394c0a54df589b2136c4864d239cc60aca541c3910ab526360388f2c89e30d7c3d044a9856624ba1a4d10711ed024e27a905509e213d40b98011012613c41a484450c26348c6fa83bb0c160a4c1938a0d092e1dcc254814f05763d1c54144a9941a3d34149838502ae12a414d8a82895304f41c284a9184120e627484828bbf3df416444a98bbe2f420ccc4a903310d266918449088a20e430984970eea1eec584898f132e24c44c6862f06913d1e4938c9511e53c8e19489169bff3a542404df589e23fca691c4f11fe92f9e27a849496b714bc1168b5a940f0e141608fbe89e313d4224849509e245ec1df81690c260a4c5034b0997421e8e6918be71a61187e1ab834d059513c66fa80930022111430586131bfe087c11081a122f60dfc1d2832702d213c47758cbb06be125c3ba87030f46187c3d08859134113c67fc807109e22c2409f843f096e106c20e823314a537fe6fa84490c2645ec0b484f5092a281a6fbc01b015d37d61df8f8f09ea00440b486c48127182c0494ddd80221b1268fc1851a3d2e061c98b528f47236447288f1230623ba30fc93f0873433c4964435827e2e0215ecf5703f607fc62c4093888a024a0d1c7a10ee9024e15e844922f60efc41c83bb064e068c1c2801109ea12543fa81730872184430984350126034c066822916da408c7d08bd10c6e3d1c0a99177059a0d8c7264093870a346c037821f01250af60d1838522f60efc604844909ea04fc27880cb01a205a426a86110c2610d415e8251034e1e8a15ec3851e8e02c484282bd0c3d2e865d08df707f237fa68fc189049d2fd65d08d2317cf0fdc6924ba187f60ff46fa4a638aa2172a171c387183a32241714a0f8b5200a2396c39f1499068e8b484490022111430886130e5a10d421c84f50d8a068c1bf822103423c8c10f806f213613d43d1c4d501d612540b980cb0f4612ec72680231912037c22e8c208347))) (q (q (ReplayFast.packedGroup 6 0x65603081111efe15dc1018f1918c504461fd855d00b2018410181dd032a313c12d81111e7d096e0169074832b0654030825b195604c45fc867719b20b1e23e80c284b7018412d82c7026604c45e78bbd110619dc5ec425b8aaa1a2c31f419580c2080c0ca8679189d06560ee806104060fec2ae80591ea606520e0c3fb0aba2952061c68b0d12030a0cac55d1e7e19e4088c5f51855030e2bb866680c3017c0ee88a702222d240ca8c2d07fa467c61a80c30f1639e403040c38d123cfc2fa80c31895018608888a700be2d240ca8c2d07fa01840ee82c3188a07043c74211809240f20e0c6eb005a10ac5e180490582040406d8be100aa01da0cac11118620444453805f169230d42ab83ff0f8e10a45bd8195187905fe1fb842a822305fc3c4874500be018408888a703ba0b0c5b2867316d2070416a82f11e722d0a0e0c68b0d121e9c5aa901d16c505fe02f806102221a240bf8b5116b22dac281917f04b505fe02f80610222229c2af817f16ca19cc5b48b6b03820fdc5aa41c183ba1a2c3448f3f1f6217d45b186c306621e9a0bfc2c300c10446453811102fe0fec02b848882ff321c088871f114e0184108830b06aa1294161859f009a3dfc0e0825b07fe1b3c12b832f05820ccc7528157191e05fc2b9844f992e19cc64d417f8bfa157c0bf836706ba1a24139844f1926097c2ce889715c2278c56f8ac70f06193431586a88b9719cc04e459f82221d143c487230dd61c7c73c8057114e1a3483183f518d23c145a7802d0d9a2e0c64784210aa2092c2e54111914e077408883fb00ae21e4209cf4f192610ec5d4425b90e201341b3835515d1070629a8c968223018416181dd00ae01844538b0f10f2157c0e082d50222096412d8413176a325c74b8b0d17f1104e03088a7161e015c12d878f0dd607747a7855f03820b54339862d005a447212dd19903ba015c7a788790abe070416a8b4f0b0a167c339862d005a0f0c088828504b6077402b8f4f0abe07040bf911d0dce1bac73c86cd08263dc2316c68b0d1231fc3d38c788b3f334421d8bb488271a24319862f0c5a1c9c209859f0f921a8c592833315e90b0e34582c322d52d3e2fe8b4e961f3dfc0268eaa95f70efc33748a795f601841088c3903ba322c8048f45114e32e257dc0610422017c1364ae984ae1b3c12948258bf22092030c05f00c2087a453c43b17590fae34586890cce19a423782d51e910c5e02f81dd00ee09b61fa88a680c32fdc030805f06aa12b41ae8363096609b42c3856f0b120c041f5831709022edc1e08ee4862f0d541ae868915d20f0418b8aff15f62bde3258cdc862f1a2418b8b0f0c9a3372574c6890d821b0c0b6812695cf2b9c57b831115d10fae83b83ea914b1a248d043eb837e2edc16dc717193909b60c2854b04da2fdc030868d0d163dfc29782db18d200b41f583f50b22184c64e43eb83ba1a2c34488a507d6199a452cc3100ae326c87a8f7685b70d741b18ba307f23d9c1808bb106c60d7418081dd0d120b6c66a858f118219344524cd598962edc61a42db85b622b43258f4897630774623902d0b1e2ec48048cd4a05b0c744524f6797460fe40ee868b0d12199c334846f08fa0b5461a8f499e921ed25d1cc6d19062b163098bb684db2e8c5fb806100be2d742a58b55158a3dfc1364ac5969215ac03281dd06ce0d7434483630ade15b41808b6904e62d8c78582db04be1c8c5628739205909b65aa8b490d161a247b38b6904da39b40df426d8ad601940ee868b0d12199c13686689ecf2d545a481dd05b63d9c1fa85912057184c5b54fdf8aae3f6634586369e3319cc61b8c5e97ef2fdc6278f7f174631642c38c2b98aa2edc6324bfd8d12030c7b04bf780be087c02f8b4d18a60fe461481dd17ee15b45fe4bf7985207745fb8bfda01231725fbc1dd1762181c6324bb18d1a1a242f9825901812e8e02f8579043d2c362af80570f121d1476f8fdf1ed50a56013853305292c2e0988bf095970fec1fe8c68914f41dc8cd43f387ee41dc5a8420f82622d72030c36306ba0bfc02f81dd095a12cc10f81bd041e15642c3856d091601846568bb719b90186030835d06c60bfc45383f306ce0d7413986891862324c16d8aca87e70d9c1ae82730d120fcc5f08c4105ba11c45628b0d0ba22c2a1f9c6891e160b6c391873907e62fdc565c25f158b2b143258aca914f0d9c1ae827306c60bfc6148be318a63174170847117451c5e64183f916d5083e0c2836306ba0bfc02f821f0a9606f4346868b1efe14bc10f8717095a12cc245836306ba0bfc5d8820f17fa229c5b48c9b07f231fa453c689114e0b6c1708be297fb2d2461883f918592ec61b1835d05fe07741fa858f17622edc62584ad0966122c3448cdd05b6229e456864b114d2ede34480c2976330a45f18c530f0e318a38bc36306ba0bfc62a8c35095a12cc2458bed0d120b6445688a70c9632b2107c4ad0966122c1b1835d05fe1a2445288b9118219546318c4705b22ff20dfcb59190e0fe463641bd8d161a2478c405f840a083c02f81bd037e1c5c1fa907706c60d7417f8bb107ee313c34586890cf219a46158c7c97630d8c1ae82ff0d161a2462986790cd230ac64b4717837e06f402f84ad0966122c38b83f520651c5e1fa90770e2d2e8e12f8ac4973f319433b8cdc889f113c3378614837f) (ReplayFast.packedGroup 6 0xabc231800f007e29a42978b5d0aee07b461c404784ae1a2c02382011979011e34481950a6e14cc023419582fe009c0f387890e8a3b7c10881ef18be31f40ca829516ca0c1c5fc877d0ab2311214ac55d1515079e0f3821183de32aa0f3c55d02fe1a2c0f382018aaa18da0f7c5551fb1079e0df8c5f052a065610081ef16ca1864622417f805a095c0df8027032a0b0c0bf8cbd19b215748cc82ef188a079c3c48211052b16142fa8bb719b508460f8900f16c9079e1778c4500ca157434586891dbe0fc423786670ae61e6c668417f832a00b40bf81e719b905fe0ca8257037e009c16d82ef02fe30e41088bd30b2a144c80783eb03d22d72108c29518e105fe17785f5037e009c2ae817f185a08445e184631f1a07fc8078b488423009c160833d04210bbe34586890aee0bbc334417f8bea05fc0f3c50315f505fe0db82c3233215740df80270d1208441f787b508de19ac16a83fd1ed607c41ff845102fe39e43c581e708161242228d00f16a10ffe8078b4085b7065412b81bf0d161a245db821105b6157422886670cd211bc23e82ef07fe30b45e18be10856018c7ac4451832a2edc2bb8c4b032a06fc12b8bb704220b6c1ffc19505862edc03281bf1f6e0fbe1f7875487fb1c7c1f7ce790b3d0b6e6388bd3052b10ac3a48edf052a15dc7838c38852b1a2c34486670cd211bc17787b51871084612b81bf004e1654160851306720bbc807821116ba0ff461c421196d6312c0f883ea83cf12242c24195805a06fc013868b095a1a242598c6d195a0b0c6558195179e165428986671e2619a20cac68b09661a242568ecf186a1d2c215402d84ae079c0ca802d19420b6c208402d832a079c12b82c3081600b431f8b5c805b0ffc0f3853f0ace095c0df802707de165416085310aa200b4347878b0f1239e476f8785042203fc5f98295029e2dca016c0270b2a154429882c1005a06fc65a821117e21e143aa8e7907b2109c07f814f17150fbe1ff81e7032a14fc16184510ace095c0df83ef197a2f4c21587491dbe3f2c3b643ef80b2159c0df85371f5e1a3a0cac1e707fe095c1f781950586159c0df80270c560c1c31685370ce62d9434787891dbe1a02347c5f5037e07fc2c246818ace194e81a876c8c7f19cc5b2462d84ae18ac16181bf197a263c231821117a518ae25686430966122c81943ef83ce190c12b81bf004e12b42598ca109020b6c5ac83ef17da11c40ff8a7887df31b41ff85f504ae32840f382db16b206fc01381ff095a190c25984810ace1a2479f8a7f14f21e2432a87451ed629b41768c3483cf095c0f38f611941079e12b862d07fe079c3058cc483cf18b412b802707fe14fc0f382dd060e2d740df8cb9198a184465a853b0c561a742ce850318b22cec3408689089221741f78567078a194c393873915150fbe53e8a7b098613dc3ba875f10ba167429d8567078a1db43aa8e790f060fbc7b8861b026611a216ecc590c8612b41ae836309662fc4245830308e20b74539462b8d1218aa0f3c25718b2009c15e81e70ab230e2316c53f07fe095c316867718ca020629b81bf0c160af462e879b08160204614462d8bea159c0df80271e7e1e2476f87850cee2f8c1838a8b169918ae2248a7e8c33102c040453f84ae06560ca8c7087df167430c87830302060c433886310ca1a7c1f742db810e0b6a183c03f08160c1a244cb6b03e2312a1ffc53f114a32c41ff82c30911167e66d8c8302fe2f6a2cac04920b9156601f840b1b4914fe12b8ca1176e3312244c64317fa2e7a1ffc25707fd10a6205808287ff2edc1f9ccc50ce6336a1f7c68f0d22165427b42db8ce632aa12bc25708120b6c2a581bf004e0fbc7ec8c6d19560fcc5e78ccd0cea31521f9c56700b21a24231842b0e923b7c3c283f117da0fcc3258a8487e707a40fd8c351d7631521f7c257081212cc2a582db004e1a3434584ad0d1206141f7856f1d9e0fcc29743fd83d20faa1f9cc3503d21f821f7c257081232b212bc2db07de009c2a58257037e0d9c1ae83f31d7a09cc4a38689133217444ca43f3804e152c12b81bf0d1a0d9c345835d030a184c1f988610a5e15c4139831718950fce30983f30ae207a462543f38a9606fc346868b030a1fdc29743ef804e152c12b82db07de184c66b43ef837e009c75e8c4103d2246218bc25f14c10b6e01382db081a2e6425680270a96095c79a42db804e40ac2cc840916b109b6346860f0b85096e5628c9c84af15b429f41bf84b6095c1fa9077037e141416d86890c261b0212dc25b04ae09b217dcacb16aa0fdc5a8425b84ae0fd412d83f316a9096e1fa83fd07f60fba12bc3f5004e02120cac6770ce6313c1618c7c808f31b463a8047190504463058c9c80c33d7c5e5405f88821fda013c05f00c2009c088820318a604c45f481330e362f2a088c111004e01841018c530cf2325a088c02700c2081c645405f804e017c5aa4027804e017c030820716ba080c5a6868b022219e431b8b6482230184103805f004e2d741018b4d0aaa19e45b2402780c2081c02f811104da0184103811100b2065417d875b0dda096c0138b8b04ae328217dc1951efe156417d419580c2081c088805918e200b40ca825b80c2081c18b419580b21b9476f81951f0633020cac059018611bc1f6411180c204447bf8577032a19e433b8fdf19b1)) (q (ReplayFast.packedGroup 6 0x170c72d4865889e202c0fe84370b9e0a54293820f0f1214642e1835506ce000c42e86c710c7333c430824f0851218645a8b8111a521763c4816910921d0427d884b89b2136c42847418ee61dd43e287bb0e8242d424488d29093000c1b38355049d083e220877d117622f4460835506ce000c26c918f10ea02b412641fd909205a43448021002e0f3c21b877d100207f410782ea83fb113c229880b03fa205c1a188049093113c344813d0a3214ac1e586cb086e39340a886371bf2441c400484782d20ffa421c74d16a60e7c3ee45cb8b9e386470a85ff0d56172a419c5270a32170c4258847109e21242d78dfa841f083c241482b826635a2413c37116f1181630284fc8fcb2a0c71a90ee8fc3079c41646f1821a41f229bc7e10d1214dc277877c8a6f1e243f0813d0d123e7429b87e48c7b0fd4378453789ea0f341e7863d09e6178c21f84490022058c24a8295090622f429b88a08c7b18f441346e787621b9a31ec63d079a13bc2f1843f01762eaa413c63d002e0f3400e884f09de178c21f801101ae20f47608825864618c4321849c8fcb127c85f8017079a00743f248239d960eda3fbc01118dd1f962f1843f0972035a38dc13f0e351f8631e8799876a3e3a31ec017079a007427785e3087e18f422288af09821e6406b88431cfe136c00884f7116a227c3d1d0470ee91e6627785e30c7a111445784c10972004445a889f03de1d1a3c4c4c3098223123c2c0f322d11df609e84d31c991d3626284c110511d2e3b984968e471f843f48283101d1c8664083c08e371a248004715a212422423446f38d123e72378c49505291bae08081568a7b0f341e585bf0a791b9e2f282768d9f0fd424a46cd9c7a43ba354c32d1ffd1a8e1b88b8c8d3f0dfc347469d8c9a0c6c0dc8dc08d2336840f48d0c8d1f0a6c19682cc8d0320a441788230c7f07bc159462d86e233fa315c29b065a0e8417f461984022162307c5810cf918160f380f11199167e46681e7105515661c9850e8aaf0fd429f45558cce2bda29fcc9d0796005c007807f0e2d14f626980ad086514de2618537116e1dd43dd88928a6f41e445c453583ce20ca299c017001e3c3c075417f827a13440bf448991920acc446444f888e113a228c003182e32d46648895171d113e14a87f6889b22f40f3882688573864214c429118616d444244298b5e16c443d441389c6120a1ffc7d707fb079c40b43ef87463bc21edc53d232d0cf611e8050860f08f43c04275875a09d214ac00f07ea005c03f83cb060e2e8419e83cb060e0a545d0433d8c2644ba183c30707b6184c19e43db879644ba1e8c4eb09750cf61e587a2860f0f2c5fa82951a610bae1e78f3685b7203c40b85b10fc90b0e0308822855f3b0c09a429587ea148428c8590836706cc64f428f9a462162136c017001e01fa12dc49704af1dd4381879284230dfc14d832d0f41083e331812284031c0c3ba849683fb11043fd41ef84621f020f3d019100107061c983b6837f133c27c41b39cc62eba0cac62901d230ca0bfc68909ce3932088c09705c9026e1758fc2810f01640158714810314e42c2406186f616c4261869680ab08fc412404d80720f6a001c003009a155c75440478cf232aa019cf61195900b61be8e55175d009e0f581fd1851000e001802d191600b412d8c868007000c0168c93190e04445db8c9c8007000c2e78533005a06fc6348617170600cc7d8878b0f1239e40238b5500aa06fc0139027192e10ac5e582c11fc901560df8c5302622fa40f78c9708560182023c02d000614cc0df8027008e2f14643404780ce01ac5d94033805a000c0df853318d2185c5c1802703d607fc618903916a9000e016802718d2323c5f58b83006605fc645800316aa011c0fe81eb18a630c47e48087089d011e0138beb170600cc0bf8c8b00aa324c0df8fb10f1639e43668421008e184464e4055804e000c5aa8db3046a2fac5c1803302fe322c0df86890c0a011c21086cd0e9a1bcc1e88ba9173211343608c9c8007009c5f58b83006605fc6458551037e1a2c0ff80031f62324c302804700aa108461886cd1dea447202ac72b08822182001c537004e2fac5c18033037e1e2c3c78e790de21bac04083db00ee08d4001805501362fa40a280f1211e2f2a0bfc02717d62e0c2a881bf0d1a09b43078421213208d40bf8b55032a30c42208ebc832b07a402b911d0dce1b94378874507a2104a0bfc027081a1662040c1bf004e42bc04080250f3102063468a6280a701ac03e40478d1a4512016c17f008e014c016867918a900b6029804702fe0654016840b008e014c0bf8257037e140c29a855d0d121b042fa82bd0b0a1e2433c81c1169900b63448027037e0f14016804700a615740d9850303ce05fc12b86790d82020462741e78a6a217453e8a7f14f6130c26c84f70ee61dd43e287bb0d4a1a8419f86970bee16742c28c2f0f1506ce029804702fe065633c8c6480a700b412b8cc1194205fc013868b06ba1a241b180530a26199c334847d17e20bfc0ca855916b906560988c5880a700b412b8cc102fe31646508047004e1a3434581950092014c2bb82c7051e2fc4214820e80a731640df80271872014c8078b5c80a707b41f585731972014c5d6813117e211f406d8720832b31646388629004e1a34345835506c606141668bd30366) (ReplayFast.packedGroup 6 0x15740018c250a7231940f9842d080e320c01c83f7032e1c64750874f0f160f642c28eb9084217d407d8cce885b3314632867919b50ffe1ae83630c860c0476e43fd86421f920a3c0f1028d02360078253049e023474443cd8042093a0a1c00f075208a414d8e451886050c1a990fb00463ee488942fb874e42b2119c35f06a20b220dac3250652299202fc00f0aa21caa010c00f01fa03aa000c79500021d4a00ec00b1e75003e00782331015003e00787f300421f5c09e805f003a206c3648816803b1a2438d8e4d0fba13ac24b801d1009017e19484f5001e017c24f8801102e0dc43648c3b1036190c29b86cb0d5d035e19484c50da23b2c00b402189ea003c7f3401d8e162a0a00bc36f0381003e42383ff001e1f740da880f05f608cc405813d09a61bcc40d839f102e130c2a791910fd1003e007823310161fec26087dd05f6005c00e83cd01ae0084216400f836a1f7417d8017001e007405883cd07fa035a216c54f10350f36119880b0ff613040da880f05f6017c1e68f1f087e1fa4277839b2322206a010c05f05f607941148f1f074604f40da83810a42008400b852b0d1213bc76083691c9a45bc153842d094e0762216c5270a3210b42e14429874210a2226c32d1d6510de26c8ab4852b0e748c841e5874639a204ec1e5013a07fc6d841b5846606d4224863d089906d621b8233101614dc0b4884b09f21dcc3ba87c50f7606d422788d310a21d1c451829521ae22b214ac2fb0466202c00b800f040234fc14a444f85f608cc4058169086e14dc42584f90ee61f1471981b504520e8c3ba87bb00be005c0078c85109e38e43a38841107a44c4100829580fa024a0dac80b00be149c2908519079a14ac8b0843f089213a42498295036a287484388b8886f0bec119880b0f1214f47a3442b86f23f5a214c32d20910bee119880b05f618f424b87750f76112443a88bd209a22da17dc2330c7a202c24b87750f7610a4444887510fe18bc17d8ee2885308cc40584970eea1eec40b806106f640bc4654423877e08820dac53703690f3e37c81f303ee077c6de43cb898613e217dc441079d0b6e02c8bc084db0d9c13642c3898e115c079904e84671414227409d83ea077c0fb8d1680bf0274405844b00bd02762e7823300be02743fd85e70fd20e742608b528467017c29b881a84030dfc35441e7847a35220dac449118106be1cc8b5282ff08041b24155836a088204ec44500bf10ac0aa805f001e007404e817f015e06ba04ec09d0856202c0f3809d084605520f3c4970eea1eec38181e7105e181445a41e78fc2079c161409d813a08cc21585190a5618dc2cf82db0a4e14642e28e2b0c5e205a0d7c68909ce140429385190b8a0f341e58e4d08660f3c0d7409d84660bec0aa842b0d7a146429586370a4e171440586ab0b9e0b6c04e84970ef21b742ff86770ce60efc6f442fb85f620b21e7c429119e22242d988c4846705542f8872302aa05fc02f849502aa1a2409e83a707060074293842b0be208cc1b4852b004245b40b484ef02fe017c28c8017001e0f3c2058409086e1aac247848b1d223fbc17981b5043911867f18713067910ae1ff842b02d2017c0aa83ff02fe1a24277877d101604f472685190a5618dc3c4842b0712008400b83cf086e1aac247848b0246041c40084970eea1eec40b902f1126054419f868f20fa20f221bc13d0d1239343be817f10161e241d386b30c86123c769847d086e22ac86b884e886f200428c852b0c6e125c3bb81510db618bc33d8d7b025e365a215c15507fe108e0bf86cb02f205540bf805f0a160ecc89f43fd8452149c28c83810b86094a17dc1e7119d09b6001824e841f0e7c5a9415580be141402f86cf041e10dc0aa84530efa11320aac20f0a4e148421b85f30b9e11040aa84411016149c28c84970ee61dd43e287bb0b8609b409e8169070639343a081531cb509b621583fd09b21a9c4168829105e0cfc5bc4155841e202c21b85210a4e17cc2e784970ee61dd43e287bb10161e2429385190b8605ec430813d1c9a054c0aa8e5b091210a426c86a7067e1a5a107c80b086e149c02f85cf0a320d541b3800304da1b1c2ab817b041e1e242e1886284db202c1e58423158a0bec1fa826d03f90bee4058423158a0efc17d8453041e113217dc0030816110415e822105f60ff440f44238a4e14642118557089a11042e183fd10921a02211c2fb088214fc10742fb8a4e14642e1885c83fb0bec8cd405f889e017c0fe817a85d70de411f814a80bf0bac14a805e85d720040fe844f10161d3429385190a560f2c17585c309aa18dc38d8833092e04ec26d87750ef21b7429a81e7119e23142e58533195e37e470e842308c21b52299c6890d5a14cc7264535889e202c0fe84970ef21b7428c852b0c6e149c2e1882d105e20a42d785ca85d707f42e782eb0a6a206a175c5210a4e17cc1d181fd089e173c89084531036113c405874d0a4214640108017001e136427d87730f8a1a8432182eb02523a1403e85930e3914d62278843101510ae29a88d283fb113c40582950b9e149c2908519027a07f42f98437041e170c4328e4d02a605542158169092e396c3a0442b83fa10dc227880b0b9e0a54293820f0f1214642e186c710c210ac227880b03fa10dc14a85270a4217cc107813d10ca39340aa81530a32))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c20140fd801e03f218bc00f0e550bfe00790a085df003c2ee42dd801e4352163c00f1e1908760078efc8327003c2974023801e008a040c37f0e41018e26184d90a1e13e419f917c809b130c26c8b44808f010c7994027809a3d6c0134041898e413a019c04107c5009e013808103261a2c256868909663b3c019402781020b1c0138b5907f6321a013c0810af2064c00182c7043a1a240138a7f14fa01341aa836300663d84023862905ba018c36186c102de05b44ea8a0b1c76397c3d542dda0d20b247984047808e3152031c003181e30d4636855f00c6184465242c78326000c04085791fb50aae15582c7153a16bc55142c78b6a16c457742ab95e22a942d98af283fb012c78d41f38d1a15142e14191862a43aa040c081009a1a2430991a082ef18342e2408183260134001835506c631640408177043201ac0c881f305923e445e9800318260d9c25b8355095a129434484b31716093474d823b154a2a9c4ed812f099e32845f88507058e2a8466084d909f21dd43dd86751c7507ce040800302ee40a410c41918102000c0bb821900d6304c62c82ab1f2e2f4a0bbc0850103000c6098c5903e60d541b1822102ee0b2c65e82ad14ce07f40018c130102293c11e823b05dd05de0018c1316ba00ac1108c5903e6322c0c8805902ee0bfc638854302662d5c5e98b8b062e33047af82dc862f3a5458541778006304c62c81f306ce0d7461c83ff19820fac2b98177197106460c881fc85ff000c345835506c641a42a982c90c710bbe5c58f811969064e0c9804c85a700f40ab41bd800607dc0f58c0283270efc284866e83231a2c828417d83ee077c61c4083906a20ec13d883680ab000c0418055182d020e11e823b171d0206001836706aa09347c0826c80c717f429d8039047a407a02ac23f16ed01366588081198a0bfc0268003184a077c6258083092101360268081198a327417f84ad0966064c02a856f05de06f40318c4b05e215ac2418191080a0b4a02ac193009a02046628c9d05fe12b42598cdd0ace05f404184811896064402a82d385a61c5a02ac065080a15b466b8bd52026333c02a8b9683233274032804d0102331417f8003184a08545b58717005615247b487c717b62e5c11d8191222a1c4a0c8c003184a1a2c01a819119b60aa431c419388de05f62488cb080c71a2c344856f0ccd01360408cc505fe1a24026846f00c6312c10580c315ee29fa031c00f193a0204662804d0d1a1a2c344806319ae15b40be852f117e11bc34586890aa905f60018c250a9215146418461199d05de139831680c7402464e404d8102331464e82ff02ee013466b856300c61d6c3928083203a312a041c4ad096605f2031c7b507e2312c0318ebb17fd013600781770102331464e82ff00063094346868b095a12cc2b6808310be29f47a0852f19b614c42a48c83009a1d543da8c4b02fb3aec177848a809b00e473c8ea1009a18d40cb40838006020c61241778102331464e82ff0006309453c8083841608546258b6b0f6a00ac3ad86ed223902066588c9d0006309429c857905fe0d9c34583550d12113c04182ef189602045b5817707ee320c20383e519b6333c12785fd047a05f43d382d51ed61c7c75081930c6218cc55d417d80063094667823d06ce0d541278c4b06ba335c139861504be2a4a0bbc2ff01060bbc625844f0006309429c8c9d07d615cc3cd8cd681030bfc04182ef1896113c64e855d0006309401583fb07d6144c2b98cd70ca6000c612868d0eaa1ce4750878f0ef6020411a85f50bee17146674083993a020c5b583fb000630940158cdd089e157429c8579078a05f4344817718960fcc21682d507b23dac7a48ccf0e3e1c9432586471d42144459485ad0ef510b664e83fb00063094015855d0a721a2421684930ca212243b68ee11db5124e7a4864b15fd122611a857907e60fec0018c250056157429c83c502fa1944324876d0eaa1ce475087830f1e065c2d680810552333c2fa8796885b1a24594864d15f90f6634582e18a9a18da0bbcc9d001e0fec2ae8003184a15e434582e101020fcc2fd85fd19ae05dc66742e187f6000c6128059005641d2041ccdd089e0bfc0418fcf193a312c034844f0006309417083d919063e445cb901b1b910f662bc842c85c332741fb83d91905020e66e8c9d000630941b38355095a0d741b184b317fe122c238808318960c243c382e107ee320c1f2824f199e08f45554083993a0bfc104806b14f2020c1fb80411905113e00181f7184910b620383f287b3010476c42ff85fe31941ec81bd19ba19d42448cda87b331943448cc50cf22e7c8398cda85ff327400782ff030e0f646328003184a1a341b3868b06aa0d8c2168cc50ae214bc2a385490a8a461c66d8717199e093c156823d153510b663283d916d6113c17f82fd173d0bfe16a8c65000630941ec8b6b03f200ac1ae868906c6312c18082ff193a3dac38f8ea120a6336c658842d08fa065c6cf85391989113e0988bfe87b3319465883d90926113c0018c2503e60d541b1848919b60b2c280820d1dde29aa280c68b06ba1a241b1830105fe15bc73644898d161222249c003184a1a2c15482ad21fe336a227c3d90d16113c244c5470c6d113e0de8cdd18ca19d466d43d998ca0f64216c003184a0aa415685cd19b50f666628cb1193a) (ReplayFast.packedGroup 6 0x2b402a417d8fde05863f18329047e14a428d8189030a1f4c1c48d1f049a02b42e181610a52146c3e983891a3e06240c2824d015a170c0be85a907520ebc2ae852f06e223445af88a88abb2134422883f0c5a132c626873e8a9b0ec41b4452f830e43bc1a3873f118e23443dd84cb22a90d1e1a390ee8a5b1ec45df45238a9a007a257c3a30a9911461c9838f1135113e27386b4877b17445a540eb870207740c381e50746347c2a68ff101d50dce0c58185070a0b221aac7d3047f1ff480c881281fb0cbc07e402d805a08fc796434b89ce430a1a3c73d1c661f140ef431b89860dc419186cd0e8d0b8673a907884f711441a38e6a84c3042c7fe423786de14ba0efcbbf21be42d2057cd371b2604b46ba408383be020c05787d883cf136c1e540af83be02bc18583910ffa2f7440941df803e1fba0dec3872191020e00f8189227a32ec041417d876205860c38189156d02be84d9123003e003400a807f0b1e020e3f787e30516203200fc0af074e206429680af074e0e84291866903ce05f41d183a50716061c00a801f037a0ccc091808309c2077c42b864d0216360c12e825f02c1077e0c381850c9a042c6bf81df1b0506f6057852d074e0e84291866903ce0e8c0c381bd04c208dc34e885284c3061c0c288570c9a0c6c6e081df1b4d06f684d817d037a003400a840d00fd079e05783a10fd905f605783a50fb205f405783a7103105f625780af0746079c0be423784f61f7a0f3c0af07420e2c3f6868502761fac3f1864d0e6905f643583a10746224444786850276042c0be870d21e105f61d083a311220c3c14c837307161cbc11b834a82ef098412f8d54815f02bc0bb817d03ce146c29686390d12061425787eb183e009c66d818f0d820efc22787de83cf05dc28d852d015e18e428484af19b505f60bb851b0a5a02bc31c82e119b614240c281770a3614b4057863905c2307c0c38c4503be214c44386891116336c013886f11021b0426184d90b1e1d1c89187b906621f1471c887282ef02bc1aa8177066630220bbc0af06aa30240f380af065a05f405781770d1220620bbc52d0d12148c334851b0b26061c0c281771896077c61241778a52146c0c38189030a181c0bb8273077a306c6018c2304be193444843bd830e077c6238c3d0c9a08f443941e7815e0d5407581bd181205f6196817c837b0ccc891417d86aa302442d852d0d12148c33488690c9a0efc66e40eb830e06140de817d182502be05780eb110e0e0c410837f10de449443e40eb815e0ef41c180eb0aba061411f81e68abb00346fb40af8312062c057836881d700a40758e5c83eb07d434840eb87060dfc3e988130fd6133c87e8bae815f003400a801b027a02bc075454d8312062c1c08d1f141e0da2257c8130c621faa0fac1f503be3462256c2991cd5114644987c30dc24212227c58f22450b864378631110d0af63318ec085230ea41148277027a0e241b482a10546017c05080a7004509be0ce821684db179435b40fd83863aca03ec9bb0c9a25d2023d195126624ec2d7893c801f09641da8235001e0d4c02383a3188608a41bf836121f60f141e0807d059a0b240cd8d7901fa3f440c281431e520a4454f82bb0be23ca42e7813d095e12d409f826d04de29dc3288a88857712bc25a84810a0e1fd2137cf29027e09bc3268a0885232a7c0148b67197e326463083fb0aba3ae42fe878d052109be2e784af096a2d2c885810709162a1c5ce8a7484db27644e189d316963bec083848b13ad092e13b831704e1003e13683a3008e390c1bf8e5d0452092c38381a9008a003a125c07d04da092c167854d074608a41bf8bd10c6d09b60238e450746390c114837f1ca209340d3826d089e0334841426d86fe08a412683a3008e408c2a88bd11cba046c78f806f03c901f6114804706fe0e8c03e82bb06a60da203ec3a3008e010c6218f50808f0dfc1b1868b00060b2c02382e104d9015640e8e311061011e1bf83a3078214241bf836300060b241b3868907460f0402a804704ee182c360405586fe0d8c00182c901d20b2c345805501f200f431b91870a9a0af4110858480ab0e8c1bf836300060b24074802707ea0b2c34584ad0b3e004c07b80db02e618dc0b385310aa6461c2a680550b6609bc228807d16ea102c2af407d80fa0af42b145b384320f3c2b1459f86fe0d8c00182cb0d16167c31b45ad84ee4334064459f87460dfc1b1800305960d9c25b851b230e153402a859f1fa2008c06680948b3f000c15e8221121d161602a856394ba295c78a89d08abf2e1c63686171951155e2a38e7a8aab17c478f454389ae429a29fc63308d114f632f8659032514ee26c84bf1d02224a293ce4b0a4e156a02fc22904e2396c02f824c8a7308a405080cd216114de27386bd074e1aca29acf7302b914ce1b783290a5f394c7eb40f5899203d438a452b821a3fda293c7610e1d09262f685e903250916122824906d114860f48f4e8a330dc4817829f9c7a18b2007c00f053d14460078c728a03003c8bb4493801e3efa244c00f179111860078b5a889f003c64442e3801e0b8a216c00f14a5101e0078be4880b003c60e4115801e0452201c00f22750ffe007908c8237003c08d43f3801e176a1f8c00f1eb90fae0078f9287cb003c62443e3801e3042064c00f01910f660078660878b)) (q (ReplayFast.packedGroup 6 0x11144ce84cb03be260c1b88281076e4554665891f0616319a0efc9b5002e253412e877309c205bc27c89ae83230e1400b894d136a09743dc870105ce327c5d78e3b012e03a42d4862904a632dc1af891f059a0a0430b8982802f26d44d98191126e077c4b0837b002e13841868983050e247c1918239068e070c4b9430d92c205bc4d784c30c09077e00b81df13620a2c4c186470bfd077e27081df13060a1c48f823912e60a6c1978ca283bf18f44d784c30bf506464d989b503be25841bb8017061a260c0c88229073e0ea4899912d123e1cf418f83b6861b19242ff41df802e0e2409e84e10c6a260c11c89732266077c48f828d136108e61b88e390dbe33fa0efc229075239147188bd11092074416e4191832225ca00bc9b311d213c44c1836f09c20e7c0ef893704520c4c4b087cf0d4e173c11c8e611c820d3400b912d0e7908e61cf870d0e7e2efc1db80bb061a09dc1d4897283bf23a4278898306de0e7c342813b050e0bac48f8e330f8a077c0e189730dee0b7c5d782390e6d0c4e1b784e1073e0e143108e61123e1f24386873f0d4a43c41db8643020e0c2c189902512e513c647489b309e21bd44b042eb899e1c043dc82eb175d13c6885893709e226bc31e89b105122d7c48f871112e513c630b837f074617ac3b9877509e244b2329c4f51f9918163a387bb0c09192626183a3045244b488246478c6a24dc03087b90f7638cc2fe8d4d12e518f61bf86bf0c2e39ba2fdc39f219e41f428785fb12e518e60ac8fec8c6b003c30bc32d0c2d18861c28229033639445b080970b520b944d9461796be25ca308c61113651856142894c8c230e441948bdd1349181e0b588e88c0b258437a88e90e7e1dd488f81e7130617fe0b789ae8bfb1c343e487ab21e217ee32185f7820e10a22f5c4d90bbf429c4d245dd865200521e3c3ad0cc616d21e1c3c3078d154e331842887c3154c1f045db8bd20032117c22f02290c46196800e856b0a6418882b48b8b198c13645b589de17122d9c45b05fd09ee190827a8abf13b40418166878f1f5440a85b3078e16d42af45cb8766198c71045c58d661adc2f186ca879709b436543c988b6045c07b8fd4878f136c09d83c707921a0c26186d50eea0f2a170c4c305c21d1a2dac1690fb506e60dc81708b6716cc404446b81e611aa2d9c5b307870f0c1e487ff099203c423387650e121e4c40a45b38faa05bc2afc55f0fe111ae319846a8abf1ffc2af881481eb18cc07a45a1868206122cfd0891fad16161948bdc8ac716bc5d7455f87860f2431784c71dda0d6a236c37f1e0111ae235849908d915760a79159020114f62778cc281d7090c075452f8192059a296c29b065e329c743801e869f08a41a782a1049e396c022801e8a470cac0da425d9c661f1429641f9912601043e0849b0eb2429a0f0c1e11e1507b626190571c51078e0f68d1d03c6368a0f6c1e103da34220ddcd9d03f236ea02ec5a121ed015612e805d037500360068054849300341244511801a14f2148c00d0521050e0068142811b00340464493801a1442202c00d0925062e006818a85c700341714403801a18821f8c00d08090456006811487cb0034201411b801a046a1f1c00d07e102de00680b687b300341f242ff801a0f8a064c00d01910bbe00683d885bb003417f4193801a0bba041c00d05b9008e0068192803f008c006c01f0106003414387ee81071f7c29180828a53004425c401f803e148e11a800c8a4306e46c2451b820e416a227c3b1089d0be617c82f306d1001602d8089000912be15090ba80ef09fc76d402b80561b9403b4461898618c43d7874688bf002c003812881cf0bb417480e688a339dc1b2444d9ada04b468e4431875a17aa15fc3a9057d0916001824484c30e5c13043fd86d60ff20a3c4c9028d100609f8e2e80af015c29043ff870239ba136c3b104d90fce1d0844c87d716ec5c44373800630921aac3a921890afe86683fe847f0ec47bc418b87e611820c4c36108bd061e2a2914e830b0c74773417d863a301a0b0c545080103ae00182be81830e8452340b7875a0faa02ac4eb0a7a1aca00ac82309f100363f18055002a003200dc1771ac609746e640158702347c00a801b0b5200a405b816f100e16a440987eb10320ddc026401b8702347c0c48185049a005405685a9005202dc06080eb031206141c0824d015a061c00d81691efa450c1b983b9077e148c625825d177503ae448889b16be05a441d40c18316061400d832d0bbd02de0c4818b0d120e9c1b44015902606240c28381049a025c68f85a905ca1f4a006c7e3001a03ac68f400d80aa1f8c3f780c1071605842d485bf0fce061c0068015030a0a0440987f90fbe0dc42658697016e1f0c37083b7061601fc10b40c1818205863f38285101903062d485bf0ff200a40c4818b01820da4075c38906a90306344802708a21f9c05bc28110261f7c1b884cb0b1e1a5c89187c306162e1202ac1610fc606240c28055028a02dc45980c10e121f0c5d785a90e0e227489288b08183133c0c4818505ce264404b8e4f113902de12c8187001a06240c284af07020fbc4248027049a3c441fa8421086203ac0c3818502fa030460180b7185905f660580b718d101563f18187031206140be83a303ca12bc1c083ef0d12212412685290a36061c2f380d50b86) (ReplayFast.packedGroup 6 0x262c4c3898912b225fc26c8322894b0d64193838909ea16ec0ab81790942127c0b183c90916129433cc643093916ee07b80f909ea0bfc0bc430985360c2224ec4cf131627044d6862f06521272267c5591ede25121acc4f506b205e2256c5c10b76008a23cc679003d0d762e68ef71c390d665ef83590d1a165c27a80ad09a604f4348835d095a036c33f8049099e11e2256c4ed02ce0e2c5a985cf1e950d7625689c086b31a342cb84ed17be02b42698389027a02a407b86910cfe059c1ae838b06b210542208f4b09760f9c2e78c8d16a616a44c589c1168e25ea34ec98b138226b428c897a8d23130c25f89aa8d1b13d4346817883db262c4c4896b03da2562346c44109ea2f7c347868d015a134c09e86c5092a100a347c16302f11a365ef84f502f202a407b82fe8a5f05e41e482fe89130a6c3328488894b0e240ab84a5027a0a74297866f1c8a069c346825088d318bc234435986b206a4126468d81f6432a345c11d01060b1c04a4677814219da340c4a108b61baa297c3af0a5d10ce07981f88807100c22d8838880713b4340841505fe3ac401e8433088217042dd8027090e44bc2018665066e2b9c6f14681882a110401384bb08b2116c75884330b8216ec0118f4b0ae6121a23cc41509da045c0b181011d62110401e8433004e170423c84bb1e9644bc22c85cf02362b345a984c3097e2c9a156c2ad1b5d133e26786c68cff04740b180830cf30b1c7d34677814e020a337c2290cdd189e22c86268ce7122c32185588cdf0e247124667833220e2330c4591e6d194e858801e8c2302843084649962e2c444498aea8c8f23e40f688fa805b242c481802d11f518f612682510a8a3602256c9ad12f625a4187c30f09590ede17f811d01060b1c1db46398666408231ac09b0786064c13946218026001c080412d825a35ba30bc12f1b251856319867e8c23029c00f460781e604d2302c63301e62cf22ffc32f03360a6c21a82331d0e3b1c11580f7003d0bd617a862321b117ee35d90be8bbf1a2420a8ec109de3f8425d45ad8b5a177a2f5c37b04450f0e3458eb4800b0f0c00245df87861c9a2d6c3c30dad14fe35c8c6e8a7b141469b44f18a1214146fc429d84520e241d7813f16da2f447d0819304ee16b407b8c43053a12cc83644cf815a32ca1dbc41d1f090dbe1998292869b0c94230432386ee3fd218fc7030f761e841738c7b175d0c6e14d87a083230cb40c84313815a39c213ac1c304e90bae0e1833104eb09d405d8c188103066c728814f01010b5e26187a303cd0b3626182cc837f10a44c683f2805b0c743e5401785ba0d3a008c9b3005a0044482816b002d052e079853e802f26bc0a58017130626cc16b82eb037e2532175c9b10296005c4c18011120a2fbc17541bf802e260c0a582d7037d052e0088905029626d426c89af02d623a400b8983072614cc4d240178022241400b816911d10c361c08fef065a0bbc0d48c0085d70a2c49b414b802224140a589af002e181a0d1c5cf06e9052e0d189b513660044482814b13060dc416b89b11fea2674872861485af004448283b309861fdc29e882512c10b367408746834726cc0a586c91305052e0d1814a844740bc73a90a6834700440b48904829723a44d982230f7638ec31789a4817f0dfc14d832d0345004600884db135e005c05f88e8802f005c4d94011936600444d7802d017f18440b78982805b23a400bd019134900464d980bf11d204f4008894d098600b400b868903ce435c3ba89730f7639143a38960817f00b44d98011129a005c26180bf13060e44371815f01762f5a05fc011129a00b41c08e610445004605f8983037e004405fc0bf11d20e6c26181e720fa1dcc0838e33002e00b41c4813d09863b440f389730eea1ddc3dd86db0e8e25847f78429053618ac196822b045a190c177905f07e226940e490a50656247a05fc0bf1306052c0dfc2851361052e05f8011930606fc00b831b0022258205fc39b037e00b411a801710061aec4d882d71c66057c0ae80bf017a052c111c7750bbd052e38187bb029506fe00b8223059a26c40df8285130506fe2618639005a0e2416689b1002e0e9c14183c1123e0cc40df42cd859a194a16bc7731dd100b601689b2844739fc4a6402d926e00b44c18223051626c2111c2d7135e00b44c189370446005a16bc937005a260c00b828b13620b5c4a683b106361fdc4b042d7805a260c13e8936805b00b40b789af09b60b344d88937231e26ca0dfd0d712e500b64748937002e26cc0df8983051626c401684db135e088e1a59010805b133c1c8828b1362005c13e894d0bca1a0c1bc813b05d60a1c719891f02be057405d86e71dd6088c4b9873705ae00b20dfc8e9126e26cc0df893713660a3c4ce84db088626ba0dfc8e9002e0b344d8827f129a06fc4d782df8d7a39fa0dfc7630f821d640df42cda00a005a0a5c3c306fa133c64f814b16f2036401786ee84730e7c342813b1c661f1416f873683230dfc14d87a10bf9005e4d9819112c2005c4a689b504ba1ee444989a48323005c4a689b504ba13840c8893704fa260c4d9877305d623a40b785df135d064600b894d136a26cc0c889b1050642dc14285d1123e1f244c18b4b0336315c4748239021625ca11cc20103bf05bc3604191802e25344da825d0f721cf41cf819111d2))) (q (q (ReplayFast.packedGroup 6 0x2c0ce8423042e16242c686a5011a0f0c18b8cc70d81012e1f48bb709d2458c0258f2500de1ab410b85890b1a090c2e3836922ba122a025c68109161b04162865f043e163402543e99072121c16283e9043e19e410b467f9d2e1c3a025c6c10cfe066c2e3848b22ba012a387c4ed0dda0eec1f1845b1072122c1628409043d1c2e24a87070e130edc36047079d2e121c2b7c2c5043e15bc16d46fd8cc61b02003c03b000e067472386f984a2459c33f46f782421b7a379c007033a1b5c2118571042d1bbe79782da801300241378f3c8ddb001c0ce86ec8d4b0d7c11683030cba008a330c59702e61fd41c08661176e1024211821f033a072417c86df0dca1b02330c6a50b1a1b042748cc70cc6198412446a58d4a108a371c4e91c8e01c40e685c709163d54288841b218d025627487f507760e0436086891c8e08640cd819f012a090c1b486e31d2102562748381012a0174340822d0a221202376c423042e162474946798b1a066c2e3443d890e20e47aa819884df09bc2af42bb89d60eec1c08423043e0a4c0cf8e47087a073415d86788dcf110424a40a581560292103c3050606081c81d426f99f609ba372c4eb0cc6122c2148680814b0294056868c8dc71bf43018480812b0eec1c0868d02e608ac04a84ed1ca212dc37e84aa8dbf165c0b986dd8c22053c08c84ae8daf3a4c16d46d5830e3eaa16dc21f05b6085a368c21f042e152c7e346278702094412685c106be10f4313824905f502c622d82c70c05024626a80b11e1e0242367d03f10711b3684b8172808b39c4022824e8cf3171c24541e3a222094a0ddc67903c606ea25ac4b50b8d1ae68b28de2825b04b46c646afa2ae4402356c06f00ce087a355c19d04311aa67bd80228d4f403412646a588823a8c20846a1877e009234ec173077640c2347c1411d391a360b983bb0abd19fe6f5825083ab066c6008e5083a742e484581d303aa34ea0f4cd3703d2371a33cc1e31a29107e116801f083e178a02ec5f304a601742e14595849a17cc2ca46779fa21ca22f9c2530aa209320d5c47b0be612b40d546739e6e180e259913706d1178e00f86110129175e26184c115ad171e22c913718ee008a17cc119058e0be22e2c58b229115363108e8e84af095c853452f89d642fa252c1db07b1128e09081190369127e1c6838f1285126e1c28b7e887b1aac21e44798936429a23bc4ad177111860788b2e887b0fac288440389d617121dbc663090d0b8e648825085b7152c2c84045808a3c420f6c9ad13520a544a540b981720ecc89041db828241c2012c0251f1d06d623c80a5003d01ce03988e701de257a0d5c22d04a5022634482290a99009627a8179004a07b46ca84f507661fdc044402589ea00940bc404f86524612025cc770a21009627a804b092a11040f6802504ca03440278611079206aa027c1ed004a099406580d1009e0b8c0d5c1ed09ea054c3318089893a3bdc297404f83da13d4012804b02a6198c13280d117de3c8423b86590c8613ac344813d009e054425d843d0b8d013e27a849507121b2c05c824903560f7c027840f00f60cec128824d079e03ec6008913036a1184492404b804a07b413280d10806012c41c845b0c21012e0f684870cc60e2427a88390942116c0ab804b07ea114a012c4f502f207b4012847d09ea054a012c02507ea022406d81ed09ea076c3318179009708d41d98bef076e33ec07c803d0092012c19b849d1b76368c6e88dd51a3a078c16d41db83da13d40bc8153876616d2012c08903da3f1406d84f502f20ecc5f7811f076e33ec01280f90092012c19b849d1b7637446ea8d1d0ad6078c821408983da13d424f84490d96022423e8b90811307b427a84a50942127c79b866307ea051411a86cb0baa381c1ae81db1d6e054c74b83c91b8e0ecc1db8d4b1aba3c1c012808917f61d5224fc4f5094a128c5ef8327020e07b427585b30bc610fc05d815b092e1dd43dd8163093d16ce27a8452894b0e242528156876f0edc1f1449d865216ca201c4f50d96142c1d984eb0d1204f426980ad17be127420184151d9116ee0908119003d00ae76f802a893b0f2424e45b9848e0c222d9c31d0b7114be5f783b30b6a198c67d83370b9a1a6c23785b31bbe36fc36586ab092a17d42978def07ea375c6f4859d0aca175c3da45b9864a2b922d9ced3066e37ca297c3b30b7216f4288800d0c062e5224ec0a90cfe0f8a1acc903112623e2191d08512cd07b60f6835909ea0c9c191859702f10c8e34e90cf12d61b244bc41ed83da0e24191849c893f240c47e835b121507b65f3849f03da1272252c67702f1127627a86c506b90c8e24e832287d3144c2b783e90821127605380bb09ea0d6419384a502f2121c1e480c90cf10c8e27a817909da058c1e484830942055c07c82fe83db02ec27a8359064e0c8c05384a5093e053c0bc832709da07b42d9848a83db07e43218477093a15640648d9b03d91296083867702b623f448586c91219127e27a8323014e14ba191c359064e0e2427a84a50646055c0bc84a1093e058c0fc867313022624219895883f326b44b480f303f10c8e27a81790d1e1ba419141f9938226b40fc8968864713d40bc84ed0d1e12941ac832707121274321848b08aa1a040248449064e09442d484970eea1d7c3dd832322aa26ac0a589668647) (ReplayFast.packedGroup 6 0x58c058848a80430eec1df80210d8100fe00484410012009427a803f00ba072c36085970fea02940b9841509a60f4422c84ad05c5017601f800900ba3a2c837405d80ba00fc004802509ea41bc1c08575014a06aa02ec02507761a8401f800909ea13ac5e38e47057607342c880a50d5500fe0048025070213d401f833100f2085c10f819f033a399c2518304809726f448590b7138100862758020807f13a43508009004a0e0427a805d009600fc0cd808d1e9615cc76c848b0942116c05286eb0d39023627a802500121a840468415070202940d590c6811b0174025803f20f60232025c4e90432012c3609059014a189a02ec4e9043e0b6c025c56d1e950086377821e801300941c084f50012012c1d0833100ba024403782671a363c9438780210be60f0c18b86810d81024604a80671df23c942f98090812b085c0cf8091812a1b0203cc6fd03910176012838100960cc41d084f5012216cc03d80790fea1b7c02e8205049a0d7c1b382f90dfa0c0a02ec38106620e8403c86df00f61be40cf805d0cca0c047e982a10ca501762748167004608b402e41c99fa60c142e38ed882cf197489a409589d2331c32d82488123009402584f5012a13d40258091039600940b38ebd0d820e0419883a10cc6164431e85450dee081a0b3c02709ea012c04881c9039600941c0833107420024211819f033a008417c86a50ce60da401182a1083e05ca048c02500960cc427a8217043e067c0ce8091012b0cc43304091804a0e8427a8e6706023f4c18282a10dee0484329404b801200941c0809122c6012c03782671a363c943878e930042394428f82a707760912025c009012200941c0804b00ce3be4792870f004239442d9903f08160eec257404b80120244350802509ea085c10f819b0b661624204903f00961b3c24383a705ed012e81f90e707021fd40258172812302442d986a1004a13d403c807b0816103404a843c812316cc012838109ea0eec04887f502ce10f4204842306de067c37186c082cf0eec2748bc70d81024601286a10b661bb41dd8009070213d410b821f0006067c0cd8589096a10243fa81730dca10f479b8f2701c241940ab408da1da19e2004c025070213d41d280910662047c1f1802501220cc400484f5011a114a048c009004a0e94276813f070213d4350816902c60244788816704de094c12685f31ca2000c12285c30a4a168c15384d503b509be033807f06be0b1c22d90bb091620e407f82c5081e316a0b3c4f5004a002435083e88123024403d825081231bb42444007833a1b0467d8007042d002601284f504de0e94276816702d20efc2cb813f07021b04344836900121a34345841d218e1b542538603012100262e3800884df00941d283bf070213d42768167022e0474163822b0b2e1b04003826e878b0ffc1d1822907022db43858a071f42064c75383c51886112401343739e3e17841d182290702080c02f82dd06720bfe4248b9a84070f0c5e8833883ff19041148203038a3a9c5b086111ef60b720f9cbdf015a16520dad139036a03540b98bdf015a3a9c001868f07b106d61998381045244e473283a31e3e0fbc0da857504063dec354802280b308a47e88058814f0e04114867307460da404d80a703ca17cc08d4059845219dc353402b909207cc5b58cc5193a0dcc0ff805900560fb207dc0d3019a0ffc1d182290e16281c7d080fb0809029e0b980a70c22101c150833881030ccc86d808085830bdc24342b9834e0ae416090bb05fd1c3e76b8f2504991c2e424838117360f02384d041029e334a006c3a700191aa61168c148bb70e9c2ed467387420f0a311c1d31da63e622dfc2291cca44e40e386a907b1005e0e7801700420da202fc3a307023c7c1f7805f039e1b7a148c3ef039e0a42022c229070201120dac3ef215606d2055c3a30b7e212411480ab17360e041b486030c4502ae2df8e71015608a41d18141078a179c36045bf8b7e1b02311c4e90ce6034c748848b0c463c7438481e485471fd40b982a308921b02339c4e91e3e0fbc2f7915b1f16122a151c539077e003c1d182290702009c1b486c10bce3c7c0f280d3002e125433940178546074400b47099d22402c245467389d219cc30180e10905181e18e86068e0f198c1f943b7876e10f21e8c68907a11b962508f4d1eaa3cda0ddc441089213a40dd86f70cc6331c090805d0bda075c7e941bb889213a40e98e7d1a223cbc2c9854b081206ea1e7c40d201a0f3a356ca85219e29c2345cff9022e157c20e868a8d57151472b468189d6331a036c16321ce0e0474b8e9f00da11b468d8f252101166e28b859a8cff165c687855e8cf313a486984531eaa3d2a2e3c19d1d5912be301883887c715bc1f182a1095d15be0ce803b049a0d7c257cc3f0d810946033807f033a00ec1288187095e3a6486944af8d56399c86944898ade434a1f2d1630dae3c9476b851f1ca2457a17bc4590cd1090e3fa83bb07020f94244817304860bdc3604489891202341f2448987ca1fd41dd8381092a1224121870a8913047c38443e588820f921f4c67f07cb125438342f7a1ce198c37291470609090e0368e9f1e4a346c1e185f3049a091417b83e50d8102363fa811f02d213b41dd80d1011a0f8c22d84af1072122c07f8bb70cba0a4c0b08488811b047c27683bb0702)) (q (ReplayFast.packedGroup 6 0x17ac588406d80da1dc44c4406d8b2e0344065811f075600245588aaf217a18bc54c8ee3079214b418485a910da44aa033c96b219e262a006c00909ea0f1c00684b90fa1017e494836d00b30ca4851402b8c5a25da012d0e30b250036006844909ea1b2a006c4f502f216cc27a8ddd0b66184c01580d1001a002427a8025058a434a015c4f5001a0994362400d8b6613d46ee85b309ea1b1419b811d001233ec309800c804b0cdc006c5150432405410f4009804a0024036838107460f0411484f5001a016488b802a80b313d4012800907020e8c03683c1001a08a41c0805903e61b3202cc3a304520e040da402b83e61abc0b9400d804a002403684f507020e8c1e0800d0056445c3fa83731ce603340698449004e029a015c00900da003401284f50fea0e041d183c10452179c73981e502e607fc20c851f078a0ce2006c025001201b427a800d0fea0e8c1c082290786017c1e0911700b211bc8ab80cd01a6029c01383f500550036012800900da13d43fa800d01aa05cc07d800900da035405d8e7f064e020403c872d0c8d003603680091cfe009427a8229001a017484b832700ce0252006c06d001239fc006832700ce0202006c0250702002403683a3078239fc18581690dd24384083800d00e6136415784f8802f08a400b40678012009478f85cf041e019a036c025001208a427a806d001e0cb41999103212e02ac193809d012901b6012800909ea01b404d82a2813b153c033409b80da0094004816922ae0dd4870800d0b9e125c0d7877512ae25c489488de80db00241148e8d17ae0af405d8ef70d22125c3ba87bb00da293419f83970d2a25e2049c9c118ae23c2046c953217a2502043c8f9217a242a040c90d13820b5c4b44079921600864e08b5f12f100364d6896911e20ad44bd40098042003401284f500f2017410080090d22020404a8067010e074c5268b53017605da004c025001200840b483a509ea01e402e8201011a45e42248092810f0e640434093892a02140f44079801a024c3488df503f201e427c87730eea1eec12e806c81270084012816900dd023685c808c80cf433c47d40218042002403384490109019e033809300110256016890c80f3254c4a58433128101b61ac890a804300840128009070213d41df817300ce01b43068cb7029e126a036c19b02e60a4c10c806b0e1e01b461b904b05361b7c1648e5104560fc2036c19b052601b410c806b0a0202840ea40678012184c01280090d2200340fc8ef700ce190c2e684f5077e415403c409196a642d41ce88f680f321dc70840679ede018c4a94021801213d482a8025077e05a4010819b0126019c035844900fe01b601e82331f3d019e01281690042024c1df80670b8a18342c3818b08b232dc24d803b1daa20e2033c3bf02d208640cd80218b9a01cc07f8ef71ae50036012900500130094004800d03a60e84033838107820094004800d03a60e8427484f50fea019c1c08fbb065a0bb4174806f091631dc0b484b30c46026c1338198801b01e4033802507021a4400683c1074e0e941d080810506006a006c00900ce01e404a900f0019006e4bb90d71211003627a800900ce01e404a8495088213d4004806700f2025424a8409004a0ee4004806700f2029404e800309ea1a443fa84970eea1eec0108091040203ac0d3800d003601b415c82830101006e00d868b010102462e680908043125c3ba87bb0d22019c01285cf1e5611ec21d86370122080407581a70d160084107802c81231a4477b907f0121027627a800900ce01e404a849508120272052c3b909d20e0476986b30d6a0ce42ed81a9013a1aac2ab8ff10e1102560f48dc7010a07ac2068e12811b165c7c3867e80cf13d4360806709d201e401283bf00121a4404681d3198e198c2ba8c2703ae121c214806b0812173477b84970eea1eec04885811a7207ec6f2409192ca1d1c4de408d804a13a403c806707760efc00484f5011a403c1dd83bf070202445d283ce81233bfc0dd83b6811b344479785930a9605842a38ef703e901e600480251222247425f8079124a406421988d7122605a4479839b21ae41f448a81070aa5019e27a87f5004a0eec1df80090b32021424a8027141a2464491857f1a62376c098813308a60c9418e80671b2235c4489891500da03e42514087873a250a03cc92312220a544934067924a247412d88d6805b435c4bd400d92ee433c4df400989ea00940048079005a0034012800902d2458c09e84f500ba13a41c091170d120e9c35986b50bd20b148ae851106d2067c77c821b0b1a019a040c8f712862d7c4aa400d801a009427a800900f30174037c0ff00e6173477b8d7a801b00940048381001a0f041d3802c801b0024037800d005b0094004816909ea017403784410702445c1938df503f213e4867802d0ee609744a1400d89ea009402e84e907ea08d41d386b50bd20034298819f03ba173477b8db91aca383c0438f451a8e08246e7406f8012009427a805d00cf13d424a835c80bb0e040408638807f18440a790ba8043242447b82951219002601084410011008601f8009004a13d4010805d21ce3f04198824280bb0e04198824300ce15bc03f4021807e008401284f5077e3a5c1284021804e00fc012838109ea0efc1dd86f3004201bc16286d70c1215c41f2836f09da) (ReplayFast.packedGroup 6 0x23f427c87730ece26043258e491f52133a050c68f0201005e11483ab071204f472d824f1092028400b836904e2033c1a74117827a39142478cb081273e3c02dc05b0126003400884d70982025627c87750f760662049c4c1001a024c00889c105c225a40b480948127130400688f1002216dc3ba870310b2024c49f40bd88ce0d142124095921a025401d831112a9024e47885b70eea1c0c4c889690ee61ccc1c088f11382024c730831f03362554185832d124e045c4bd405b817a016a0e8c6552139068e4bb8437128502f626084d9001a004427c87750f76024405e800d0022130404880110982136427c87730f8a13740d1816911f5068e26084d909f205a43ba87bb0ee61f140438ecd062223da0c9c2b311dd016e0fa84c109b213e43b987c509ba064c26084f90eea1c0c02d8079040a2364108893c83273fb40fa81930982074426c84c109ee1dcc3e281a30edd074626c84f70ee61f143ba870303a207cc7eb81ec83a323b414a88da832707d47f681931ce60742022c229210e1dbc19f85cf009a09dc2d4804483a3136426084f70ee61f1426e8ecd1285064e1c08fed027e13d40ff82290ce6081c2de82dd032607440f2420784520e0409f8849008a3c7c1aa860b204107fe0fa84d9098213dc3ba87730f8a1eec1c081ff065a081c18f8ecd11b5081e766895283ff3b3404641f5801a00420f9c33f210d072626e8ecd1435045e0878651037102fe087810d0c9628b2048c39f0de101ee3258f6e80770e6c378400d822e003427a809100f6024401d81168123024405f89a30d92268205fc0bf012225fa0cec37b205e2c42081c99115d502fe00680910206045c05f84f500f6268a05fc11702d2024434d90e1017e268208bc0911202045c048800d064e268c86b82bd12dd045e04881171201050e0f38e7500c1040e081800d0392050a081c19d02d2040c04883272319040e19384d9020613e20d7c8e5132225720a1c0911345045e0a1874a820700240068091022e040a0d5c1ab13b9067687c800d039202440ce41a58f762ae44ee90bd06362a7208ec223165d045e0d789a082071dd43dd87731572285485e910d065a2a72048c091001a13d4081807b012200ee01d800c80f713b43748ec10be203548638117023a11f423f84530836107400f851100f637fc13c407b87be01ec2c684108107158c49d403b89da09b432f86590bca100c29781c909ea1ba429480d502f60cdc21f8f4d0c26106c20e8cbb21ba008c04183511d2a0694110803b05a5040e0818009098207d40f9893f12f60db41c68315214507ce21c836d03e5040e081809102d2262c26081f50122040c0b490cf12d5040e00481f503fe040c26084d909f61dd43818859040d082686789d2840f433c46f420591b2264449541ff8206130421c41f58122455c00641f389b20e4c2ee41d7866639ba048c0910012125c3ba87bb0cd902460eb84f502f2136c26084fb0ee638cc76884eb001200342fd81f301221dc41d8897905123b4c17589248123003427585fb0012011c04841f38eea1eec02f41d7892e075c3ba87bb0ee61f147198009033243c45df90b50f5607be08380bb0b9e190c7de41eba14e240a0edc4a91311075e3ba87bb001219b20e9c1430ee5073646a809911e9072e26d8784839313ac2fd41bb84523a9c1a985f3000618d204dce090e8d01660858978801b01644a4832700b2003404d827f133d067e80c899a801b00348028059134613640068059033e13e40b48773028624020dac4d9044628da0d7c37b09b2088c4cd419f801a01640cf41ab93222a720cfd005033b026c4d188e509b213e43ba8703033902fe4d188e509b2463437a84f9017e25720cec42b1335062e199821e82ff1aec76941099eea273a02cc059021218fc4a94059821201640048a93152a16bc24b87750f763b8c3178a90821301640048047012218fc13f89bc817b05a43364091801224f424b87750f763b8c317893480bf26f4159893a80b30164004800d00be40140f7818a80bf002402c869b00be254a03cc4970eea1c0c0cf405b925a1dc44bc405980b20034802817e80b3003480284970eea1eec3af87730f8a38cc00484c1001a37d40cc8f6f0122190c32685610ba601e40ce8771121620448a88bbf0c8a041c02d8109135602f4214805912cd067649e88f5217a45442fb892a82ff05a424b87750e060024260810309b23dbc32190cf033a047c214817f033f21643b888ee82ff23640bf892a833b24b44bc828f11bd01e603c82b3125906664e082b3127d062e57182b3152d05de2de8bb882c70e9c0b141678aea309a0b1c707065a41242f68c2682871f1471984e9206e43c43d584b10a35040e4788619127d03f608188da81f724fc13f89be81d70b1c2f140d9871217fa068c3a108d90336179915a8197002400840b184521432055c3a901f9029e18e9140814b0e140a1409d871e0e4c4aa406d898601b204dc00912650206194839109860dc400a406d86e21772033c32106d6005202cc46b07ae0f542d6400581b20012006cff3001201644a9800d00bf24a44a4918312a9003627a83c700b20024006849f00bd0166006806706e20e3c02c4067801a00248c5400d928a3d0c27a8009001a1b14033817b131613641ce850f052a13ec32187750f76261c0368b17155a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b3a043ca3d210e0cfc0da4083801a0004008809101062bac0b48a24810700040068011012201d41708169162d01d61708a3c80c743e40318001001a01d44fc80cf13fd01d6006800100c601d483c87750e0613f406b846080eb035c5994063a1f2018a00bc0170e01018e00081f500be25fc03a89ff13fa192c031862f13ed01d683c87770db61bfc3ba87bb0e061dcc39987c501062cdc64f8e3b01d218a434f8b05021e194418e813702e219f403a81b703e215e40c58a6e81071eec38184dd210e0cfc0a480e9134238ec314869f12dd01e608189ec80bf41e43ba8703035d00ae4fe82e113c9009607783250e09005e3b38e48802b0a144de400180020ed400a84f5004a005c3658e7f0f21005e0128001076a005400b83b309ea16d432184c1001a004426b84f90eee1b6c37f87750f7614a409583290cfa17742bc838f011a1ba486e810705fa3a5409b8bcd066e117c03a8154804b00041da8015002e0ecc27a85b50982003402f801109ae13e43bf86e10ee61ccc3448bef00f21b2c19480250106021c0158ac8810f123c6f182f10171020e041828512ed01e65f7800d0022135c27c87750f7614a403c808c802f005c0004083871e0a041429085124603644b2407989ae13e43bf86e10ee61ccc1c780790bba01b41a0818512f101e61c782810d1201b419180d91249017e3cc8000804b0e342d08cfe80370e040d3832d1ff5001e1c081a7065a3f72000c007001a0004260801109ae006a000c007000205a400a81f509ae401426084f90eea1eec03c88d9010624f2000c001000e00940fa405b821e043447d40258982135c27c87750f7619b400a837f200a130426b84f90eea1eec3b98e330de20cfc023805f03e61a5c0ba893d065a00941448924804b0e9c13a8e6e8003001c260800d017a000402d8010803713e43ba87bb03b500060b48015001a004426084d709f21ddc36d86ff0eea1eec3b987671c6619b4378810d0076296c19f900500be07cc7fa893d12ce3b043218289064a19f423a81370af615fc0004007898200340438095000e00444b584d709f21dcc3b3810f0ca20662003c015001a001c0b484c1004a004426b84f90ee638cc00d80930692003c19991028127135c27c87770db61bfc3b98733070a00ec47d839502fa029c328831d0cfa061407486290b020a5c168819b11e5009600884d709f21dcc71983a709ea05a435d812700ba0ac41a486b1007623ec04988f2800f00547f68bef001a00548028fed0982004426b84f90eee1b6c37f87750f761dcc399838509ea06a408780070c72142c1028643063205c40a38136800f00440d4810f19f613cc1d38385004a0ccc0cd80071e2e061c2e186d50a3a2e52012c4f3074e081418c8135026e03a403a83bf1a223cbc0124205924a248c2b188d68353237c4bc856312ed051e0f8867c812b021c00a84c1001a025400884d709f21dcc399896b12b2435c47e8147072a2fbc4a241478532061204ac087002a02540fa814702d21304887801b0982135c27c87750f7605d447c9127121505d626b84c10de2435c19f8ff512f1051e00a8bef1fd902560068095002213040b481468127043c2904087802a1a2427a80870536024c1888e45080204f40ba4093810e005434484c1001a08140498011128a00ec47e80d9122e0844141898681270814043800d0436005410884c109ae13e43ba87bb0ee60a6c1c281a9034e024c4f9834313dd024e3af870301262c74110c7bb0e062e4a0d4c4c1044208b42b18ad1007628ca0d3c19b0d120e1421a822b075a0a6c09f8c770352069c1778115172a16e4132422d93be00ec4e4422195a600ec51a421b93e22c8412d8b1a84230eb43fb4205810e0e1400a832d03ea401c10282070c5205a426084d709f21dd43dd81f3121241844854207875a1a241c2829b027a0da41158c77065a3b1c1868501085201c47594205810e07d41968385002a0a6c26084d709f21dd480387bb040a236c47788ed0b5e0a0c3498c6b11ad081626084d709f21dd43af87030ee60e1418f8093135507ce26b84c10de200ec19f89531fea2542043c015098200340f980bd010e07d402dc4d709f21dd43af805b12b1021e3448291002202ec26b84f90ee61dd471987bb14b605a40434095802a003404a801083e7130400680bd03e6004426b84f90eea1d7c4ac84c100b7016c4c041f3898205a40068011028f135c27c87750f76021c01d808c817b0054260800d0022135c27c87750e060254470899112b1025626084d709f21dd43dd8703012a23744b38563200a259204ac36505c223ba049c13908ae3f5c0a380f10179016e3199152802f0ed47f9401583e6016c006801709820814008897b09ae0c5427c80150ee60d043998184802f024c0f9805b0982003400b801109ae025200bc4c10712004426b84f90ee61dd4719875f1506005c48689ad013a249c140828d12aa0a744df409d85360cbc0cd82c920ce226200bc0110982135c27c87731c662a0c3ba87bb013a24344b4836b1382449c34b8017137d027600884c109ae13e43bf86e112d202748424205871a25ea0ffc22f086900ae1b88ff50055005e2d4801683e7016c26081ed801a0044067c64b0ab1016e02d80cf13150666724898082030a6c1978ca7022a1d5a067c00d00b6004459184c10122) (ReplayFast.packedGroup 6 0x257a003c007012e001c03680f782d2256204bc8dd12ce40644af4079825a04cc0988d6a8037340c690812f19f1005e00b8fd6800f04ac07d80f702d2438406590790eea1d7c04b801b000e03a43148e4b11ce01e44d540978196438483c87730ece135c04b897902e226aa04bc0cb21c241e43ba87bb0e061dcc3b3873309ae05d48bd8c9f05ce38ec5d7897101d2025c31485a9021e0c743288b6f037203e20bac8df11ce05c622b8167821e1944239412b81f603dc0b48529025626f413f893c825714a40ad8167203204aa0b3c27f11d9056e46c8935203224f20aac9bd11da1e4c4d440f991ae45ec48e40f781f603e400484f502f6000427983b30d1204fc20a84d317be16d425d80f71fc104d6328897a81f703ec036813502aa0004222839d1312261c261919082ab262c09ac13502d20554004815a82ab0554008415b89b223bc46c837b0446239a0aac39d02aa438483c4155a2361dca0a3c8ed11de018446c413582d223c208fc4b7082d03ee007844501f604d408f413781e226b208fc11f002104d6262839d026a2d4c7b785d10c96032c55e40fb801203ec00484c5073a04d45a985d1127504d61ce84d9098a13e45a987750ba21c0c21589a8825709fc4d4411f938245ec4d6411d8766165c34085cb0cc6047c184832f048d040e23b802280db01b40818940822f12fc4a5410380da254c08180090022135c1b882231295040e03689530d9225541da80f98a521e42077c0cb125501b603689670d9225a41d983b509ea16d43218371065230ec4af406d871e03bc06584d700da0004222801481df0ed48c586c90f4a14a45d340d98caa137470b854081af1d0c3ac80cfa14e252a05ec42b135502e685389aa8157314464a40a7821a2d2a04ac3411cb1024e085831d232502361d68eb32092059c35b40878302060c39b406388ae11a202fc19b1ca207540ca8232808b04f41c48088804b00944c84001800226840008045001a004402f896f098641e43bb877f0dc218b436d80a70c5e2c4202fc06302d200044d0800111ca0004022805f001a00444b78083063a43e483c87750f7638ec3148baf0b521c0c64f80e905ce025c0438b6f008d021e87c90790eee1b6c4cf891b0ca2183a031c00f001a00440228001011a018c04384d721ae024a046c0631606289c261803b03ce056c560877501761eec80285550119024e0318a27147a28dc328831d1c921dac85240878932021c2d3408d960625dc0308aa88103021c24c90d680eb136c42a4063821e04345134045808a0c9c006801120f21dd43dd800113420d6c4cd4045808a00044bf405f8002003400889a105c22572022c05f02d2011202fc08d00be011409e800f0d120004006807500c628e45178a3d0b4e28ec83c87750f7601841428a151c8a287a031c4db00ea02340078001001a13d404085d500c638cc3b9809281032cc40408b12811b000448080750002003c022805f065a07d4049808d0ee638cc2ad839b012a0e1c14d85f11d821ef407c80f7057d025656b8ad502862a3a046c207062218a40464093864e41e2046c7730eea38cc3dd855b067e0e6c2eb869515ad01d602f8211001d018e54190950ab5017e022800f000200340498075011a02540068001001e0114049808d00ea41e43b98e3300c6017c51282c3146d017e83c87731c66003c00084f50baa017a046c08d00eb004419390790eea1eec3b98e330d1201d4378803b14b60cfc05d89a10d2e0b841558291157d024e000800d0106023404980958986169c7a183fd15e1024e83c87731c66018c03a82e115062baa046cb3116262bb413d8b2a80eb01d45124083a00a003a03cc29b034e0e141104045808a3e3a031ca3d15062c5a02fca8300762b3a022d0f9001e0004006801120f21dd43af87bb1fda0114031805f13fa01844ee8007003618a40748e4b13ed017e1bf829b065a017a031c29b065a018c80289fa80c70dfc02fc7a11341011687c800d0002017c008400f8002003c4d1402b89b20e6432a80830932143a007c3270002018c00684f5002241e43b987750f8a1eec26e800f00561b1c02289771606024c57c4045800241e43bf86e10ee61f14022843700f22c5c56b8559051a447c3218a8101562bc203cc00120f21dcc3e287750f76011421b800d09ea01840498aad159e045c0008648808b2c543648b348057003c0b4808c801f00340008063011a004483c87730f8a13743ba87bb0e06003c022802b15f2024c580404593fa2c5c7f48b2c80571eec381813f005610dc030809313da01e45678aad053639141c28003044100ae58a80d713f5003e006800100c6004483c87730f8a13743ba87bb0e06003c4f38b0316020b9c3b18baf086e025c55485a91ce22b02007c00100c60034046801113420e9400090790eea1eec3b987c5133e10dc03090790eea00ac1bf832d0536069400787a113c100ae83c87750e061dcc3e284d9035600ac42a8045157d0236193808d03e9024e1c991550bf22d4a046c09100022402043c3970ca20412031c32700c5020e26e810f03a1018e000800d00c6020c5998b3720f21dd43dd835b165d020e0f680638002020c58c8b3700c605a400680011666135c51f86f1067e0472041c06301060004006801120f202443b987750f8a1eec0438169162e06747668aad053a)) (q (ReplayFast.packedGroup 6 0xee3658de2803b3fcc004c01d00122fbc004803b003b020c00e9005001a259447c892b0286259a00ec01d0107002403dd0e50001007600e8009007700ec000407581b226aa01dc22907020e9c34484ef0aaa3b042f880d303ca0fac2df823f092645bc2e083cc801300ec0048007086605a437a88e680770024003816911de01ec4d540098012020c00c900512ce23e44b2803b028603ba004c01d00ea0024170801080eb0004004801108a2242c4a988ef07362f7c19280e922e9007603a80b90002134c09e90bd0f7e1f043b0875903ce007422a8605120502e6000807509a604f448584db003a115405c87750ebe18144d5407581f201d437a88d90286235203ac90b00ea23ba07cd005137a03d637a88ec807723e44b384c300750396170890a811f13a433385ef011d037e31d81ad02ad036626b90a7097e18cc7b191528193421471e90bc818f417c05b40c3864a1852031c4c700c5028e06180a2817f13247d940198552006205ec0e501f102a62ae80fe81470d7c17a40799216270403c8978810327ac44989e880f74424381877508f203d203cc11301b1018608d83d904ed016627983cb0a150036000844500020aa400c80591cfe13d4006817309a601640bc83bf06fe1fd4154801900c213bc20a8ec1003a177c0c480df0f79018627a800d02e602a426980590d120aa400c84eb0be201ec7a54059801a13d40bc805900c2080202cc07909ea123c00681270cd601846c98059017e004203cc2a90032003427a807902e6134c054807b0882009a03dc4e9082a129203cd06f06fe0184154801907460f0404084f50fea080403c8269040642443d386e7090d01e6154801900c2020427a8441092a02142cc81e91c26248c2bf8918803701e400d405989ea123c70f400d80021114154801901aa0aa400c80a300b202f403d8e7f001902f65b88100801b000403d800d08de13d4247866b1c3e0aa400c80a300b21ba40b28cb11aba07740ac813f09a6105425d80e3025201c47038dc70ace031a051c0c90552006437482a9003201ec73f805900f6003423782a9003213d4247800f02d202a40518feb022a34dc19d8de303f63c8a02ccf8f0552006406a8001055200641d7807b06fe0f0409f805904520bfc2e08bd10495016600684d721c213e43ba87030f76016203dc0fb0001018627a86c0801b00440c181f5001a004202cc155028e056c03080bc801b0aa400c80d5001a05a4154801901f602042cb80cb1cfe125c02c87750e06056c144815480b3125c3ba870321c201ec02c40fb8552006427a90e50d81032615480d50031023e160848281030dfc0eb407b80f603c4356407b80b205241bc8a51219e297a02cc20913b10036154801909ea0044006817b075e0f2405480c90146157a016c82b1a01006601680fb0106001c00c402b96723bec583401d8d1213bc7d1401980020dfc237802b0736043401d8499020a190c03d83a105360cb402c842907e60b2400e80710006049400c8141085a0cb414d837f097a43845ef808e80f700ac01d84bf09860204583405d8ca23662015c001026641e43b987750f8a1d7c015805d09ae3b340848a450446018c1bd80e917be286202ec07b149500ae802846f09ea123c26b810300560cb408784c30d8241e46f187730eea0cac3e287bb1d9a047c508805d1431043e0818903097e0602015c10f148a00ac514410f89ae150c22b87730f8a1d9c0e481671459040e000837f09ae242c26190790eea1ddc3af87bb0db6047c087829b065a1e840968103139a272c04e862f2166270a081c29b074e0dfc237813d17be02b41038c77037e30dc30e8102825b0a6c50b89c500c604f426980e9011e3fba087c4c320f21dcc3b3846f09ea123c0008127025a058c514810f063a364c1df8d8882c7135c22b917b02ce271a096c4d7098641e43b987670eea1eec08f812d0eee1bfc3af8bdf01d2058c0be8a2882c7130c031412d942e05c4509411f80c20dec0b1408f82ae3084292808e80b303a41cd84d708de00ec08684990a6a0414185864320922634759402d805a0042025c859032500b60ba80fb0106001c0c1869100b213d400687f500120e6c26d8a4d09f241f43b9810708821f14013804b025a0614016822506f608e40d140598012003427a8173023e002426d8059098613e43ba87bb030a01847ab862f1351061686b892c80b31a441cd805920f905d6041800702ea060e222800c8303292414a8a4a82eb002447a827f1211058e1118a408267130c25f8a428107250400380fb02661114041413380023fb409980cb17be135c08b80e909f21dcc3ba87771c661f143b3875f0f761bfc0b18b7d213e05d408b810d0de2446419f81810c5219d4103854115b90606725869515b505d656480631585058e5118063144104ce47b816312aa2d7c09983a105360cb464a877303ce254a040c10d0101058e47b84db022e435c27c81330ee638cc08f80110ab60cfc4a9822315b2136c0a182231521047e09e837f074e0a6c08f832d09a602a42a986630d0204840b185e90bda0f44220845900fe008c8c38b7482672b245468143158d04b605d80d1085218ac32e906f1e56169410e412b8b9e41ba07dc0071fe501b61c09116800f001c036816912a6236c80c894a80db001c036894481f31894153409784ae) (ReplayFast.packedGroup 6 0x2d7c0584015802a001c04880a704f6003200ac015012201e400683770d0601dc0338169012e0064056839b0276032c1d087b91c661f1485a807b00ea0cc40418bbe80f70244192800d0c621efc36d873106ee029c079810480330064055807b0d76019c065807902d2025c045910d0f720052045c3bf00f7032c03c801901560e840b480970706024403b8e6f00ce4114008800d0c62022c040807b02a20354053408b837638c485586dc80f70244006863100f2032c1c1911700ea08d40c780df0b9a36e203bc1090033024405385f500f2032c00c8325001a1b041bb80c121d201d200cc019014e032c048869b001a00543df87310ec21b6c26383770c660b5419280f3187611ac0a580c321d20adc30d857b0afa063401c865700f61ea4750807680330244053845701e60062030c62f1de500be01788e300c2265c3c9898e80c3263c01788e31e12265a017c06102de25f44cb802f128e0e3c089402f80c2022c1a580d9005d022e08a8998805f04544cc802f11fe01841a586890722022c4cb8371013e43bc8428cff0616256c052896c813f265c39f87bb06b6263a045ce3f156500be12c811500c204fc498899902d61a241a580ab11c627d44cb81390d061bd44ad8e45080225b414b838d0c5a1cf439f87370e061eec1738c9f104e2ebc017808b0b56089c04f4115932e0e4c089c32917ba263a087c1cd1201025618e862f012a19ea084d0050155041615b81f7018501ee05685790b0201ec03a41038d820802080c0ab01f709fc04040f991c2260480c898881ef2f7447740f59bc6185c6ba40ef8712452a072c58d092901e603c800d2032029a06cc28b015500060538001000e021c8c4800c81af001c056828100e900161be80d709c21a1400240d789c245ca063d02f0c5e1efc3b080be815726f40638909015605ac47690191351031e06b8987018e26f4055816f01e9031e06c8977018e2d7c4df40d981ae261c4b280c7137e02ac4de819101b1031e063896481af035c4de40d982de23b2063c9bd018e261c06bc39106520362063c0e5121202ac35e816f11da26f41bf80ef12a20e6c06b89771da60a6c196801109be04347b680e9018d035e07280d7121103be16f80aa81cb05b405540d997ba26a206bc0ab02de26f4476837d02160c748c989a8800b04e42d78004812b30ec04a87ac81ab1734854402d805a3622069cb5f1229033e1b180030591032e00680b101220c3c05340c99c121a4a043c329000d01f62d781b2800b0df42b181b305ca1ee40178e33010e0574002815e8003000403e40bb800228aa058c00112e902b6000894e815700044db40a78002269a04bc001120d024600089628103000449c4079800223aa03ac0011241019e00089ba80c300044c9404d816210ec898404183be1b0a01dc52b0a4e19d48ba402b8a8a3eaa013c001130a24e413e894e803b18340f140198002258c4dc8041134d0056000896322e226e2007c01512a5003600089b88013192c09a4007930a000600680010012007426c8007012d002600389668003001c00088dc800f007426c88550002438400e84d909f21dd43dd8007219e0202003c00121c2001c26c84f90eea1c0c1b2800709b2000400482cd1401002600080070a7623ba003c009000e1144008885509b6455c00c400980020024501843314090006004800f088a00ac0038027075e0004006800912d225944af8393097e2d4c2e780d505163a0c495402b804e000400680f6804f009c000800d0012003c47c895f073e12fc3788a4d0056083a013c001001a00244b4401980120242000c0ab00021ecc88f4001800200640538009001e001c013843306ee26a402685a90b620c4c03a4027803205a4013402b80760042013c019014e00ac0038027097e26a4481893516be01e2013c009001e134c09e841500ce009c00c80a700c2004427484bb08aa00ac26c8007219e13e43ba875f0c0a26a4481893500f325c438882891239019e0048441001d018606c9045120500ae004800f000e032c03080790056039200cc019014e02b426c800712d6260403390a6815b006447e896b0396260200cc0ad000e00647f940ad81b22602053c0a7015a05a4219800905ae2912056c0a70866002458f407b86624342033c7770dfe3ea4303406187520e2409e822907862f7c056824d0be6000c024868f00c100ee05d812a8033455c008400780f6019c00c84d90076001c46d83650e061dd4067406780f605a400c84d90076001c4a280d7223d00ee00c84d900f6001c01d816921c21edc477843311cd00ee00c839d09b201ec003803b0d22019a05cc285130102ae0538433001226b2053c009138102465258433148901ee03d8001888a000200cc009135a270400c843312d101ee0048df500f6242447b890d156a1f343ac81ea80f7003403d8117012200440048955073e2d4c2878a4d03de41f2048c117001202444aa407b803a01ec00880a709b626a40e990a6814f136c55a82310f9901ee03d801c8107098c055407b80f6024425f89a880f71744053401d83f20026004801d00f6001a03ac433126900ee4c484331301002601d800909ea0d34321815300760d3432182d70866002427a8083146100ee1548001064a01d400484f5078e110419b8445092a00ea03ac0750021020e064838b0b69))) (q (q (ReplayFast.packedGroup 6 0x5b44854027804e25fc03c88e5033e2682013c329004e24041c880871341009e000816d02d625fc472809712de009c4d1806700ca2682013c00102da25fc0b588e5004e0e4c0454097800205b44bf816b11ca0c541c6808b846e266a043cbdd1335019e1d9853f0001019637a895d027e1a24055828b12663914142894880bf0ccc02f405580ae24bc02a801100ca24fc8c0893d065224d481787c30dc2146413d90ef125a24ac08e88f480cb015c4978393065224f45ee893480af24f449a800102de022a02ac055125e24d4000816f11b2018449e4055927a015435188f480ab24f48c0800102d623640638934808726844778099127900e66f38dd300c63762018c5450062029c00085051c3100c6021858b014e151c2a580310072000422185450002187c7da850505560ab46f14043814e151c00085051c3900e604b858d014e152c2a485450a8e07740218dfd1c5636d401c90530e261d1402a8d61087602747058e27041a40746e5405583ba0274705820d1b9615ac3434043814e025c043858d0a92010c03280bb014e025c04385470b1a152c01881dd041a015c056833d060e1c4c707874500aa0b646c78fc5016101962c580ab014e152c05d81dd0bf2019438f8ea1067a354c21d8db680cb02ec0538097010e110c2c6854b0bf2019421d80b31b6e405c35580a11aa10196053854b0b1a07746ad8d5300ce0cf46758713041a3b7c6aa806503c202946b340bb812e021c2a484f0814b144c28b8f6b1eca0292059ce0d00ce3512056c5051b5d025e2c680a70062152c2a485451ba637b46d481dd067a1c4c3cf8097041a34840338dd8812f370c0568df10876025a058c2cf1ded029e28480008147300406840a1884e090449940979bb2370c6d483071aad015e2828dc68087141402140519a3a37440338dd4808714f4278803780ce381a01acf971f224322018c0010a9213c4018850501ca00c62c6803100ce082c10a854b0a8a145c0ee80971b8a36ac19e87130e8a015c7018e070876356402a868705aa15a478e8e048063082c10a854b0a8a145c0ee80311a0e344c69380b1067900c610582150b1a00c401b90631a2900c601a82150a961634389803120c63422018c2150a8a163429881dd0072014419e8197006208d469982a919be12540218443229a02ca01bc1dd0b1a08543a2856b0d0e01947a78edf014a11bc24880a719cd00d610582150a9615142a3858d03ba028c01b8035014234ac68c8d3d07b60c1c781871319d21d147a7843b1a85028e6788cef19da33d4032803907b60c1c3898ce10e8a3d3c21d8cf6806b028c10582150a96151428b81dd1a0e344c693803501631c4c3a2879f015a34a421d8ce500aa1a1c16a85691a5a3c7469740ad8bf2167412f85650bb1028e2318037041608542a5853103ba028c1ee87490ea21d1436c80351a0a01942b586871e9e338c21d8d0a814716342c5842108a6028c10a854b0a0a3422051c4210b161634229820b042a152c2a281dd006a1c4c3a28505012e345411e80651e9e028c053c43b1a69029603280ec8147339c68a8d090f02349204bc0971a65026e318809a814336b40338d0c813f138c6ff8412813b350470580671bf9025e0338e0081231344000405f8222017a046c22907523914050408ba0322362041c14f001902060b5800080f736246ea84711bc101e60b7800080ef05b4000405980b219f203ac62f131100be1fd802e80cf0fe4017406387ee00ba02cc583005d00b62bf802e80570d8405140158c0200aa006c015001a00b2013c32912fd008e01784811cce2c2200ac44d00590036097813119e5001e1e9802e8003008c04380070002019c1c980a717ba0032000c001002a009c197805900ed017614680aa80b3029c0118087000e00348c4864300b2035a013c02302f201e400a838700020a6c0318ffb0046069c0408075036201743ab802680eb008c003801503420a1c03a405d802a000403c83870d12008c02e406380c6003203bc02302f1018e00a80a701d200041d68023010e001c1ad91890f7e190c37f9003209101760ff80268047003403c805d0022018c0338169012e0054000832d07420a6c64a87b90206029c03c8077002a000419683a105360e1c09e904d010231dc763822b0b764124332865d0f7a008c0a7817680ef0054000832d053601e41c3813d01a219cc00180cf0596053c31b825500f6029a031c079002a0004196829b070e04f47f78ed302fe198c34084eb0aa610c4055808d024204640568ca7058e03ea02ec00d00f205a404b904500ce029c344801500020cb41d0829b070e04f4263805d0eba1ee403180e921261ef461b8eb3085201dc03dd04d010101de722809d184d017608684df1c661d9c70d8e49181a02b200cc29f104d0006053800d0002001c058838d010e2f72000c019077e029c03c8169012e02c408583970002003404a864300ba3b04056405d803201e40b480970162042c1cb800d012a190c000865100220bec275864f063a1aec05583a7002a096402e828300ea066c03b8e8b178e434c67e8d7d1b0e0fd483540778336086410b8161081a3f1a02ec01900021aec08040198032190c058807902d2025c1cb800d02160254053401980020e9c03c816901621acc27580110176049c02e400180ce000403c8169012e) (ReplayFast.packedGroup 6 0x11c0218d4e801f001c00e808700f20124009864300ee006402c800f0216235200cc31d11de26ac4a9890b072a00ea007c0130c8601e4043804900b200e447340078006262c0018989000e238480c8980800f001c03080a71cfd001e0048087027a024401380031312132c05585af001e00444c080750d261f0439d80191da6198c03484ab07a211540038464803300240018087004e262426580ab0b5e013c064801f0059001e00f8006801f000c09e808111fa26040048087004e000c4c484cb015616bc34480750d320984349895912d61ee47228e331c362512001c00901560a2c02a828d0006021c19483b5004e003c3618371104e1f0427f801900423fa45ee8035010200f200cc0090156021c013800f104e1f0c37083710006006419481c112f5000e0048019010e0ca40558027001e0dc441387c10f8613fc370800312e23fa446f808121de23ea001c0090156021c013800f104e1f0427f828b00aa16bc0148285051a1a241da80211fd2000c46d80810061000e0268e450006235a010c009015600bc026891c8033002404380ab004e0064007c9ab0012018c01080ab051a0a2c007892500aa08a40228003094e3944062801f0001008602f890b00ba0082000c087004e001c000405d80be017400483b501560a14018405d80ba24940e18329138201348c0834680bb002402e40639f4a017e00480ab00be015404088ef0a660e34146800f12f20134492406180121e4202fc00901b1016e030891c80a701cc77b85cd01fe35da028c07914b223c201dc10b007500e618e803880831a6c361403f865a028a01ec03d073e0e444c5403d91fa0e4c486403b81e21bea01cc095067e30ea01ac8e711de00e461d838b0726190c60288f08067029c709402f8172252a00bc4df021a03c4264803b067e01048c98675002d00ae0178033012600aa017c093005e021410a80f5005e0214109803d1f823e6c019802f0126381c0008daf1b8e35743c08307046a08ec70c803f1a9500ce0178087006500be04980351a6e384c0178e06806b00d40fe80ae8093237c02c89788083167c05f403f885e43ca015ce07005637e201cc0f711cd00de486890b00de235201acdf9006e34da018c8f7128a254c4a583910b0900ae0318e128047017c243400189e2000200ec2df0001006e0de8000802714dc000400d89ca0002005c6bd00010026225800080070004268813d02d608a41c48079003a0024001800b1f2a0034864861100260ea415083690966039c291800118aa141c632401380020cd4093850501050036000800900f205ac1c482291f120934024807c80171884000801d00d601c403c8009039e0cd41c4816b2192006c00640038002002400e8079071205ac2688003219203bc029800b039e01c419a85050019002e000861108b6141404f400380060e2411480a88007002400e8389027a002c009845b01ba036c01181d9011a000c01f8ea680470004271857709150026000844b001100367c4800c803f111c0004009800200740e381c5038619bc03c8389045205ac09e849d066e00ac00f8023096212cc1b4826b01d6116c071845d0ce20022011c00102d601e4015801d03860cdc0e3866f008219ac2cd8023091a0f9c01885030071008e000801d071200ac0e1816b00f20714020900b0cd6138c2cd84831d1e048c5ef8eaf088e00d4011404180020cdc24e8041024e138c049848080830104000401f800200ac00e81c300f20cdc24e81c7038a0e24114816b06ae0d8c05e80cd00a21a3c29c801e80a300041c4816b2192184415286690083002427185050909002600480108057000400e81c3071205ac09e8089017a0334760802b0be2113c2838838803b00040458079066e024c02d816b003a1ae42a68ec4803b0004020808b00f20cdc02d8389045205ac028834b003a344447980d3124d0146000808b00f20cdc049805b071205ac09e86c309ce0224028800d1abe3b02028c0bd024e03842404041811601e419b809300b608a410f80510b1e01ec35c8097008101ee0458079066e016c33780931e4e01fa028c001011601e419b805b043e12740498389045205ac0288de30da209cc71b860d00f501fe00085091d890146045809300b601e419b821717be3a9424e805080f73e2472d40698a0e000200dc5070035016e049805a8073127401c405b800201ec337805b00d2111c03f405b80b620e402d82290116025c03d866f08b60f64047405b811601e41148097066e016a04bc3b12181016e0008079011605ac02d407b967e000202dc49d0022049c335807a8013002402d8d8a81271414000408b875208a48d18272810f110c000407d8452420472d4067805a019a018c5990062164200fc66f038a007a025c0550096009a02fc5990062399a02cc0870156009c2b187bf0db616bc03781450002022c03e80f100e626b44b88537063a190c02f891d088e016203ec087015601f4013408b8156009c2b187c109fe16bc037837d099a05140008055016a172404c8d4f029a1af409b4087800205b4037837d200a24344bd8093135901be037837d0116021c326831d187601dc481408b96be40644b8406f800a02ac00086bf028a08040374087800205b447d4005800a009c2d7800102da06cc078890280cf0c9404d4005804e0e7c00240658002)) (q (ReplayFast.packedGroup 3 0x12a005c8ef000b00240438007004e02ac00284cb0016237400f8066801700240558007010e1a6c01b800516be237c01384cb0b5e17f43dd86930c5e239a003c00b1382002c02880068017001c009800f0cc6004403c800b11de26ac00b80648017002400680070016003c00e801900da02dc04380130cc6004403c87690d1200847d680150aa200240438027015616bc01485810f3a00fc029402980b6235a010c0090156021c01385af000e002c00780130cc6386400f84908033002404380070026003c331801100f2002c0138057008e172405a80190566353c3dc80fd1c6601dc70d810e8033002404380b50b92) (ReplayFast.packedGroup 2 0x2400080050082001a000c00500062604001800501f2002404380ab003e00b40008e2d1d7e0f843698e2300363bda002c01f0012001c03b869b010e01e401b90450022002c00280ab005a0034083802b00d2008c019400d801202ac003808716be25e401384cd21e20ef4012870d12a6259c38187bb0622))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28852 : (runProg 6 (evenMask 217) (s28852,get4 s28852 0) p28852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h12 h24 h44 h60 h64 h72 h76 h80 h99 h103 h104 h106 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s28852 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4024 u8 8) u72 72) u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1009,(R (R Z5176 u106 106) u126 126),Z1009,Z1009⟩,⟨(R u104 Z1856 104),Z6350,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2867,(R (R Z7777 u44 44) u99 99),Z2867,Z2867⟩⟩,⟨⟨(R Z190 u72 72),Z4350,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u24 Z1206 24),(R Z5388 u126 126),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2236 u99 99),(R Z6566 u64 64),(R Z2236 u99 99),(R Z2236 u99 99)⟩,Z3105⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4775 u8 8) u72 72),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1408,Z5676,Z1408,Z1408⟩,⟨(R u80 Z2474 80),(R Z6772 u44 44),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4852 u8 8) u72 72) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1528 93),(R Z6066 u99 99),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u60 Z2646 60),(R Z7323 u99 99),(R u60 Z2646 60),(R u60 Z2646 60)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4130,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1041 u88 88),(R Z5228 u106 106),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1924,Z6394,Z1924,Z1924⟩,⟨(R u113 Z2933 113),Z7835,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z281,Z4432,Z281,Z281⟩,⟨(R u93 Z1292 93),Z5438,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2314 109),(R Z6632 u44 44),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z558,(R (R Z4794 u8 8) u72 72),Z558,Z558⟩,⟨(R u12 Z1425 12),(R Z5741 u126 126),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u113 Z2513 113),(R Z6838 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3501⟩,⟨⟨Z923,(R (R (R Z4874 u8 8) u72 72) u126 126),Z923,Z923⟩,⟨(R u93 Z1580 93),Z6126,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2708 113),Z7498,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4208,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R Z5294 u106 106),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2057 103) 104),Z6436,(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,(R (R (R Z2998 u106 106) u124 124) u126 126)⟩,⟨⟨(R Z321 u8 8),Z4588,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1347,Z5523,Z1347,Z1347⟩,⟨(R u45 Z2331 45),Z6668,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3311 u124 124) u126 126)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4813 u8 8) u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z5964,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2531 49),(R Z6877 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3616⟩,⟨⟨Z960,(R (R (R Z4903 u8 8) u72 72) u126 126),Z960,Z960⟩,⟨(R Z1654 u88 88),Z6182,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2779,Z7586,Z2779,Z2779⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4276,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1158 24),Z5330,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2144,Z6526,Z2144,Z2144⟩,Z3043⟩,⟨⟨(R u65 Z446 65),(R (R Z4757 u8 8) u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1380,Z5583,Z1380,Z1380⟩,⟨(R u45 Z2398 45),Z6731,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3339⟩,⟨⟨Z750,(R (R Z4832 u8 8) u72 72),Z750,Z750⟩,⟨(R u93 Z1494 93),Z6014,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2586 49),(R Z7166 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3710⟩,⟨⟨Z991,Z5106,Z991,Z991⟩,⟨(R Z1759 u106 106),Z6244,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2820,(R Z7716 u44 44),Z2820,Z2820⟩,(R (R Z3988 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4031 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5196,Z1023,Z1023⟩,⟨(R u104 Z1861 104),(R Z6366 u99 99),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u104 Z2872 104),(R Z7789 u99 99),(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4364 u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1214 24),Z5407,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨(R Z2240 u99 99),(R Z6578 u99 99),(R Z2240 u99 99),(R Z2240 u99 99)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u12 Z513 12),(R (R Z4780 u8 8) u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1412,Z5693,Z1412,Z1412⟩,⟨(R u104 (R u80 Z2481 80) 104),(R Z6799 u44 44),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4857 u8 8) u72 72) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1534 93),Z6078,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2664,(R Z7346 u44 44),Z2664,Z2664⟩,Z3793⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4156,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R Z5251 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u104 Z1962 104),Z6408,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2946,Z7846,Z2946,Z2946⟩⟩,⟨⟨Z291,(R Z4506 u126 126),Z291,Z291⟩,⟨Z1307,Z5445,Z1307,Z1307⟩,⟨(R u109 Z2318 109),(R Z6640 u44 44),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3237⟩,⟨⟨(R Z562 u76 76),(R (R Z4799 u8 8) u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R Z5788 u126 126),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u113 Z2517 113),(R Z6852 u99 99),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3545⟩,⟨⟨Z927,(R (R (R Z4885 u8 8) u72 72) u106 106),Z927,Z927⟩,⟨(R u93 Z1590 93),(R Z6136 u99 99),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2734,(R Z7521 u64 64),Z2734,Z2734⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4228 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1139,(R Z5308 u126 126),Z1139,Z1139⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z6446 u64 64),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,(R u60 Z3003 60)⟩,⟨⟨Z340,Z4620,Z340,Z340⟩,⟨Z1354,(R Z5530 u126 126),Z1354,Z1354⟩,⟨(R u45 Z2336 45),Z6676,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3315 u124 124)⟩,⟨⟨(R Z694 u16 16),(R (R Z4817 u8 8) u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1477 29),Z5980,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2551 113),(R Z6958 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3632⟩,⟨⟨Z970,Z5062,Z970,Z970⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6198 u99 99),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2784 u126 126),Z7625,(R Z2784 u126 126),(R Z2784 u126 126)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4310,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1187,(R Z5345 u106 106),Z1187,Z1187⟩,⟨(R Z2159 u44 44),(R Z6536 u99 99),(R Z2159 u44 44),(R Z2159 u44 44)⟩,(R Z3047 u124 124)⟩,⟨⟨Z459,(R (R Z4762 u8 8) u72 72),Z459,Z459⟩,⟨Z1388,Z5598,Z1388,Z1388⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6745,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3353⟩,⟨⟨(R u80 Z806 80),(R (R Z4837 u8 8) u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1499 93),Z6024,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2590 49),(R Z7181 u44 44),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3719⟩,⟨⟨(R u24 Z995 24),(R Z5131 u106 106),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1763 u106 106),(R Z6260 u99 99),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u103 Z2827 103),Z7724,(R u103 Z2827 103),(R u103 Z2827 103)⟩,(R (R Z3996 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4041 u8 8) u72 72) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1030,Z5207,Z1030,Z1030⟩,⟨(R Z1868 u99 99),Z6378,(R Z1868 u99 99),(R Z1868 u99 99)⟩,⟨(R u104 Z2880 104),(R Z7820 u44 44),(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨(R u65 Z227 65),Z4374,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1223 24),(R Z5424 u106 106),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6586 u99 99),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,Z3176⟩,⟨⟨Z525,(R (R Z4785 u8 8) u72 72),Z525,Z525⟩,⟨(R u60 Z1417 60),(R Z5718 u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u49 Z2505 49),Z6807,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3465⟩,⟨⟨Z904,(R (R Z4862 u8 8) u72 72),Z904,Z904⟩,⟨(R u29 Z1556 29),Z6086,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2675 u124 124),(R Z7377 u44 44),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3800⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4186,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1083 93),(R Z5261 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1969,(R Z6416 u99 99),Z1969,Z1969⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z295 u72 72),(R Z4526 u106 106),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1327,(R Z5462 u126 126),Z1327,Z1327⟩,⟨(R u109 Z2322 109),(R (R Z6652 u44 44) u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3259⟩,⟨⟨(R u12 Z573 12),(R (R Z4803 u8 8) u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1444,(R Z5805 u126 126),Z1444,Z1444⟩,⟨Z2522,(R Z6863 u44 44),Z2522,Z2522⟩,Z3566⟩,⟨⟨Z932,(R (R Z4890 u8 8) u72 72),Z932,Z932⟩,⟨(R u93 Z1594 93),Z6154,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2749,(R Z7556 u64 64),Z2749,Z2749⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4252,Z88,Z88⟩,⟨(R Z1144 u88 88),Z5315,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 Z2073 104),(R Z6498 u99 99),(R u104 Z2073 104),(R u104 Z2073 104)⟩,(R u60 Z3009 60)⟩,⟨⟨(R u103 Z344 103),(R Z4730 u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1358,Z5538,Z1358,Z1358⟩,⟨(R u109 Z2359 109),Z6692,(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3319⟩,⟨⟨(R u80 Z710 80),(R (R Z4822 u8 8) u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1486 93),Z5992,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2555 113),(R Z7033 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3641⟩,⟨⟨Z980,Z5073,Z980,Z980⟩,⟨Z1712,Z6210,Z1712,Z1712⟩,⟨Z2796,(R Z7690 u44 44),Z2796,Z2796⟩,Z3922⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4319,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1195 u88 88),(R Z5356 u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2209,Z6548,Z2209,Z2209⟩,Z3051⟩,⟨⟨(R u12 Z472 12),(R (R Z4767 u8 8) u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1396,(R Z5623 u126 126),Z1396,Z1396⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6755 u99 99),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3373⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4842 u8 8) u72 72) u106 106),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),Z6038,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2605 113),(R Z7272 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3756⟩,⟨⟨Z999,Z5142,Z999,Z999⟩,⟨Z1789,Z6272,Z1789,Z1789⟩,⟨(R u103 Z2833 103),(R Z7729 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R (R Z4007 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4046 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1037 u88 88),Z5221,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1906 109),Z6386,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2895 49),(R (R Z7826 u44 44) u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z267,Z4408,Z267,Z267⟩,⟨(R u29 Z1255 29),Z5432,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2298 45),(R Z6594 u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3183⟩,⟨⟨Z554,(R (R Z4789 u8 8) u72 72),Z554,Z554⟩,⟨(R u12 Z1421 12),Z5724,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u113 Z2509 113),Z6815,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3495⟩,⟨⟨Z908,(R (R Z4867 u8 8) u72 72),Z908,Z908⟩,⟨(R u29 Z1566 29),Z6106,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2679 u124 124),(R Z7397 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4196,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1099 24),Z5279,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u104 (R u103 Z2012 103) 104),Z6428,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R Z299 u72 72),Z4568,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1335,(R Z5479 u126 126),Z1335,Z1335⟩,⟨(R u109 Z2326 109),Z6660,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3298⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4808 u8 8) u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1463 u76 76) u124 124),(R (R Z5852 u106 106) u126 126),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u49 Z2526 49),Z6871,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩,⟨⟨Z941,(R (R (R Z4896 u8 8) u72 72) u126 126),Z941,Z941⟩,⟨(R u80 Z1638 80),(R Z6166 u64 64),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2764,(R Z7565 u64 64),Z2764,Z2764⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4265,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1148,Z5321,Z1148,Z1148⟩,⟨(R u109 Z2121 109),Z6512,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3037⟩,⟨⟨(R u1 Z408 1),(R (R Z4753 u8 8) u72 72),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,(R Z5568 u106 106),Z1368,Z1368⟩,⟨(R u45 Z2385 45),Z6704,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3328⟩,⟨⟨Z724,(R (R Z4827 u8 8) u72 72),Z724,Z724⟩,⟨(R u93 Z1490 93),(R Z6004 u44 44),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2575,(R (R Z7138 u44 44) u99 99),Z2575,Z2575⟩,Z3649⟩,⟨⟨Z986,Z5087,Z986,Z986⟩,⟨Z1735,Z6228,Z1735,Z1735⟩,⟨(R Z2810 u39 39),(R (R Z7704 u64 64) u99 99),(R Z2810 u39 39),(R Z2810 u39 39)⟩,(R (R Z3982 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,Z4334,Z177,Z177⟩,⟨(R Z1199 u88 88),Z5376,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2219,Z6556,Z2219,Z2219⟩,(R u60 Z3067 60)⟩,⟨⟨Z502,(R (R Z4771 u8 8) u72 72),Z502,Z502⟩,⟨Z1403,Z5654,Z1403,Z1403⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6763 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3385⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R Z4847 u8 8) u72 72) u126 126),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),Z6050,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2628,Z7285,Z2628,Z2628⟩,Z3761⟩,⟨⟨Z1003,Z5159,Z1003,Z1003⟩,⟨Z1822,Z6284,Z1822,Z1822⟩,⟨(R u24 Z2844 24),(R (R Z7753 u44 44) u64 64),(R u24 Z2844 24),(R u24 Z2844 24)⟩,(R (R Z4014 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4025 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1017,(R Z5177 u106 106),Z1017,Z1017⟩,⟨(R u104 Z1857 104),Z6352,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2868,(R (R Z7778 u44 44) u99 99),Z2868,Z2868⟩⟩,⟨⟨(R Z191 u76 76),Z4354,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u24 Z1208 24),Z5389,(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2237 u99 99),(R Z6568 u64 64),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4777 u8 8) u72 72) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1409,(R Z5678 u126 126),Z1409,Z1409⟩,⟨(R u104 Z2478 104),(R Z6778 u64 64),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4853 u8 8) u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1529 93),(R Z6068 u99 99),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u60 Z2648 60),Z7330,(R u60 Z2648 60),(R u60 Z2648 60)⟩,Z3767⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4132,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1042,(R Z5233 u126 126),Z1042,Z1042⟩,⟨Z1930,Z6396,Z1930,Z1930⟩,⟨(R u113 Z2934 113),(R Z7841 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z282,Z4468,Z282,Z282⟩,⟨(R u93 Z1293 93),Z5439,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2315 109),(R Z6634 u44 44),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z559 u76 76),(R (R Z4795 u8 8) u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u60 Z1426 60),Z5742,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u113 Z2514 113),(R Z6841 u44 44),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3505⟩,⟨⟨Z924,(R (R Z4875 u8 8) u72 72),Z924,Z924⟩,⟨(R u93 Z1581 93),Z6128,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2713 113),(R Z7515 u44 44),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4212,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1127,(R (R Z5296 u106 106) u126 126),Z1127,Z1127⟩,⟨(R u104 (R u103 Z2058 103) 104),Z6438,(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,Z2999⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4608,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1348,(R Z5525 u106 106),Z1348,Z1348⟩,⟨(R u45 Z2332 45),(R Z6670 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3312 u124 124) u126 126)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4814 u8 8) u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1471 29),Z5968,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2532 49),Z6878,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3618⟩,⟨⟨Z967,Z5057,Z967,Z967⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6184,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2781 u126 126),(R Z7587 u64 64),(R Z2781 u126 126),(R Z2781 u126 126)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4293,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1164,Z5339,Z1164,Z1164⟩,⟨Z2156,Z6528,Z2156,Z2156⟩,Z3044⟩,⟨⟨(R u65 Z447 65),(R (R Z4758 u8 8) u72 72),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,(R Z5586 u126 126),Z1383,Z1383⟩,⟨(R u109 Z2409 109),Z6734,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3341⟩,⟨⟨(R u80 Z755 80),(R (R Z4833 u8 8) u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1495 93),Z6016,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2587 49),(R Z7169 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3713⟩,⟨⟨Z992,Z5111,Z992,Z992⟩,⟨(R Z1760 u106 106),Z6252,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u103 Z2821 103),(R (R Z7717 u44 44) u64 64),(R u103 Z2821 103),(R u103 Z2821 103)⟩,(R (R Z3990 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4032 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1024,Z5198,Z1024,Z1024⟩,⟨(R u104 Z1862 104),(R Z6368 u99 99),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u104 Z2874 104),(R (R Z7790 u64 64) u99 99),(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨(R u1 Z200 1),Z4366,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1216 24),Z5418,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2241 u99 99),(R Z6580 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u12 Z518 12),(R (R (R Z4782 u8 8) u72 72) u126 126),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1413,Z5694,Z1413,Z1413⟩,⟨(R u49 Z2490 49),Z6802,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4858 u8 8) u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1553,Z6080,Z1553,Z1553⟩,⟨Z2667,Z7351,Z2667,Z2667⟩,Z3794⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4164 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),Z5253,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u104 Z1963 104),Z6410,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u60 Z2947 60),(R Z7847 u64 64),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z292,(R Z4508 u126 126),Z292,Z292⟩,⟨Z1321,Z5448,Z1321,Z1321⟩,⟨(R u109 Z2319 109),(R Z6644 u44 44),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3242⟩,⟨⟨(R Z563 u76 76),(R (R Z4800 u8 8) u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u60 (R u12 Z1433 12) 60),(R Z5796 u106 106),(R u60 (R u12 Z1433 12) 60),(R u60 (R u12 Z1433 12) 60)⟩,⟨(R u113 Z2518 113),(R Z6853 u99 99),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3546⟩,⟨⟨Z928,(R (R (R (R Z4887 u8 8) u72 72) u106 106) u126 126),Z928,Z928⟩,⟨(R u93 Z1591 93),Z6146,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2736,(R (R Z7532 u44 44) u99 99),Z2736,Z2736⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4240,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1140,(R Z5312 u126 126),Z1140,Z1140⟩,⟨(R u104 (R u103 Z2064 103) 104),(R Z6448 u64 64),(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,(R u60 Z3005 60)⟩,⟨⟨(R u103 Z341 103),(R Z4660 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1355,Z5531,Z1355,Z1355⟩,⟨(R u45 Z2337 45),Z6682,(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3316 u124 124) u126 126)⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4819 u8 8) u72 72) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1483 29),Z5986,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2552 113),(R (R Z7021 u44 44) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3633⟩,⟨⟨Z971,(R Z5066 u106 106),Z971,Z971⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6200 u99 99),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2785 u126 126),(R Z7626 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4314,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1191,(R Z5350 u126 126),Z1191,Z1191⟩,⟨(R Z2160 u44 44),(R Z6542 u44 44),(R Z2160 u44 44),(R Z2160 u44 44)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u12 Z460 12),(R (R Z4763 u8 8) u72 72),(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1391,Z5599,Z1391,Z1391⟩,⟨(R u109 Z2420 109),(R Z6747 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3357⟩,⟨⟨(R u80 Z807 80),(R (R Z4838 u8 8) u72 72),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1501 29),(R Z6028 u64 64),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2591 49),(R Z7187 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3722⟩,⟨⟨(R u24 Z996 24),(R Z5136 u126 126),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1786 u39 39),(R Z6266 u44 44),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u103 Z2829 103),Z7725,(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R (R Z3998 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4042 u8 8) u72 72) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1031,Z5210,Z1031,Z1031⟩,⟨(R u45 Z1879 45),Z6380,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u104 Z2883 104),(R (R Z7822 u44 44) u64 64),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨(R u65 Z232 65),Z4384,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 (R Z1224 u8 8) 24),Z5427,(R u24 (R Z1224 u8 8) 24),(R u24 (R Z1224 u8 8) 24)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6588 u99 99),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3179 u64 64)⟩,⟨⟨Z531,(R (R Z4786 u8 8) u72 72),Z531,Z531⟩,⟨Z1418,Z5719,Z1418,Z1418⟩,⟨(R u113 Z2506 113),(R Z6809 u99 99),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3488⟩,⟨⟨Z905,(R (R Z4863 u8 8) u72 72),Z905,Z905⟩,⟨(R u29 Z1557 29),Z6090,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2676 u124 124),(R (R Z7382 u44 44) u64 64),(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4188,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1091,Z5264,Z1091,Z1091⟩,⟨Z1975,(R Z6422 u44 44),Z1975,Z1975⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z296 u72 72),(R Z4546 u126 126),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1329,Z5469,Z1329,Z1329⟩,⟨(R u109 Z2323 109),Z6654,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3260⟩,⟨⟨(R u12 Z579 12),(R (R Z4804 u8 8) u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1450,Z5806,Z1450,Z1450⟩,⟨(R u49 Z2523 49),(R Z6864 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3572⟩,⟨⟨Z933,(R (R (R Z4892 u8 8) u72 72) u126 126),Z933,Z933⟩,⟨(R u93 Z1595 93),Z6156,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2750,Z7559,Z2750,Z2750⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4254,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1145 u88 88),Z5316,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R Z2082 u72 72) 104),(R Z6500 u99 99),(R u104 (R Z2082 u72 72) 104),(R u104 (R Z2082 u72 72) 104)⟩,Z3011⟩,⟨⟨(R u103 Z345 103),(R Z4732 u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1359,(R Z5540 u126 126),Z1359,Z1359⟩,⟨(R u109 Z2364 109),Z6694,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3320⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4824 u8 8) u72 72) u126 126),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1487 93),(R Z5994 u99 99),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2556 113),(R Z7094 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3642⟩,⟨⟨Z983,Z5076,Z983,Z983⟩,⟨Z1723,Z6212,Z1723,Z1723⟩,⟨Z2802,(R Z7696 u64 64),Z2802,Z2802⟩,(R (R Z3978 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z139 u99 99),Z4322,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1196 u88 88),Z5357,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2212 u44 44),Z6550,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u60 Z3054 60)⟩,⟨⟨(R u12 Z475 12),(R (R Z4768 u8 8) u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1400,(R Z5648 u126 126),Z1400,Z1400⟩,⟨(R u109 Z2424 109),(R Z6757 u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3375⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4843 u8 8) u72 72),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1505 29),Z6040,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2612 113),(R Z7275 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3758⟩,⟨⟨(R u24 Z1000 24),(R Z5146 u126 126),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1791 u39 39),Z6276,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2835,(R Z7731 u64 64),Z2835,Z2835⟩,(R (R Z4008 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4048 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),Z5223,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6388,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2907 49),(R Z7830 u44 44),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z268 u8 8),Z4418,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1281 93),Z5433,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2302 45),(R Z6596 u99 99),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3211⟩,⟨⟨Z555,(R (R Z4790 u8 8) u72 72),Z555,Z555⟩,⟨(R u60 Z1422 60),(R Z5732 u106 106),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u113 Z2510 113),(R Z6817 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3496⟩,⟨⟨Z920,(R (R (R Z4869 u8 8) u72 72) u106 106),Z920,Z920⟩,⟨(R u29 Z1567 29),Z6114,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2680 u124 124),Z7490,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4198,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1107 24),Z5281,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 (R u103 Z2013 103) 104),Z6430,(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,(R (R (R Z2995 u106 106) u124 124) u126 126)⟩,⟨⟨Z300,Z4576,Z300,Z300⟩,⟨Z1341,(R (R Z5492 u106 106) u126 126),Z1341,Z1341⟩,⟨(R u109 Z2328 109),Z6662,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3299⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4809 u8 8) u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5930,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u49 Z2528 49),(R Z6873 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3613⟩,⟨⟨Z957,(R (R Z4897 u8 8) u72 72),Z957,Z957⟩,⟨(R u80 Z1642 80),(R Z6168 u64 64),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2770,(R Z7581 u44 44),Z2770,Z2770⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4266,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1149 24),Z5323,(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u109 Z2122 109),Z6518,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3038⟩,⟨⟨(R u65 Z434 65),(R (R Z4754 u8 8) u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1369,(R (R Z5570 u106 106) u126 126),Z1369,Z1369⟩,⟨(R u45 Z2386 45),(R Z6708 u64 64),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3333⟩,⟨⟨(R Z746 u16 16),(R (R Z4828 u8 8) u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1491 93),Z6006,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2576 49),(R (R Z7144 u64 64) u99 99),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3651⟩,⟨⟨Z988,Z5089,Z988,Z988⟩,⟨Z1736,(R Z6232 u64 64),Z1736,Z1736⟩,⟨(R u103 Z2816 103),(R Z7712 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩,(R (R Z3983 u8 8) u72 72)⟩⟩,⟨⟨⟨Z183,Z4336,Z183,Z183⟩,⟨(R u24 Z1202 24),Z5377,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2222,Z6558,Z2222,Z2222⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R Z506 u76 76),(R (R Z4772 u8 8) u72 72),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1404,Z5666,Z1404,Z1404⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6766,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3432⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R (R Z4848 u8 8) u72 72),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1509 29),Z6052,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u60 Z2633 60),(R Z7291 u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3762⟩,⟨⟨(R u24 Z1006 24),Z5161,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1828,Z6286,Z1828,Z1828⟩,⟨(R u24 Z2847 24),Z7761,(R u24 Z2847 24),(R u24 Z2847 24)⟩,(R (R Z4016 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4028 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1018,(R Z5192 u126 126),Z1018,Z1018⟩,⟨Z1858,Z6358,Z1858,Z1858⟩,⟨(R u104 Z2869 104),(R (R Z7780 u44 44) u99 99),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4356,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u24 Z1210 24),(R Z5402 u106 106),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2238,(R (R Z6574 u44 44) u99 99),Z2238,Z2238⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4778 u8 8) u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1410,Z5679,Z1410,Z1410⟩,⟨(R u104 (R u80 Z2479 80) 104),Z6793,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3454⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4854 u8 8) u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1531 93),(R Z6074 u44 44),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2651,(R Z7331 u64 64),Z2651,Z2651⟩,Z3773⟩⟩,⟨⟨⟨Z35,Z4136,Z35,Z35⟩,⟨(R u29 Z1044 29),Z5238,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1931,(R Z6400 u64 64),Z1931,Z1931⟩,⟨(R u113 Z2939 113),Z7844,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z283,Z4476,Z283,Z283⟩,⟨(R u93 Z1299 93),(R Z5441 u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2316 109),(R Z6636 u44 44),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4797 u8 8) u72 72) u126 126),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5752 u126 126),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u113 Z2515 113),(R (R Z6849 u44 44) u99 99),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨Z925,(R (R (R Z4883 u8 8) u72 72) u106 106),Z925,Z925⟩,⟨(R u93 Z1582 93),Z6130,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2720 113),Z7516,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4218,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1128,(R Z5297 u106 106),Z1128,Z1128⟩,⟨(R u104 (R u103 Z2059 103) 104),Z6440,(R u104 (R u103 Z2059 103) 104),(R u104 (R u103 Z2059 103) 104)⟩,(R u60 Z3000 60)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z4616 u126 126),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1349,Z5526,Z1349,Z1349⟩,⟨(R u45 Z2333 45),(R Z6672 u64 64),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z671,(R (R Z4815 u8 8) u72 72),Z671,Z671⟩,⟨(R u29 Z1472 29),Z5974,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2549 113),(R Z6880 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3619⟩,⟨⟨Z968,Z5058,Z968,Z968⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6190,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2782 u126 126),(R (R Z7598 u44 44) u99 99),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4305 u126 126),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,Z5341,Z1167,Z1167⟩,⟨(R Z2157 u44 44),(R Z6532 u64 64),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3045⟩,⟨⟨(R u65 Z452 65),(R (R Z4759 u8 8) u72 72),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1384,Z5587,Z1384,Z1384⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z6739 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3351⟩,⟨⟨(R u80 Z757 80),(R (R Z4834 u8 8) u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1496 93),Z6020,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2588 49),(R Z7171 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3715⟩,⟨⟨Z993,Z5118,Z993,Z993⟩,⟨Z1761,Z6254,Z1761,Z1761⟩,⟨Z2822,Z7720,Z2822,Z2822⟩,(R (R Z3992 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4034 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1025,Z5199,Z1025,Z1025⟩,⟨(R u104 Z1863 104),(R Z6374 u44 44),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2877,(R (R Z7793 u64 64) u99 99),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z221 65),Z4368,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1219 24),Z5419,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2273,(R Z6582 u99 99),Z2273,Z2273⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u12 Z519 12),(R (R Z4783 u8 8) u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1414,Z5697,Z1414,Z1414⟩,⟨(R u49 Z2491 49),Z6803,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3462⟩,⟨⟨Z883,(R (R Z4859 u8 8) u72 72),Z883,Z883⟩,⟨(R u29 Z1554 29),Z6082,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2670,(R Z7352 u64 64),Z2670,Z2670⟩,Z3795⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4176,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),Z5257,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u104 Z1964 104),Z6412,(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u60 Z2949 60),(R Z7848 u64 64),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z293,Z4512,Z293,Z293⟩,⟨Z1322,Z5455,Z1322,Z1322⟩,⟨(R u109 Z2320 109),(R Z6648 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3245⟩,⟨⟨(R u12 Z567 12),(R (R Z4801 u8 8) u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1440,(R (R Z5800 u106 106) u126 126),Z1440,Z1440⟩,⟨(R u113 Z2519 113),(R Z6854 u99 99),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3547⟩,⟨⟨Z930,(R (R (R Z4888 u8 8) u72 72) u106 106),Z930,Z930⟩,⟨(R u93 Z1592 93),Z6148,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2743,(R Z7536 u99 99),Z2743,Z2743⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4246 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1142 u88 88),Z5313,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 Z2067 104),Z6494,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R u60 Z3006 60)⟩,⟨⟨(R u103 Z342 103),(R (R Z4668 u106 106) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1356,Z5532,Z1356,Z1356⟩,⟨(R u45 Z2338 45),Z6684,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3317⟩,⟨⟨Z696,(R (R Z4820 u8 8) u72 72),Z696,Z696⟩,⟨(R u93 Z1484 93),Z5988,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2553 113),Z7029,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3635⟩,⟨⟨Z972,Z5069,Z972,Z972⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6206 u44 44),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2786 u126 126),(R Z7629 u64 64),(R Z2786 u126 126),(R Z2786 u126 126)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4316,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1192,Z5353,Z1192,Z1192⟩,⟨(R Z2162 u44 44),(R Z6544 u44 44),(R Z2162 u44 44),(R Z2162 u44 44)⟩,(R Z3049 u124 124)⟩,⟨⟨Z466,(R (R Z4764 u8 8) u72 72),Z466,Z466⟩,⟨Z1394,Z5619,Z1394,Z1394⟩,⟨(R u109 Z2421 109),Z6750,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3359⟩,⟨⟨(R u80 Z813 80),(R (R Z4839 u8 8) u72 72),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1502 29),Z6030,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2602 113),(R Z7241 u44 44),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3733⟩,⟨⟨Z997,Z5139,Z997,Z997⟩,⟨(R Z1787 u39 39),(R Z6268 u44 44),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u103 Z2830 103),(R Z7726 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,(R (R Z4002 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4043 u8 8) u72 72) u126 126),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1035,Z5213,Z1035,Z1035⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6382,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2888 u88 88),(R Z7824 u44 44),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z244,Z4388,Z244,Z244⟩,⟨(R u24 (R Z1227 u8 8) 24),(R Z5429 u126 126),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6590 u99 99),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,(R Z3181 u64 64)⟩,⟨⟨Z550,(R (R Z4787 u8 8) u72 72),Z550,Z550⟩,⟨(R u12 Z1419 12),Z5721,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u113 Z2507 113),(R Z6811 u44 44),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3489⟩,⟨⟨Z906,(R (R Z4864 u8 8) u72 72),Z906,Z906⟩,⟨(R u29 Z1564 29),Z6094,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2677,Z7390,Z2677,Z2677⟩,Z3810⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4190,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R Z5266 u126 126),Z1095,Z1095⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z6424 u44 44),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,Z2965⟩,⟨⟨(R Z297 u72 72),(R Z4548 u126 126),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1330,(R Z5474 u106 106),Z1330,Z1330⟩,⟨(R u109 Z2324 109),Z6656,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3261⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R Z4806 u8 8) u72 72) u106 106),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R Z1460 u76 76),(R Z5812 u126 126),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u49 Z2524 49),(R Z6865 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3574⟩,⟨⟨Z934,(R (R Z4893 u8 8) u72 72),Z934,Z934⟩,⟨Z1606,Z6160,Z1606,Z1606⟩,⟨Z2754,(R Z7560 u64 64),Z2754,Z2754⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4257,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1146,Z5318,Z1146,Z1146⟩,⟨Z2083,(R Z6508 u44 44),Z2083,Z2083⟩,Z3018⟩,⟨⟨(R u103 Z346 103),(R (R Z4751 u8 8) u72 72),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1360,Z5555,Z1360,Z1360⟩,⟨(R (R Z2381 u106 106) u126 126),Z6696,(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩,Z3321⟩,⟨⟨(R u80 Z713 80),(R (R Z4825 u8 8) u72 72),(R u80 Z713 80),(R u80 Z713 80)⟩,⟨(R u93 Z1488 93),(R Z5996 u99 99),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2557 113),(R Z7106 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3644⟩,⟨⟨Z984,Z5078,Z984,Z984⟩,⟨Z1729,Z6218,Z1729,Z1729⟩,⟨Z2805,(R (R Z7698 u44 44) u99 99),Z2805,Z2805⟩,(R (R Z3979 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z4332,Z141,Z141⟩,⟨(R Z1197 u88 88),(R Z5361 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2214 u44 44),Z6552,(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u60 Z3056 60)⟩,⟨⟨Z478,(R (R Z4769 u8 8) u72 72),Z478,Z478⟩,⟨Z1401,(R Z5652 u126 126),Z1401,Z1401⟩,⟨Z2435,Z6759,Z2435,Z2435⟩,Z3378⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4844 u8 8) u72 72),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1506 29),Z6046,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2614 113),(R (R Z7277 u44 44) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3759⟩,⟨⟨(R u24 Z1001 24),(R Z5155 u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1818,Z6278,Z1818,Z1818⟩,⟨Z2840,(R (R Z7734 u44 44) u99 99),Z2840,Z2840⟩,(R (R Z4010 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4122,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1039,Z5225,Z1039,Z1039⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6390,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7831 u44 44) u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z269 u8 8),Z4426,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1286 93),Z5434,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2312 45),(R (R Z6600 u64 64) u99 99),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3228⟩,⟨⟨Z556,(R (R (R Z4792 u8 8) u72 72) u106 106),Z556,Z556⟩,⟨(R u60 (R u12 Z1423 12) 60),(R (R Z5736 u106 106) u126 126),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u113 Z2511 113),(R Z6832 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3498⟩,⟨⟨Z921,(R (R Z4870 u8 8) u72 72),Z921,Z921⟩,⟨(R u29 Z1568 29),Z6118,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2682 49),(R Z7494 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4204,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1108 24),(R Z5283 u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u103 Z2019 103),Z6432,(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R (R Z2996 u106 106) u124 124)⟩,⟨⟨Z314,(R Z4584 u126 126),Z314,Z314⟩,⟨Z1342,Z5495,Z1342,Z1342⟩,⟨Z2329,Z6664,Z2329,Z2329⟩,Z3300⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z4811 u8 8) u72 72) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5954,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u49 Z2529 49),Z6875,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3614⟩,⟨⟨Z958,(R (R (R Z4899 u8 8) u72 72) u126 126),Z958,Z958⟩,⟨(R u80 Z1648 80),Z6172,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2773,Z7582,Z2773,Z2773⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4273,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1154 24),(R Z5325 u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2128 109),Z6520,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3041⟩,⟨⟨(R u65 Z440 65),(R (R Z4755 u8 8) u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1370,(R Z5571 u106 106),Z1370,Z1370⟩,⟨(R u45 Z2394 45),(R Z6712 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3335⟩,⟨⟨(R Z747 u16 16),(R (R Z4829 u8 8) u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1492 93),Z6008,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2578 49),(R (R Z7157 u44 44) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3707⟩,⟨⟨Z989,Z5093,Z989,Z989⟩,⟨Z1737,Z6238,Z1737,Z1737⟩,⟨Z2817,(R Z7714 u44 44),Z2817,Z2817⟩,(R (R Z3984 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R Z4342 u106 106),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u24 Z1203 24),(R Z5380 u126 126),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2225,Z6560,Z2225,Z2225⟩,(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4773 u8 8) u72 72),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1406,(R Z5670 u126 126),Z1406,Z1406⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),Z6768,(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,Z3433⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4849 u8 8) u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1510 29),Z6058,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u60 Z2639 60),Z7309,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3763⟩,⟨⟨(R u24 Z1007 24),(R Z5163 u126 126),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1834,Z6288,Z1834,Z1834⟩,⟨(R u24 Z2853 24),(R Z7762 u64 64),(R u24 Z2853 24),(R u24 Z2853 24)⟩,(R (R (R Z4022 u8 8) u72 72) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4030 u8 8) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1019,Z5193,Z1019,Z1019⟩,⟨Z1859,Z6362,Z1859,Z1859⟩,⟨Z2871,(R (R (R Z7781 u44 44) u64 64) u99 99),Z2871,Z2871⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R Z4362 u126 126),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u24 Z1212 24),(R Z5406 u126 126),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2239 u99 99),(R (R Z6576 u44 44) u99 99),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z512,(R (R Z4779 u8 8) u72 72),Z512,Z512⟩,⟨Z1411,(R (R Z5691 u106 106) u126 126),Z1411,Z1411⟩,⟨(R u80 Z2480 80),(R Z6797 u99 99),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4855 u8 8) u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1532 93),(R Z6076 u44 44),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2661,(R Z7344 u99 99),Z2661,Z2661⟩,Z3774⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4152,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1065,Z5249,Z1065,Z1065⟩,⟨Z1943,Z6406,Z1943,Z1943⟩,⟨Z2942,(R Z7845 u64 64),Z2942,Z2942⟩⟩,⟨⟨Z290,Z4492,Z290,Z290⟩,⟨Z1304,Z5442,Z1304,Z1304⟩,⟨(R u109 Z2317 109),(R Z6638 u44 44),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z561 u76 76),(R (R Z4798 u8 8) u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1430 12),(R (R Z5772 u106 106) u126 126),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u113 Z2516 113),(R Z6851 u99 99),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3524⟩,⟨⟨Z926,(R (R (R Z4884 u8 8) u72 72) u106 106),Z926,Z926⟩,⟨(R u93 Z1583 93),(R Z6134 u99 99),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2731,Z7520,Z2731,Z2731⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4220,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1138,Z5298,Z1138,Z1138⟩,⟨(R u104 (R u103 Z2061 103) 104),Z6444,(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,(R u60 Z3002 60)⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z4618,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨Z1353,Z5528,Z1353,Z1353⟩,⟨(R u45 Z2335 45),Z6674,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3314 u126 126)⟩,⟨⟨(R Z693 u16 16),(R (R Z4816 u8 8) u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1473 29),Z5978,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2550 113),(R Z6882 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3620⟩,⟨⟨Z969,Z5061,Z969,Z969⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6194,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2783,(R (R Z7617 u44 44) u64 64),Z2783,Z2783⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4309,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1186,Z5342,Z1186,Z1186⟩,⟨(R Z2158 u44 44),(R Z6534 u99 99),(R Z2158 u44 44),(R Z2158 u44 44)⟩,(R Z3046 u124 124)⟩,⟨⟨Z455,(R (R (R Z4761 u8 8) u72 72) u106 106),Z455,Z455⟩,⟨Z1385,Z5588,Z1385,Z1385⟩,⟨(R u109 Z2411 109),(R Z6741 u44 44),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3352⟩,⟨⟨Z776,(R (R (R Z4836 u8 8) u72 72) u126 126),Z776,Z776⟩,⟨(R u93 Z1497 93),Z6022,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2589 49),(R Z7172 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3716⟩,⟨⟨(R u24 Z994 24),Z5129,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R Z1762 u106 106),(R Z6258 u99 99),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u103 Z2823 103),(R Z7722 u64 64),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R (R Z3994 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4036 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,(R Z5206 u126 126),Z1029,Z1029⟩,⟨Z1864,(R Z6376 u44 44),Z1864,Z1864⟩,⟨(R u104 Z2878 104),(R (R Z7795 u64 64) u99 99),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R u65 Z226 65),Z4370,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z5422,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6584 u99 99),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,Z3175⟩,⟨⟨(R u12 Z522 12),(R (R Z4784 u8 8) u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u12 Z1416 12),Z5716,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u49 Z2498 49),(R Z6805 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3463⟩,⟨⟨Z894,(R (R (R Z4861 u8 8) u72 72) u106 106),Z894,Z894⟩,⟨(R u29 Z1555 29),Z6084,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2673,(R (R Z7369 u64 64) u99 99),Z2673,Z2673⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4184 u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1082 93),Z5259,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u104 Z1966 104),(R Z6414 u99 99),(R u104 Z1966 104),(R u104 Z1966 104)⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z294 u72 72),Z4520,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1323,(R Z5457 u106 106),Z1323,Z1323⟩,⟨(R u109 Z2321 109),(R (R Z6651 u44 44) u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3258⟩,⟨⟨(R u12 Z568 12),(R (R Z4802 u8 8) u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1441,(R Z5801 u106 106),Z1441,Z1441⟩,⟨(R u113 Z2521 113),(R (R Z6855 u64 64) u99 99),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3564⟩,⟨⟨Z931,(R (R Z4889 u8 8) u72 72),Z931,Z931⟩,⟨(R u93 Z1593 93),Z6150,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2748,(R (R Z7551 u44 44) u64 64),Z2748,Z2748⟩,Z3860⟩⟩,⟨⟨⟨Z87,(R Z4248 u126 126),Z87,Z87⟩,⟨(R Z1143 u88 88),Z5314,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 Z2070 104),Z6496,(R u104 Z2070 104),(R u104 Z2070 104)⟩,(R u60 Z3008 60)⟩,⟨⟨Z343,(R Z4716 u126 126),Z343,Z343⟩,⟨Z1357,Z5533,Z1357,Z1357⟩,⟨(R u45 Z2339 45),(R Z6688 u64 64),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3318⟩,⟨⟨(R u80 Z708 80),(R (R Z4821 u8 8) u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1485 93),Z5990,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2554 113),(R Z7030 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3639⟩,⟨⟨Z979,Z5072,Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6208 u44 44),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2787,(R Z7631 u64 64),Z2787,Z2787⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4318,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1193,Z5354,Z1193,Z1193⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,(R Z3050 u124 124)⟩,⟨⟨(R u12 Z471 12),(R (R (R Z4766 u8 8) u72 72) u126 126),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1395,Z5621,Z1395,Z1395⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6751,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3372⟩,⟨⟨(R u80 Z819 80),(R (R Z4840 u8 8) u72 72),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1503 29),Z6034,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2603 113),(R Z7247 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3735⟩,⟨⟨Z998,(R Z5141 u106 106),Z998,Z998⟩,⟨(R Z1788 u39 39),Z6270,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u103 Z2832 103),Z7727,(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R (R Z4006 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4044 u8 8) u72 72) u126 126),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),(R Z5215 u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1905 109),Z6384,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2893,(R Z7825 u44 44),Z2893,Z2893⟩⟩,⟨⟨Z247,Z4407,Z247,Z247⟩,⟨Z1254,Z5430,Z1254,Z1254⟩,⟨(R u45 Z2297 45),(R Z6592 u99 99),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3182 u64 64)⟩,⟨⟨Z551,(R (R Z4788 u8 8) u72 72),Z551,Z551⟩,⟨(R u60 Z1420 60),(R Z5723 u126 126),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u113 Z2508 113),Z6812,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3491⟩,⟨⟨Z907,(R (R (R Z4866 u8 8) u72 72) u126 126),Z907,Z907⟩,⟨(R u29 Z1565 29),(R Z6100 u64 64),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2678 u124 124),(R Z7396 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3811⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4194,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1096 24),(R Z5278 u106 106),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u104 (R u103 Z2011 103) 104),Z6426,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,(R (R (R Z2993 u106 106) u124 124) u126 126)⟩,⟨⟨Z298,(R Z4564 u106 106),Z298,Z298⟩,⟨Z1333,Z5475,Z1333,Z1333⟩,⟨(R u109 Z2325 109),Z6658,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3263⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4807 u8 8) u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R (R Z1462 u76 76) u124 124),(R Z5816 u126 126),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u49 Z2525 49),(R (R Z6868 u44 44) u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3589⟩,⟨⟨Z936,(R (R Z4894 u8 8) u72 72),Z936,Z936⟩,⟨(R (R Z1629 u16 16) u64 64),Z6164,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2757,(R Z7563 u64 64),Z2757,Z2757⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4258,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1147 u88 88),(R Z5320 u106 106),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z2084 45),Z6510,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3025⟩,⟨⟨(R Z347 u72 72),(R (R Z4752 u8 8) u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1363,(R Z5557 u126 126),Z1363,Z1363⟩,⟨(R u45 Z2383 45),(R Z6700 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3325⟩,⟨⟨Z722,(R (R Z4826 u8 8) u72 72),Z722,Z722⟩,⟨(R u93 Z1489 93),(R Z6002 u44 44),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2558 113),(R Z7127 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3645⟩,⟨⟨Z985,Z5082,Z985,Z985⟩,⟨Z1730,Z6226,Z1730,Z1730⟩,⟨(R Z2808 u39 39),(R Z7702 u99 99),(R Z2808 u39 39),(R Z2808 u39 39)⟩,(R (R Z3980 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4333,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1198 u88 88),Z5362,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2218,Z6554,Z2218,Z2218⟩,(R u60 Z3061 60)⟩,⟨⟨Z491,(R (R Z4770 u8 8) u72 72),Z491,Z491⟩,⟨Z1402,Z5653,Z1402,Z1402⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),Z6760,(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,Z3382⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4845 u8 8) u72 72),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1507 29),Z6048,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2616 113),Z7280,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3760⟩,⟨⟨(R u24 Z1002 24),(R Z5158 u106 106),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1821,Z6280,Z1821,Z1821⟩,⟨Z2841,(R Z7748 u44 44),Z2841,Z2841⟩,(R (R Z4012 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4128,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),Z5226,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1917 109),Z6392,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2927 113),(R (R Z7832 u44 44) u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z270 u8 8),Z4428,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5436 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2313 109),(R Z6630 u44 44),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3229⟩,⟨⟨Z557,(R (R Z4793 u8 8) u72 72),Z557,Z557⟩,⟨Z1424,(R Z5737 u106 106),Z1424,Z1424⟩,⟨(R u113 Z2512 113),Z6833,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3500⟩,⟨⟨Z922,(R (R Z4872 u8 8) u72 72),Z922,Z922⟩,⟨(R u29 Z1569 29),Z6120,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2705,Z7495,Z2705,Z2705⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4206,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1111 24),Z5284,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6434,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,(R (R Z2997 u106 106) u126 126)⟩,⟨⟨Z317,Z4586,Z317,Z317⟩,⟨Z1344,Z5512,Z1344,Z1344⟩,⟨(R u45 Z2330 45),Z6666,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3310⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4812 u8 8) u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1468 29),Z5962,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2530 49),Z6876,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3615⟩,⟨⟨Z959,(R (R Z4900 u8 8) u72 72),Z959,Z959⟩,⟨(R u80 Z1651 80),Z6178,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2776,Z7585,Z2776,Z2776⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4274,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1155 24),Z5326,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z2133 u106 106),Z6524,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3042⟩,⟨⟨(R u65 Z441 65),(R (R Z4756 u8 8) u72 72),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1376,(R Z5582 u126 126),Z1376,Z1376⟩,⟨(R u45 Z2395 45),Z6726,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3337⟩,⟨⟨(R Z748 u16 16),(R (R (R Z4831 u8 8) u72 72) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1493 93),Z6010,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2579 49),Z7165,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩,⟨⟨(R u24 Z990 24),Z5104,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1754,Z6242,Z1754,Z1754⟩,⟨(R u103 Z2819 103),(R Z7715 u44 44),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R (R Z3986 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R Z4344 u106 106),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u24 Z1205 24),Z5381,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2231,Z6564,Z2231,Z2231⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4774 u8 8) u72 72),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1407,Z5671,Z1407,Z1407⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R Z6770 u99 99),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,Z3434⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4850 u8 8) u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1527 93),Z6062,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u60 Z2645 60),Z7318,(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3764⟩,⟨⟨(R u24 Z1008 24),Z5164,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u104 Z1855 104),(R Z6292 u64 64),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2861 u40 40) u64 64),(R (R Z7776 u44 44) u99 99),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩,(R (R (R Z4023 u8 8) u72 72) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28852 ok28852)
