import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s38167 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 101164599672846) (lf 57349)) (node (lf 237595) (lf 12886237248) (lf 237595) (lf 237595)) (node (lf 4362575925) (lf 7895990175650529263644) (lf 4362575925) (lf 4362575925)) (node (lf 1925351) (lf 7896107289032050409536) (lf 1925351) (lf 1925351))) (node (node (lf 13355901063) (lf 3342691) (lf 101166210285606) (lf 13355901063)) (node (lf 10847144907794593103878) (lf 83572547584016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125357547602052) (lf 7379508364282998194206) (lf 125357547602052) (lf 125357547602052)) (node (lf 132506789159081) (lf 828747553117241358) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 6346382602072256233604) (lf 1080943082922860560) (lf 118758262046756) (lf 6346382602072256233604)) (node (lf 90671650296583557193433100) (lf 9664299024) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 1958111) (lf 8265006128515753967656) (lf 1958111) (lf 1958111)) (node (lf 141303419347177) (lf 1071957876786708536) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 29139004497941) (lf 963877533244899358) (lf 1153051259327840312) (lf 29139004497941)) (node (lf 64324987412517) (lf 98966247473176) (lf 64324987412517) (lf 64324987412517)) (node (lf 123159866572952) (lf 131953073193006) (lf 123159866572952) (lf 123159866572952)) (node (lf 3350935) (lf 6789140484234552836104) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3506497) (lf 118756785651726) (lf 1204363)) (node (lf 990895282651873420) (lf 14362894422) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1564735) (lf 131951865233436) (lf 1564735) (lf 1564735)) (node (lf 7315693605) (lf 8855446071655795523656) (lf 7315693605) (lf 7315693605))) (node (node (lf 79791760605869320014209028) (lf 3375473) (lf 2097200) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 8264843985735028801552) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729259986953) (lf 7896071241543333707806) (lf 57729259986953) (lf 57729259986953)) (node (lf 59930564993069) (lf 1044920335634071572) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 9961448981879765196810) (lf 83567984271384) (lf 1044926379994775590) (lf 9961448981879765196810)) (node (lf 1062952877763625100) (lf 1080943082922934288) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16174882961) (lf 7379481350381815316524) (lf 16174882961) (lf 16174882961)) (node (lf 7852679221) (lf 127557845606504) (lf 7852679221) (lf 7852679221))) (node (node (lf 702645114753925252) (lf 92369916100648) (lf 1153051260267364422) (lf 702645114753925252)) (node (lf 134702591025317) (lf 7896071238244798824472) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728667) (lf 1080959575597416494) (lf 1728667) (lf 1728667)) (node (lf 3211535) (lf 972878683709046792) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3457353) (lf 90169885884436) (lf 4630814725)) (node (lf 417827) (lf 963875879145439267) (lf 417827) (lf 417827)) (node (lf 1441187619047702576) (lf 1080949679992766492) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7986815079) (lf 828747552714588168) (lf 7986815079) (lf 7986815079))) (node (node (lf 7379382255801213173892) (lf 3408255) (lf 135253084520516) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 7084306408210998558736) (lf 101716168335525) (lf 101716168335525)) (node (lf 128106595147913) (lf 6420241649148895789096) (lf 128106595147913) (lf 128106595147913)) (node (lf 7584211051) (lf 15838961772) (lf 7584211051) (lf 7584211051))) (node (node (lf 11745222791) (lf 10940022812) (lf 140751985229862) (lf 11745222791)) (node (lf 26941189365801) (lf 86871619387416) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 11543347244) (lf 1761367) (lf 1761367)) (node (lf 7986913385) (lf 6124958618387998687240) (lf 7986913385) (lf 7986913385))) (node (node (lf 118207768879239) (lf 94568939356204) (lf 118207768879239) (lf 118207768879239)) (node (lf 3825639449) (lf 6641539521041959993372) (lf 3825639449) (lf 3825639449)) (node (lf 6510338079) (lf 900818887158333492) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 9003083039456151584776) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 14496743446) (lf 2617319431)) (node (lf 125905692598437) (lf 117660831105100) (lf 125905692598437) (lf 125905692598437)) (node (lf 1663171) (lf 7084324430306089467934) (lf 1663171) (lf 1663171)) (node (lf 16577781959) (lf 828747552983023628) (lf 16577781959) (lf 16577781959))) (node (node (lf 42332338626565) (lf 783705504496336912) (lf 17181769832) (lf 42332338626565)) (node (lf 3154485291) (lf 95667175669776) (lf 3154485291) (lf 3154485291)) (node (lf 1663115) (lf 8855220874082240544808) (lf 1663115) (lf 1663115)) (node (lf 1974385) (lf 882796796832153638) (lf 1974385) (lf 1974385))) (node (node (lf 79724123619464) (lf 1080971123422527516) (lf 140750776483888) (lf 79724123619464)) (node (lf 35737416572945) (lf 6641602569237720039448) (lf 35737416572945) (lf 35737416572945)) (node (lf 135804116164759) (lf 1008900880974118956) (lf 135804116164759) (lf 135804116164759)) (node (lf 210014640652382) (lf 7305586267904576503816) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1261038683667202056) (lf 900815587818102830) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 499755) (lf 8855193845887406506012) (lf 499755) (lf 499755)) (node (lf 23623114844) (lf 13422395464) (lf 23623114844) (lf 23623114844)) (node (lf 3309861) (lf 972867688861040652) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548871) (lf 3195187) (lf 127552879132686) (lf 548871)) (node (lf 1302683) (lf 13423108168) (lf 1302683) (lf 1302683)) (node (lf 4094074909) (lf 7379508363183486566428) (lf 4094074909) (lf 4094074909)) (node (lf 1990891) (lf 963875879145537600) (lf 1990891) (lf 1990891))) (node (node (lf 13745036271623) (lf 3342697) (lf 130853024677926) (lf 13745036271623)) (node (lf 783718705347707014) (lf 684626313834856464) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12027736542807803314182) (lf 8264952079822667284510) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1049465172316979368) (lf 1044920335231418382) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 774704907278172292) (lf 734173610880778264) (lf 1153022670682914852) (lf 774704907278172292)) (node (lf 90673421238059478307602444) (lf 131951059927056) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13624729743) (lf 8265042157312772997160) (lf 13624729743) (lf 13624729743)) (node (lf 1153054011731837160) (lf 1044942876092203076) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 46732801187861) (lf 1080950779504255006) (lf 1044953873959944260) (lf 46732801187861)) (node (lf 64324987297813) (lf 7896017195049270280216) (lf 64324987297813) (lf 64324987297813)) (node (lf 778323) (lf 7896071250339426730030) (lf 778323) (lf 778323)) (node (lf 3514795) (lf 1153011673687425032) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 3195205) (lf 140747018207246) (lf 1597587)) (node (lf 10551960965571011592206) (lf 15033983072) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4228243487) (lf 8265006121918684200988) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 1008923970718318668) (lf 15906709733) (lf 15906709733))) (node (node (lf 92919001325703) (lf 3506545) (lf 127555697705016) (lf 92919001325703)) (node (lf 31339370061861) (lf 6420178585559972954128) (lf 31339370061861) (lf 31339370061861)) (node (lf 12101532526851584983048) (lf 7896107270340352737310) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 59930162339885) (lf 85222217875478) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 9731956875) (lf 963877532842246168) (lf 7305793449980110340134) (lf 9731956875)) (node (lf 61027123601455) (lf 5829873772398985314328) (lf 61027123601455) (lf 61027123601455)) (node (lf 5839167571) (lf 8264925065921484406828) (lf 5839167571) (lf 5839167571)) (node (lf 16443547829) (lf 1099005862830047336) (lf 16443547829) (lf 16443547829))) (node (node (lf 810733705035423876) (lf 783720904101576748) (lf 140753059381352) (lf 810733705035423876)) (node (lf 6936804533563976614036) (lf 8855337958876459368472) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510321749) (lf 105565196386356) (lf 6510321749) (lf 6510321749)) (node (lf 3408145) (lf 972886380290555912) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11074084997) (lf 3440973) (lf 108861583835156) (lf 11074084997)) (node (lf 1466531) (lf 1080969474624847936) (lf 1466531) (lf 1466531)) (node (lf 106115624304824) (lf 6346436652957855711262) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449927751) (lf 1044920334828765192) (lf 7449927751) (lf 7449927751))) (node (node (lf 7379454317793767399556) (lf 3539327) (lf 135253218738246) (lf 7379454317793767399556)) (node (lf 128105521160359) (lf 8264898028930557345808) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 7379472340983537303592) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584210991) (lf 90170355744804) (lf 7584210991) (lf 7584210991))) (node (node (lf 9346855575561) (lf 878307490923020316) (lf 882806686598234160) (lf 9346855575561)) (node (lf 35737416622121) (lf 7895918115857467949080) (lf 35737416622121) (lf 35737416622121)) (node (lf 12618104422856248672278) (lf 131952938975276) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 206716105818168) (lf 8559928836122088685576) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 7895918115861830975622) (lf 1008900885470511148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825541145) (lf 711654508132024348) (lf 3825541145) (lf 3825541145)) (node (lf 15101321431) (lf 963869282075770932) (lf 15101321431) (lf 15101321431)) (node (lf 3490077) (lf 91268860657676) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 140751985098774) (lf 4764852231)) (node (lf 125906229502117) (lf 117653516222531) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505183301) (lf 8855211861385427648542) (lf 55530505183301) (lf 55530505183301)) (node (lf 1908841) (lf 1044920335097200652) (lf 1908841) (lf 1908841))) (node (node (lf 24740957888517) (lf 13087408144) (lf 135255903092846) (lf 24740957888517)) (node (lf 15772000427) (lf 783705505637187600) (lf 15772000427) (lf 15772000427)) (node (lf 59929625468941) (lf 8264952085320225423400) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722695729) (lf 1062940781927301158) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013707411) (lf 10603749406) (lf 134154915053616) (lf 12013707411)) (node (lf 91880723694654925561987088) (lf 7895981166252251250712) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9076798002144061571222) (lf 98967723868206) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248952545) (lf 101164197019656) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715094462601) (lf 963865983540641827) (lf 101715094462601) (lf 101715094462601)) (node (lf 11584834534455200006170) (lf 7084324429206577840156) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17248821469) (lf 131954818023496) (lf 17248821469) (lf 17248821469)) (node (lf 3227943) (lf 1044912086343614476) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3359035) (lf 17181032462) (lf 1138821)) (node (lf 10478020865789331144716) (lf 1335372) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559197) (lf 8264952078723155656732) (lf 12953559197) (lf 12953559197)) (node (lf 1990819) (lf 1008911876090396736) (lf 1990819) (lf 1990819))) (node (node (lf 22541666230281) (lf 3309933) (lf 12348489776) (lf 22541666230281)) (node (lf 1035923583015338118) (lf 6346382602065745772560) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 127008023060679) (lf 10603823134) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 698140415546802196) (lf 7449976939) (lf 7449976939))) (node (node (lf 25839664226315) (lf 783709901133471768) (lf 8781541981979301953572) (lf 25839664226315)) (node (lf 130304812884133) (lf 8265006115321614434320) (lf 130304812884133) (lf 130304812884133)) (node (lf 1071978770662473870) (lf 963862685006069800) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 16577896691) (lf 1107993270875504708) (lf 16577896691) (lf 16577896691))) (node (node (lf 86321931657363) (lf 783718697226534947) (lf 1153052359644790852) (lf 86321931657363)) (node (lf 93091568025198314593222676) (lf 109961363914776) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1827037) (lf 8265042160611307880494) (lf 1827037) (lf 1827037)) (node (lf 3227913) (lf 972868788104249352) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3162439) (lf 972886380693209102) (lf 1409359877)) (node (lf 855771350710796430) (lf 16107724912) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575583) (lf 8265042150715703230492) (lf 12953575583) (lf 12953575583)) (node (lf 16443613413) (lf 8855446079352376918102) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001325701) (lf 3424633) (lf 135252279214136) (lf 92919001325701)) (node (lf 57728185999397) (lf 7379409277394614468624) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502125765) (lf 963857187447865374) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507057873069) (lf 11007123492) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 96217938927759) (lf 878288799225069596) (lf 9076680881059448520742) (lf 96217938927759)) (node (lf 96218744414351) (lf 7379400274593406222360) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 7379508371979579588652) (lf 14430134419) (lf 14430134419)) (node (lf 974951) (lf 1099009161364930670) (lf 974951) (lf 974951))) (node (node (lf 47830836387863) (lf 810742501865848876) (lf 140753998905462) (lf 47830836387863)) (node (lf 9002857884217955877012) (lf 1080947480969445400) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6241820701) (lf 117659824472116) (lf 6241820701) (lf 6241820701)) (node (lf 3277077) (lf 9076689871766028861448) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3391829) (lf 17181081620) (lf 13221601413)) (node (lf 55528894341157) (lf 109956800512067) (lf 55528894341157) (lf 55528894341157)) (node (lf 140750441922744) (lf 7379454321087469649950) (lf 140750441922744) (lf 140750441922744)) (node (lf 6912794663) (lf 140747891343368) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476770955) (lf 702640711203520528) (lf 15973679214) (lf 11476770955)) (node (lf 128104447385737) (lf 94567664025616) (lf 128104447385737) (lf 128104447385737)) (node (lf 14564270217) (lf 8855211866882985787432) (lf 14564270217) (lf 14564270217)) (node (lf 16175194347) (lf 118758262923300) (lf 16175194347) (lf 16175194347))) (node (node (lf 1224988445433233416) (lf 85767007789084) (lf 1098979471933243440) (lf 1224988445433233416)) (node (lf 62126769446959) (lf 6641584554839210524696) (lf 62126769446959) (lf 62126769446959)) (node (lf 119311441748119) (lf 8265006130714777223212) (lf 119311441748119) (lf 119311441748119)) (node (lf 17248985309) (lf 81372987424776) (lf 17248985309) (lf 17248985309))) (node (node (lf 1253401) (lf 11677319203) (lf 1253401) (lf 1253401)) (node (lf 106115288604825) (lf 6346436651858344083484) (lf 106115288604825) (lf 106115288604825)) (node (lf 14967038111) (lf 1080962874132299828) (lf 14967038111) (lf 14967038111)) (node (lf 3440927) (lf 108861046964236) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 107763145932836) (lf 9597689991)) (node (lf 8412490009117514285188) (lf 1080981565829988419) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 46734412128261) (lf 7379481342685233922078) (lf 46734412128261) (lf 46734412128261)) (node (lf 7584161833) (lf 1107970729880502284) (lf 7584161833) (lf 7584161833))) (node (node (lf 81000834017446539126980612) (lf 900827137522073616) (lf 17181884534) (lf 81000834017446539126980612)) (node (lf 8633859947400709554314) (lf 7084360451406527102992) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12249124504285601153036) (lf 11274911784) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662138928) (lf 108862053597232) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 14161436819) (lf 86866519416862) (lf 140753058463792) (lf 14161436819)) (node (lf 1466419) (lf 95667712540696) (lf 1466419) (lf 1466419)) (node (lf 123709622509769) (lf 7896017207143898185774) (lf 123709622509769) (lf 123709622509769)) (node (lf 3162371) (lf 127552476479496) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 1080959575597105187) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548443) (lf 8264916049926136627228) (lf 1548443) (lf 1548443)) (node (lf 876645) (lf 16107044940) (lf 876645) (lf 876645)) (node (lf 3244331) (lf 140751985016844) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3375425) (lf 7305658328797149446158) (lf 1138823)) (node (lf 85837127663780156267462668) (lf 1597524) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548469) (lf 10469605404) (lf 1548469) (lf 1548469)) (node (lf 7852597349) (lf 963880277192048712) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760533807327459983364) (lf 3244399) (lf 15570108464) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 7084252365015470014480) (lf 22542605918217) (lf 22542605918217)) (node (lf 8486466154191170060422) (lf 131951999451166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 828747553519894548) (lf 15906726059) (lf 15906726059))) (node (node (lf 25840603750411) (lf 10201096216) (lf 140751985213476) (lf 25840603750411)) (node (lf 1062952877763674276) (lf 8265042144118633463824) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1974497) (lf 8855446054063609479208) (lf 1974497) (lf 1974497)) (node (lf 16577880243) (lf 1062958374113345606) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516339658901) (lf 11275624488) (lf 1098997069622706246) (lf 99516339658901)) (node (lf 99517816152213) (lf 131951596797976) (lf 99517816152213) (lf 99517816152213)) (node (lf 1827027) (lf 1008901980485681198) (lf 1827027) (lf 1827027)) (node (lf 3178765) (lf 118756382998536) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 1071975468100337678) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 105564055633984) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356228145) (lf 1008892084881031196) (lf 35738356228145) (lf 35738356228145)) (node (lf 16443547813) (lf 10402988040) (lf 16443547813) (lf 16443547813))) (node (node (lf 110511187435657) (lf 3219847) (lf 127556503011396) (lf 110511187435657)) (node (lf 57727649128457) (lf 6346436645261274316816) (lf 57727649128457) (lf 57727649128457)) (node (lf 15638012103) (lf 1008893184392724510) (lf 15638012103) (lf 15638012103)) (node (lf 16175177901) (lf 13154607172) (lf 16175177901) (lf 16175177901))) (node (node (lf 10671480971) (lf 878296495806578716) (lf 8781541983078813581350) (lf 10671480971)) (node (lf 1071961176664260774) (lf 8264843990133075312664) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12544200348022960848916) (lf 8264952087519248678956) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577872086) (lf 8707493781512778776584) (lf 16577872086) (lf 16577872086))) (node (node (lf 87421443301523) (lf 13087637548) (lf 87421443301523) (lf 87421443301523)) (node (lf 35737953542169) (lf 8855401009271242670104) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810589) (lf 864790089602433076) (lf 1810589) (lf 1810589)) (node (lf 3408153) (lf 1071975467697684488) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7231862348606289805445) (lf 3539285) (lf 1153030366190682132) (lf 7231862348606289805445)) (node (lf 88255274414891845003001860) (lf 1080973874818842696) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 614467) (lf 8855193846986918133790) (lf 614467) (lf 614467)) (node (lf 15638257831) (lf 10403020812) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155085) (lf 878294295977984016) (lf 129757942218856) (lf 1155085)) (node (lf 1044928033423917192) (lf 774698306382430224) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1663051) (lf 783718699239850024) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1107975678689460260) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724190736521) (lf 963856087936163868) (lf 1062957271447273520) (lf 79724190736521)) (node (lf 62125695672361) (lf 7895963151853741735960) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 94563637755948) (lf 119311441649815) (lf 119311441649815)) (node (lf 140753864851644) (lf 8707529810309797806088) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 31337759285257) (lf 864786790262095907) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716906541208) (lf 7379454319987958022172) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520556818524) (lf 12885590080) (lf 193520556818524) (lf 193520556818524)) (node (lf 3178789) (lf 134149814779916) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 134151425392676) (lf 10134610055)) (node (lf 10846892702916925472774) (lf 5756068777307456864272) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 125357748953282) (lf 8264925058224903012382) (lf 125357748953282) (lf 125357748953282)) (node (lf 132506789404841) (lf 10403037198) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 86321394720901) (lf 79170474893328) (lf 7305658340891777351716) (lf 86321394720901)) (node (lf 26941055082509) (lf 8264952072126085890064) (lf 26941055082509) (lf 26941055082509)) (node (lf 1663119) (lf 131952670539816) (lf 1663119) (lf 1663119)) (node (lf 16175194349) (lf 130852286480432) (lf 16175194349) (lf 16175194349))) (node (node (lf 46730922074131) (lf 107212987596830) (lf 972886383511781432) (lf 46730922074131)) (node (lf 16308920467) (lf 783709903683698712) (lf 16308920467) (lf 16308920467)) (node (lf 123159866687688) (lf 11677564974) (lf 123159866687688) (lf 123159866687688)) (node (lf 3227907) (lf 135249057988616) (lf 3227907) (lf 3227907))) (node (node (lf 972861642219094152) (lf 13087703092) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1466539) (lf 7084333436405832597532) (lf 1466539) (lf 1466539)) (node (lf 1925349) (lf 123159664394326) (lf 1925349) (lf 1925349)) (node (lf 3457325) (lf 7305586271203111387150) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 90117) (lf 3211569) (lf 107761669537806) (lf 90117)) (node (lf 253979) (lf 12885450816) (lf 253979) (lf 253979)) (node (lf 4362575917) (lf 8264925057125391384604) (lf 4362575917) (lf 4362575917)) (node (lf 1990887) (lf 8265042170506912530496) (lf 1990887) (lf 1990887))) (node (node (lf 13356032135) (lf 3178857) (lf 107763280150566) (lf 13356032135)) (node (lf 96218610196615) (lf 7084234350616960499728) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 810734799445983262) (lf 1630279) (lf 1630279)) (node (lf 1080992019110461640) (lf 882790748645785614) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 702640716170477700) (lf 1080971122617221136) (lf 1044925280483147812) (lf 702640716170477700)) (node (lf 90673421184014633310388236) (lf 9664364560) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1826959) (lf 8855301938875533361192) (lf 1826959) (lf 1826959)) (node (lf 16175177961) (lf 140749837656120) (lf 16175177961) (lf 16175177961))) (node (node (lf 46731190542357) (lf 1008895937332641822) (lf 1153052358839484472) (lf 46731190542357)) (node (lf 31339638464533) (lf 7084360455804573614104) (lf 31339638464533) (lf 31339638464533)) (node (lf 778333) (lf 7379562416274619760686) (lf 778333) (lf 778333)) (node (lf 3449251) (lf 7305649318299359805448) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335435) (lf 3522881) (lf 1044913185855242254) (lf 1335435)) (node (lf 8117414155484147122316) (lf 15033172003) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 864776895462899740) (lf 4362592303) (lf 4362592303)) (node (lf 7852564549) (lf 117653516222540) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432583) (lf 3408241) (lf 107764488110136) (lf 84122371432583)) (node (lf 31338833174537) (lf 8855139796094808195088) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 8265006123018195828766) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129722662989) (lf 1062934734143586324) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 9961448981879765196806) (lf 83567984533528) (lf 140748628820006) (lf 9961448981879765196806)) (node (lf 1433647) (lf 1008885487811330064) (lf 1433647) (lf 1433647)) (node (lf 16175079569) (lf 783720898263105580) (lf 16175079569) (lf 16175079569)) (node (lf 7852564533) (lf 130856380489838) (lf 7852564533) (lf 7852564533))) (node (node (lf 810733705035423890) (lf 1080956280485314600) (lf 1153052359779008582) (lf 810733705035423890)) (node (lf 134702591025301) (lf 8265006119719660945432) (lf 134702591025301) (lf 134702591025301)) (node (lf 1663131) (lf 8265105211006091182126) (lf 1663131) (lf 1663131)) (node (lf 3244303) (lf 1153022668803866632) (lf 3244303) (lf 3244303)))) (node (node (node (lf 78582687194285503361908741) (lf 3490121) (lf 91269397528596) (lf 78582687194285503361908741)) (node (lf 1351843) (lf 963877535526600768) (lf 1351843) (lf 1351843)) (node (lf 1441187619047669808) (lf 8265105201110486532124) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047274567) (lf 882790748243132424) (lf 7047274567) (lf 7047274567))) (node (node (lf 7379454313395251101828) (lf 3441023) (lf 17181474884) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 7379454313390888255504) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564270277) (lf 6641602578033813061672) (lf 14564270277) (lf 14564270277)) (node (lf 62129856929839) (lf 15973179502) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 11745353871) (lf 10469531676) (lf 1153049059096592422) (lf 11745353871)) (node (lf 35737416622125) (lf 7084261376612771282968) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426780905495) (lf 11543412780) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913337) (lf 639585917098639368) (lf 7986913337) (lf 7986913337))) (node (node (lf 118208171532435) (lf 107213927055404) (lf 118208171532435) (lf 118208171532435)) (node (lf 35737953443865) (lf 86871887822876) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 8265042163909842763828) (lf 778327) (lf 778327)) (node (lf 3391773) (lf 78074720927756) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 135249997512726) (lf 4764803079)) (node (lf 99517145063557) (lf 123156241842252) (lf 99517145063557) (lf 99517145063557)) (node (lf 1728707) (lf 774706002426953758) (lf 1728707) (lf 1728707)) (node (lf 16577781927) (lf 882790748511567884) (lf 16577781927) (lf 16577781927))) (node (node (lf 24740957921293) (lf 878297594512916496) (lf 134156257230956) (lf 24740957921293)) (node (lf 90068884478223274941366282) (lf 7084333429808762830864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551710789) (lf 98967321215016) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129856946281) (lf 891803996086911014) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 783715955963707422) (lf 127557845188656) (lf 1543675923)) (node (lf 62126769446953) (lf 94568200896536) (lf 62126769446953) (lf 62126769446953)) (node (lf 135804116066455) (lf 1080958476085788716) (lf 135804116066455) (lf 135804116066455)) (node (lf 210014640652350) (lf 90169080578056) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84122774184073) (lf 900827139535339566) (lf 84122774184073) (lf 84122774184073)) (node (lf 516147) (lf 6420241642551826022428) (lf 516147) (lf 516147)) (node (lf 15101321433) (lf 13422461000) (lf 15101321433) (lf 15101321433)) (node (lf 3326245) (lf 747674507178983436) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548875) (lf 3391797) (lf 129751902421006) (lf 548875)) (node (lf 1269907) (lf 13422362691) (lf 1269907) (lf 1269907)) (node (lf 4094009373) (lf 810733699934355484) (lf 4094009373) (lf 4094009373)) (node (lf 1925315) (lf 1008911876090331200) (lf 1925315) (lf 1925315))) (node (node (lf 13745036271621) (lf 3178861) (lf 134151559610406) (lf 13745036271621)) (node (lf 1035923583082487970) (lf 8855121781696298680336) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 98531217821732469624815622) (lf 8855247890182446678046) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110232232) (lf 1062934733740933134) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 774704907479523460) (lf 878288798956634136) (lf 1153029267752779812) (lf 774704907479523460)) (node (lf 95119232770189) (lf 7379562399781945344016) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040681615) (lf 92364614500392) (lf 16040681615) (lf 16040681615)) (node (lf 1990771) (lf 1062957274601717828) (lf 1990771) (lf 1990771))) (node (node (lf 46732801122309) (lf 1080971123556745246) (lf 140751985475652) (lf 46732801122309)) (node (lf 93089501971846011145191444) (lf 8264952076524132401176) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 778315) (lf 8265006131814288850990) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 747672308155727880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3227973) (lf 972878684111699982) (lf 7158066364012550996100)) (node (lf 10551960982613777399830) (lf 16107044899) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516143) (lf 8855301932278463594524) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 1080981565829988428) (lf 16443580645) (lf 16443580645))) (node (node (lf 110511187370119) (lf 3539313) (lf 129754720993336) (lf 110511187370119)) (node (lf 26940786647049) (lf 6641539514444890226704) (lf 26940786647049) (lf 26940786647049)) (node (lf 1477237857281687560) (lf 8265042151815214858270) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13429734148749317144620) (lf 882790749182656534) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 87420906365063) (lf 1080947480969371672) (lf 972885282792177702) (lf 87420906365063)) (node (lf 61026184060943) (lf 6346382606463792283672) (lf 61026184060943) (lf 61026184060943)) (node (lf 7718215763) (lf 8855220876281263800364) (lf 7718215763) (lf 7718215763)) (node (lf 134706416615604) (lf 1108013062084804712) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 1237015) (lf 783720897659125804) (lf 140753327816812) (lf 1237015)) (node (lf 9002857885867424759972) (lf 83568521478168) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510321741) (lf 109963242962996) (lf 6510321741) (lf 6510321741)) (node (lf 3457297) (lf 8707754990291166740488) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3457357) (lf 14496727060) (lf 13221568645)) (node (lf 1351717) (lf 1080969471201927232) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 6420223629252828135454) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449927719) (lf 1062934733338279944) (lf 7449927719) (lf 7449927719))) (node (node (lf 1138699) (lf 107214463729699) (lf 17181491270) (lf 1138699)) (node (lf 128104447402121) (lf 8855193839290336739344) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 774711499985092648) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449960495) (lf 828752501791981604) (lf 7449960495) (lf 7449960495))) (node (node (lf 26939175854093) (lf 900805692213452828) (lf 118759604289584) (lf 26939175854093)) (node (lf 26941189333009) (lf 8264852997332330070040) (lf 26941189333009) (lf 26941189333009)) (node (lf 103367511432038389123694614) (lf 864785691555921964) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 206716105719864) (lf 8707502788712033533960) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 963857191877664914) (lf 1080958479508570156) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 106115288703145) (lf 711654508668895260) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843423) (lf 1008905279020564532) (lf 1843423) (lf 1843423)) (node (lf 3522845) (lf 9395634188) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617434119) (lf 3318163) (lf 91270471270436) (lf 2617434119)) (node (lf 125905692565637) (lf 123156241842260) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336097181701) (lf 6641611579735509680158) (lf 42336097181701) (lf 42336097181701)) (node (lf 7584161895) (lf 1062934733606715404) (lf 7584161895) (lf 7584161895))) (node (node (lf 42333143932933) (lf 864770297587589136) (lf 17181818990) (lf 42333143932933)) (node (lf 11745452171) (lf 8264925050528321617936) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601153092) (lf 8855247895680004816936) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1657386792662171752) (lf 1071947981182058534) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161191059) (lf 13087522846) (lf 135254426697776) (lf 14161191059)) (node (lf 91882494649641645491191848) (lf 8264916047727113371672) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 9076770979996205891734) (lf 7084360467899201519662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248952513) (lf 107761266884616) (lf 17248952513) (lf 17248952513))) (node (node (lf 119307280507017) (lf 963877534318641198) (lf 119307280507017) (lf 119307280507017)) (node (lf 1564861) (lf 7379472334386467536924) (lf 1564861) (lf 1564861)) (node (lf 17248821465) (lf 688204) (lf 17248821465) (lf 17248821465)) (node (lf 3309863) (lf 1107962482066325516) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 7305649321597894688782) (lf 1204357)) (node (lf 10478164980977407000588) (lf 622659) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581245) (lf 8855247889082935050268) (lf 1581245) (lf 1581245)) (node (lf 8929278100447367282850) (lf 1080969471202066496) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 40133852274697) (lf 3342701) (lf 13153894448) (lf 40133852274697)) (node (lf 1384489) (lf 6420169578360718196752) (lf 1384489) (lf 1384489)) (node (lf 118210990497927) (lf 10603888670) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960491) (lf 738675560972320788) (lf 7449960491) (lf 7449960491))) (node (node (lf 17043571204103) (lf 783715955561054232) (lf 9002902910864219226148) (lf 17043571204103)) (node (lf 130303739076749) (lf 8855301925681393827856) (lf 130303739076749) (lf 130303739076749)) (node (lf 1843401) (lf 1008898681950863400) (lf 1843401) (lf 1843401)) (node (lf 16443662547) (lf 140750642962500) (lf 16443662547) (lf 16443662547))) (node (node (lf 99516071190675) (lf 783718705078321192) (lf 1044953874094161990) (lf 99516071190675)) (node (lf 101716973740197) (lf 10201169944) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810643) (lf 8855337970971087274030) (lf 1810643) (lf 1810643)) (node (lf 3260681) (lf 9002758780282980319240) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483101701) (lf 3211591) (lf 8707754993589701623822) (lf 2483101701)) (node (lf 999886538786652302) (lf 900825489529700416) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 8855337961075482624028) (lf 12819226783) (lf 12819226783)) (node (lf 15906676933) (lf 698134917183275016) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187370117) (lf 3449251) (lf 17181376568) (lf 110511187370117)) (node (lf 57727112224777) (lf 711647911062257680) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 1008893184392658974) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906726061) (lf 11141341222) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671497359) (lf 756694358065217564) (lf 1153029267886997542) (lf 10671497359)) (node (lf 105015105872015) (lf 702645109854011416) (lf 105015105872015) (lf 105015105872015)) (node (lf 1089988771729391762) (lf 810742496027377708) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 974935) (lf 140753461534830) (lf 974935) (lf 974935))) (node (node (lf 47830836371475) (lf 810742495423397932) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857885867424645268) (lf 963853888913047576) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241755165) (lf 123157382692916) (lf 6241755165) (lf 6241755165)) (node (lf 3211543) (lf 1153030365385375752) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074183301) (lf 3424597) (lf 828743699055116308) (lf 11074183301)) (node (lf 88253503491431971867082756) (lf 109964249694280) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 140750441906360) (lf 756691603917439006) (lf 140750441906360) (lf 140750441906360)) (node (lf 16040927463) (lf 698136016963354636) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624254603) (lf 878287698908119056) (lf 16376332404) (lf 13624254603)) (node (lf 128105521160329) (lf 7084324422609508073488) (lf 128105521160329) (lf 128105521160329)) (node (lf 15638012041) (lf 95668786282536) (lf 15638012041) (lf 15638012041)) (node (lf 132507192090799) (lf 1044925283906158628) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1225005488064806924) (lf 107212853313564) (lf 140749836845104) (lf 1225005488064806924)) (node (lf 62125695688721) (lf 92369177608216) (lf 62125695688721) (lf 62125695688721)) (node (lf 122610110881991) (lf 8855301941074556616748) (lf 122610110881991) (lf 122610110881991)) (node (lf 17248919773) (lf 6051198663690790535176) (lf 17248919773) (lf 17248919773))) (node (node (lf 13745439023113) (lf 11678277678) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845361676440) (lf 6420223628153316507676) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1826975) (lf 8855401024664405458996) (lf 1826975) (lf 1826975)) (node (lf 3473695) (lf 14496661516) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 14496858148) (lf 10134560903)) (node (lf 8412526037914533249156) (lf 1080981571400237142) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 783713201681711134) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129453998121) (lf 140747891376140) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 86321394720907) (lf 79169937760272) (lf 747687701318516772) (lf 86321394720907)) (node (lf 1417261) (lf 7379508356586416799760) (lf 1417261) (lf 1417261)) (node (lf 12249124504285601103884) (lf 11274977320) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1657386792527921200) (lf 14496784432) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 7748434236364146507923) (lf 107212987531294) (lf 140753461166128) (lf 7748434236364146507923)) (node (lf 11289920812058490978322) (lf 7084333434206809341976) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 123709622509721) (lf 8264952088618760306734) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 129751499767816) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007061) (lf 1080959579020197934) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564851) (lf 8855211860285916020764) (lf 1564851) (lf 1564851)) (node (lf 843811) (lf 14362001492) (lf 843811) (lf 843811)) (node (lf 3375405) (lf 1153052355886694412) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204359) (lf 3408193) (lf 972868788506902542) (lf 1204359)) (node (lf 846763051944411276) (lf 14362001443) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992669) (lf 10469670940) (lf 12684992669) (lf 12684992669)) (node (lf 7047258181) (lf 1008916274136842312) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605864921497911300) (lf 3285391) (lf 15838576688) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 7379400270195359711248) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 7379562407478526738462) (lf 1646665) (lf 1646665)) (node (lf 1071986469458493610) (lf 882790749048438804) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 25840603750407) (lf 864780748853870616) (lf 1153049058962374692) (lf 25840603750407)) (node (lf 1062944631225090188) (lf 8855337954478412857360) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1843345) (lf 6641611587432091074604) (lf 1843345) (lf 1843345)) (node (lf 16309182643) (lf 1071965573368102982) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516071190661) (lf 13087604776) (lf 1108004268877463622) (lf 99516071190661)) (node (lf 134702322573477) (lf 7379562404179991855128) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827019) (lf 1080959575597350958) (lf 1827019) (lf 1827019)) (node (lf 3195149) (lf 1044909887320358920) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 140751985033230) (lf 4630618117)) (node (lf 303139) (lf 105558753935395) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 1080949679992700956) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 738675560167014408) (lf 15369543845) (lf 15369543845))) (node (node (lf 110512261177481) (lf 3416479) (lf 129755526299716) (lf 110512261177481)) (node (lf 57728185999369) (lf 6420223621556246741008) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512009) (lf 1080950779504394270) (lf 13490512009) (lf 13490512009)) (node (lf 15906676909) (lf 13288824902) (lf 15906676909) (lf 15906676909))) (node (node (lf 11745222795) (lf 783715955829489692) (lf 1153030367398641702) (lf 11745222795)) (node (lf 1071952929991475342) (lf 8855139800492854706200) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12544308438262509879316) (lf 8855247897879028072492) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 135805928259798) (lf 5460875831733246869512) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118207768879251) (lf 864785697394393132) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543157) (lf 8855446045267516456984) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 7896071253637961613364) (lf 1826911) (lf 1826911)) (node (lf 3424537) (lf 140751984984072) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3359063) (lf 140751985082388) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 5637767235) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 680003) (lf 6420241643651337650206) (lf 680003) (lf 680003)) (node (lf 16577847527) (lf 738675560435449868) (lf 16577847527) (lf 16577847527))) (node (node (lf 24740957888523) (lf 774708755769425936) (lf 130857453863016) (lf 24740957888523)) (node (lf 1044936279962468488) (lf 8264916043329066860560) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7181279307) (lf 783718699776720936) (lf 7181279307) (lf 7181279307)) (node (lf 16040943791) (lf 140748495478820) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956877) (lf 1008895937198424092) (lf 140750642249776) (lf 9731956877)) (node (lf 35737416605713) (lf 8264898033328603856920) (lf 35737416605713) (lf 35737416605713)) (node (lf 135804250415255) (lf 963864884029259820) (lf 135804250415255) (lf 135804250415255)) (node (lf 140753864720572) (lf 8781316786604770230280) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10330428896601853558792) (lf 864786796906020910) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105565532782744) (lf 756690504405811228) (lf 105565532782744) (lf 105565532782744)) (node (lf 193520556818524) (lf 117660629778496) (lf 193520556818524) (lf 193520556818524)) (node (lf 3195173) (lf 135249326424076) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11208351879) (lf 3162467) (lf 135250937036836) (lf 11208351879)) (node (lf 10847144907794660253730) (lf 6346364587667236257808) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 109964384813188) (lf 8855220868584682405918) (lf 109964384813188) (lf 109964384813188)) (node (lf 128108608430249) (lf 738675560569667598) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95117487743109) (lf 107212048072720) (lf 8560036937906308562980) (lf 95117487743109)) (node (lf 59926672416805) (lf 8855247882485865283600) (lf 59926672416805) (lf 59926672416805)) (node (lf 1827015) (lf 7379562412976084877352) (lf 1827015) (lf 1827015)) (node (lf 141303419363561) (lf 882806692436803640) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 29139004465171) (lf 963857187447529502) (lf 1153030368606601272) (lf 29139004465171)) (node (lf 1089970077883973778) (lf 7895990173451506008088) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123159866687640) (lf 11677630510) (lf 123159866687640) (lf 123159866687640)) (node (lf 3260675) (lf 17180983304) (lf 3260675) (lf 3260675))) (node (node (lf 972878684850667668) (lf 878307492533633076) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1466523) (lf 7379481341585722294300) (lf 1466523) (lf 1466523)) (node (lf 1990885) (lf 131955757547606) (lf 1990885) (lf 1990885)) (node (lf 3506477) (lf 90169483231246) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 548869) (lf 3244337) (lf 108861181181966) (lf 548869)) (node (lf 221203) (lf 13087801408) (lf 221203) (lf 221203)) (node (lf 4362575901) (lf 8855220867485170778140) (lf 4362575901) (lf 4362575901)) (node (lf 1892547) (lf 8855337980866691924032) (lf 1892547) (lf 1892547))) (node (node (lf 7305658333200028598407) (lf 3211625) (lf 14496874534) (lf 7305658333200028598407)) (node (lf 127005338443943) (lf 7379382255796850196496) (lf 127005338443943) (lf 127005338443943)) (node (lf 12027736550504451858498) (lf 810734799982854174) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 1080992019110461608) (lf 891797947900542990) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 774698310208405636) (lf 734172511369134104) (lf 140748494602276) (lf 774698310208405636)) (node (lf 90673421238059478307651596) (lf 117657408552976) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1958031) (lf 900812289551695912) (lf 1958031) (lf 1958031)) (node (lf 17248952557) (lf 891820488761327684) (lf 17248952557) (lf 17248952557))) (node (node (lf 46732801155093) (lf 1080950779503992862) (lf 972886384317087812) (lf 46732801155093)) (node (lf 64325255864357) (lf 7379508360984463310872) (lf 64325255864357) (lf 64325255864357)) (node (lf 761939) (lf 864786791067549742) (lf 761939) (lf 761939)) (node (lf 3457285) (lf 972867688592605192) (lf 3457285) (lf 3457285)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1098956382188994574) (lf 1597579)) (node (lf 1302559) (lf 15033720928) (lf 1302559) (lf 1302559)) (node (lf 4362592287) (lf 864776895999770652) (lf 4362592287) (lf 4362592287)) (node (lf 7852564517) (lf 123151745450060) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454791) (lf 3457393) (lf 108863999754296) (lf 92918464454791)) (node (lf 57728185999399) (lf 6198817656675055681552) (lf 57728185999399) (lf 57728185999399)) (node (lf 1477237857281687620) (lf 8855301933377975222302) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 62129722662957) (lf 1071941933398343700) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 87420906365067) (lf 107212584878104) (lf 8560118003799113007142) (lf 87420906365067)) (node (lf 26941189316623) (lf 1080943082922999824) (lf 26941189316623) (lf 26941189316623)) (node (lf 131956429357200) (lf 783720898799976492) (lf 131956429357200) (lf 131956429357200)) (node (lf 7852433461) (lf 1062977065811017832) (lf 7852433461) (lf 7852433461))) (node (node (lf 810731505810817156) (lf 1080971124227833896) (lf 1153056757825585222) (lf 810731505810817156)) (node (lf 103915996881045) (lf 8855301930079440338968) (lf 103915996881045) (lf 103915996881045)) (node (lf 999920077649821850) (lf 8855401021365870575662) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3326223) (lf 972885280778911752) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3375437) (lf 9932505108) (lf 9463472261)) (node (lf 1368227) (lf 1008911880586788928) (lf 1368227) (lf 1368227)) (node (lf 1441187618913452080) (lf 8855401011470265925660) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047274535) (lf 891797947497889800) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793297612932) (lf 3473791) (lf 14497136710) (lf 7379454317793297612932)) (node (lf 128104447402149) (lf 756683907336044560) (lf 128104447402149) (lf 128104447402149)) (node (lf 15638012101) (lf 94569274638376) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 2097307) (lf 7584211047) (lf 7584211047))) (node (node (lf 6420178585566483398790) (lf 13087506460) (lf 8781713119864653971494) (lf 6420178585566483398790)) (node (lf 26941189365777) (lf 7379409281792660979736) (lf 26941189365777) (lf 26941189365777)) (node (lf 12618104422856248672326) (lf 117659287601196) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7986815033) (lf 7305550239107557474312) (lf 7986815033) (lf 7986815033))) (node (node (lf 118208171532423) (lf 107213927120940) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362543145) (lf 7084261378811794538524) (lf 4362543145) (lf 4362543145)) (node (lf 6376054815) (lf 8855337974269622157364) (lf 6376054815) (lf 6376054815)) (node (lf 3440925) (lf 81373255860236) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543626759) (lf 3440987) (lf 17181098006) (lf 1543626759)) (node (lf 125906229469349) (lf 123158389325900) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 774706002963824670) (lf 1613893) (lf 1613893)) (node (lf 15503777959) (lf 891797947766325260) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143965709) (lf 10939924496) (lf 135255768875116) (lf 42333143965709)) (node (lf 11745468587) (lf 7379481334988652527632) (lf 11745468587) (lf 11745468587)) (node (lf 42336231399437) (lf 7084360464600666636328) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129856946225) (lf 118758397141030) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3422740499) (lf 878297595452440606) (lf 129756868476976) (lf 3422740499)) (node (lf 62125695639569) (lf 7084324427007554584600) (lf 62125695639569) (lf 62125695639569)) (node (lf 9076798002144061571270) (lf 8855401020266358947884) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 210014640521278) (lf 91268592222216) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 101715094462613) (lf 95668450983982) (lf 101715094462613) (lf 101715094462613)) (node (lf 516139) (lf 6641602571436743295004) (lf 516139) (lf 516139)) (node (lf 17248821471) (lf 117661166649416) (lf 17248821471) (lf 17248821471)) (node (lf 3162407) (lf 828739301008605196) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 130851414065166) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 13423370312) (lf 1269899) (lf 1269899)) (node (lf 12953559221) (lf 810733700471226396) (lf 12953559221) (lf 12953559221)) (node (lf 1925283) (lf 1080969471202000960) (lf 1925283) (lf 1925283))) (node (node (lf 40133315338245) (lf 3195245) (lf 135251071254566) (lf 40133315338245)) (node (lf 8486285992611741450374) (lf 5829873768000938803216) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027736550504384708614) (lf 105563719991326) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1080992018976014504) (lf 1071941932995690510) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 1171471) (lf 774708756306296856) (lf 972886382169604132) (lf 1171471)) (node (lf 130303739125925) (lf 864770298393133072) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966907023) (lf 1008898681950797864) (lf 14966907023) (lf 14966907023)) (node (lf 7986913395) (lf 1071964473856475204) (lf 7986913395) (lf 7986913395))) (node (node (lf 83417800140907063963435012) (lf 774711505823563816) (lf 1153049061109858372) (lf 83417800140907063963435012)) (node (lf 93091568025198314593337380) (lf 8855247886883911794712) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 680011) (lf 8855301942174068244526) (lf 680011) (lf 680011)) (node (lf 3178761) (lf 7231871349203642138632) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3293509) (lf 1153022669206519822) (lf 1089541)) (node (lf 10551960982613777399822) (lf 16107462768) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 516127) (lf 900805692481929244) (lf 516127) (lf 516127)) (node (lf 15638241477) (lf 1080987063388209228) (lf 15638241477) (lf 15638241477))) (node (node (lf 84122371432581) (lf 3252619) (lf 130854232637496) (lf 84122371432581)) (node (lf 57727649128485) (lf 86871082516496) (lf 57727649128485) (lf 57727649128485)) (node (lf 1477237857281671176) (lf 8855337962174994251806) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 110016382146554406048989228) (lf 891797948437413910) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 96216999387271) (lf 1080971123154092056) (lf 8707745999584586399782) (lf 96216999387271)) (node (lf 61026049777679) (lf 6420169582758764707864) (lf 61026049777679) (lf 61026049777679)) (node (lf 5704933395) (lf 98967589650476) (lf 5704933395) (lf 5704933395)) (node (lf 2023543) (lf 1071986464089030764) (lf 2023543) (lf 2023543))) (node (node (lf 17044108140563) (lf 878297596391964716) (lf 140753462034542) (lf 17044108140563)) (node (lf 9002857885867424759956) (lf 963853888912982040) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510321693) (lf 12080218164) (lf 6510321693) (lf 6510321693)) (node (lf 3490065) (lf 8781541966586139164680) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3490125) (lf 130851816718356) (lf 10000375941)) (node (lf 29140078370853) (lf 109956263641155) (lf 29140078370853) (lf 29140078370853)) (node (lf 1153027620231151800) (lf 92369580261406) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7986798663) (lf 1071941932593037320) (lf 7986798663) (lf 7986798663))) (node (node (lf 1006739467) (lf 684626312694005776) (lf 15571026024) (lf 1006739467)) (node (lf 101716168319113) (lf 6420241635954756255760) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 7895981175048344272936) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927727) (lf 882795697320525860) (lf 7449927727) (lf 7449927727))) (node (node (lf 26939175854089) (lf 900827138327379996) (lf 1044936275599491120) (lf 26939175854089)) (node (lf 62125695688745) (lf 8855148807692109463576) (lf 62125695688745) (lf 62125695688745)) (node (lf 119311441748167) (lf 864785692092792876) (lf 119311441748167) (lf 119311441748167)) (node (lf 206715971502136) (lf 8781289765007005958152) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 963853893275631750) (lf 1080958476085649452) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 106115288703129) (lf 8264852999531353325596) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101321375) (lf 1080962874132234292) (lf 15101321375) (lf 15101321375)) (node (lf 3359007) (lf 101164465455116) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764917767) (lf 3375457) (lf 11006246948) (lf 4764917767)) (node (lf 6641602578041397330052) (lf 131948912214051) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734143692805) (lf 95668115193886) (lf 46734143692805) (lf 46734143692805)) (node (lf 7584161893) (lf 1071941932861472780) (lf 7584161893) (lf 7584161893))) (node (node (lf 42334217805837) (lf 864780748316999696) (lf 135256305746036) (lf 42334217805837)) (node (lf 15772016811) (lf 8855220860888101011472) (lf 15772016811) (lf 15772016811)) (node (lf 12249052438445024641036) (lf 105564391079976) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13577312605488510992432) (lf 101165472088112) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12013723795) (lf 878307491057238046) (lf 17181638704) (lf 12013723795)) (node (lf 91882494582086001678942224) (lf 8855211858086892765208) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9076798002144061472918) (lf 810743595539005486) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248821441) (lf 108860778528776) (lf 17248821441) (lf 17248821441))) (node (node (lf 119309428007063) (lf 1008901980485435427) (lf 119309428007063) (lf 119309428007063)) (node (lf 1548467) (lf 774704902915325980) (lf 1548467) (lf 1548467)) (node (lf 1153045214564942040) (lf 14362001484) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326247) (lf 1153029266142167052) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 747675606690611214) (lf 1335429)) (node (lf 10478164998020038606868) (lf 1335380) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12685058221) (lf 105563585773596) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 8855401031261475225664) (lf 1876069) (lf 1876069))) (node (node (lf 40134926016521) (lf 3162479) (lf 13288128560) (lf 40134926016521)) (node (lf 26940786663461) (lf 6641530507245635469328) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503909063) (lf 117658348077086) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 747682760227078164) (lf 16040960235) (lf 16040960235))) (node (node (lf 25839664226311) (lf 878297595049787416) (lf 1153030367264423972) (lf 25839664226311)) (node (lf 130304812884109) (lf 900799095412162576) (lf 130304812884109) (lf 130304812884109)) (node (lf 1974473) (lf 1080956277062533160) (lf 1974473) (lf 1974473)) (node (lf 16443662515) (lf 118760544624710) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 878297596123529256) (lf 1062968272603676742) (lf 99516339626131)) (node (lf 101716973740181) (lf 117657945423896) (lf 101716973740181) (lf 101716973740181)) (node (lf 1810635) (lf 95663149383726) (lf 1810635) (lf 1810635)) (node (lf 3293449) (lf 1153012773199069192) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 9076689875064563744782) (lf 4630585349)) (node (lf 999903581552459926) (lf 900825483422752832) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105565935485086) (lf 85767544733724) (lf 105565935485086) (lf 105565935485086)) (node (lf 15906676901) (lf 698136016694919176) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261111941) (lf 3539321) (lf 108864805060676) (lf 110512261111941)) (node (lf 31339370061833) (lf 711647911599128592) (lf 31339370061833) (lf 31339370061833)) (node (lf 110514274869385) (lf 1080950779504328734) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175177957) (lf 1269808) (lf 16175177957) (lf 16175177957))) (node (node (lf 11745239183) (lf 878294296783290396) (lf 972886382303821862) (lf 11745239183)) (node (lf 131403384938639) (lf 702645110390882328) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135043605) (lf 810742496564248620) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928259798) (lf 76974940848136) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 84023517438318590189256710) (lf 11543085091) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 1008889885857841176) (lf 1515577) (lf 1515577)) (node (lf 1843421) (lf 131953475846196) (lf 1843421) (lf 1843421)) (node (lf 3277079) (lf 1044953869933412360) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221666949) (lf 3473749) (lf 972886381095862292) (lf 13221666949)) (node (lf 88255274414894044227608610) (lf 963880277192015939) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 565315) (lf 756691604454309918) (lf 565315) (lf 565315)) (node (lf 16577798375) (lf 698139315498287116) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476787339) (lf 711647910458277904) (lf 16510550134) (lf 11476787339)) (node (lf 828755251310133384) (lf 7379472327789397770256) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906121) (lf 7084333443002902364200) (lf 128107668906121) (lf 128107668906121)) (node (lf 16175194343) (lf 1062939682415673380) (lf 16175194343) (lf 16175194343))) (node (node (lf 1225005488064806920) (lf 89620667334684) (lf 891820483057057840) (lf 1225005488064806920)) (node (lf 35737416605737) (lf 7084306412609045069848) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610110881943) (lf 900814488574951468) (lf 122610110881943) (lf 122610110881943)) (node (lf 17248919741) (lf 6124985639985762959368) (lf 17248919741) (lf 17248919741))) (node (node (lf 31337759301653) (lf 11677491246) (lf 31337759301653) (lf 31337759301653)) (node (lf 105565532881064) (lf 92369446043676) (lf 105565532881064) (lf 105565532881064)) (node (lf 1843297) (lf 109964048269376) (lf 1843297) (lf 1843297)) (node (lf 3490079) (lf 127552744914956) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 127554355527716) (lf 11208302727)) (node (lf 8412526040113556504708) (lf 1080987066810892384) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115941660810297348) (lf 783713202218582046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047028777) (lf 698139315632504846) (lf 7047028777) (lf 7047028777))) (node (node (lf 95117487743115) (lf 79169938022416) (lf 6789149506826970382372) (lf 95117487743115)) (node (lf 26941055131661) (lf 810727102864588816) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663175) (lf 117659019165736) (lf 1663175) (lf 1663175)) (node (lf 132507192107241) (lf 127553751547952) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220629) (lf 89620801552414) (lf 140753998102576) (lf 1220629)) (node (lf 12148170899) (lf 7379481339386699038744) (lf 12148170899) (lf 12148170899)) (node (lf 119311441666201) (lf 105564793733166) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195139) (lf 130851011411976) (lf 3195139) (lf 3195139))) (node (node (lf 119309428007049) (lf 1080971124630487086) (lf 119309428007049) (lf 119309428007049)) (node (lf 1564843) (lf 6641611578635998052380) (lf 1564843) (lf 1564843)) (node (lf 106994141370981130044981282) (lf 15033172052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391789) (lf 1153056753933271052) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3440961) (lf 8560036925811680657422) (lf 1335431)) (node (lf 990878240020267148) (lf 14362632278) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548461) (lf 117658213859356) (lf 1548461) (lf 1548461)) (node (lf 7047258149) (lf 1080973869248512072) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605869319544422404) (lf 3309935) (lf 15972810800) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 702640711807500304) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259987013) (lf 864777994974527518) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 891797948303196180) (lf 1941613) (lf 1941613))) (node (node (lf 81604190059559036492267526) (lf 878307490654584856) (lf 828753594659766310) (lf 81604190059559036492267526)) (node (lf 1062952877763674252) (lf 79170474967056) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1974417) (lf 95669054717996) (lf 1974417) (lf 1974417)) (node (lf 1108019665060905138) (lf 1098987171132375110) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99516339626117) (lf 900812295390167080) (lf 140751985492038) (lf 99516339626117)) (node (lf 134702322573461) (lf 864774696439644184) (lf 134702322573461) (lf 134702322573461)) (node (lf 1826971) (lf 963865983540953134) (lf 1826971) (lf 1826971)) (node (lf 3244301) (lf 1062924286098276360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483200005) (lf 3375433) (lf 9076870019049658892302) (lf 2483200005)) (node (lf 319523) (lf 105564055699520) (lf 319523) (lf 319523)) (node (lf 11806208975238779568176) (lf 963856087936303132) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892455) (lf 747682759421771784) (lf 1892455) (lf 1892455))) (node (node (lf 110512261243017) (lf 3359103) (lf 130855037943876) (lf 110512261243017)) (node (lf 89464347826477860678582280) (lf 6641584550441164013584) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906183) (lf 8265105202209998159902) (lf 128107668906183) (lf 128107668906183)) (node (lf 1080994218402152620) (lf 1769627) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 96217938911367) (lf 783712101566103580) (lf 1044953871946678310) (lf 96217938911367)) (node (lf 1071961176664260750) (lf 6346391613663047041048) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 12544308434414017740820) (lf 105564659515436) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16577773782) (lf 78074452492296) (lf 16577773782) (lf 16577773782))) (node (node (lf 87421443301511) (lf 900827139401121836) (lf 87421443301511) (lf 87421443301511)) (node (lf 31339638497305) (lf 6346391615862070296604) (lf 31339638497305) (lf 31339638497305)) (node (lf 6510338135) (lf 8265006135112823734324) (lf 6510338135) (lf 6510338135)) (node (lf 3473689) (lf 1153049057083326472) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1006706695) (lf 3424599) (lf 10066722838) (lf 1006706695)) (node (lf 99517413531813) (lf 13086916684) (lf 99517413531813) (lf 99517413531813)) (node (lf 1614019) (lf 6641602572536254922782) (lf 1614019) (lf 1614019)) (node (lf 16040911047) (lf 747682759690207244) (lf 16040911047) (lf 16040911047))) (node (node (lf 42333143932939) (lf 878296495001272336) (lf 134155988795496) (lf 42333143932939)) (node (lf 1044936279962452104) (lf 8855211853688846254096) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 5167996939) (lf 7895990182247599030312) (lf 5167996939) (lf 5167996939)) (node (lf 16040911023) (lf 91269867372582) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956873) (lf 1080953531236483100) (lf 118760543928368) (lf 9731956873)) (node (lf 62126769446957) (lf 8855193843688383250456) (lf 62126769446957) (lf 62126769446957)) (node (lf 135804116164807) (lf 1008900880974053420) (lf 135804116164807) (lf 135804116164807)) (node (lf 140753327849660) (lf 1153002877594271752) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 1261038683667218452) (lf 878307492130979886) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 864792845361676440) (lf 7895963154052764991516) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 193520556818524) (lf 123158187999296) (lf 193520556818524) (lf 193520556818524)) (node (lf 3227941) (lf 17181016076) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13355835527) (lf 3195235) (lf 17181212708) (lf 13355835527)) (node (lf 88859811084653856798556166) (lf 6420151563962208682000) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026930679425286276) (lf 98966650126366) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 747682759824424974) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 95118293082253) (lf 963877532305375248) (lf 1153012775078117412) (lf 95118293082253)) (node (lf 59926672416781) (lf 105562780467216) (lf 59926672416781) (lf 59926672416781)) (node (lf 1958087) (lf 864783493069537320) (lf 1958087) (lf 1958087)) (node (lf 16175194345) (lf 891813891691561016) (lf 16175194345) (lf 16175194345))) (node (node (lf 46731190509587) (lf 963859941058854942) (lf 1044953873154637880) (lf 46731190509587)) (node (lf 1482805) (lf 8264925054926368129048) (lf 1482805) (lf 1482805)) (node (lf 119311374549144) (lf 117659421818926) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293443) (lf 6125057697579801018376) (lf 3293443) (lf 3293443))) (node (node (lf 972878684850667656) (lf 1080962874132037667) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1400987) (lf 783712102170083356) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 131956428636256) (lf 1876163) (lf 1876163)) (node (lf 3522861) (lf 91268994875406) (lf 3522861) (lf 3522861)))))) (node (node (node (node (node (lf 90119) (lf 3309873) (lf 14496677902) (lf 90119)) (node (lf 1286299) (lf 13422362659) (lf 1286299) (lf 1286299)) (node (lf 4094074925) (lf 98966515908636) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 105558754033728) (lf 1892515) (lf 1892515))) (node (node (lf 1122313) (lf 3309929) (lf 127554489745446) (lf 1122313)) (node (lf 127004935774343) (lf 684626313297985552) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027664485213765386246) (lf 7896017198347805163550) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 8855486620552901755048) (lf 118757658837006) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 774704907479523466) (lf 702645109250031640) (lf 8560118002699601379364) (lf 774704907479523466)) (node (lf 90673421238057828838834188) (lf 123154966773776) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16040681671) (lf 900812290088566824) (lf 16040681671) (lf 16040681671)) (node (lf 17248952553) (lf 118760410406980) (lf 17248952553) (lf 17248952553))) (node (node (lf 46731190509573) (lf 1080953531370700830) (lf 1153030369411907652) (lf 46731190509573)) (node (lf 64325255864341) (lf 810731500911099928) (lf 64325255864341) (lf 64325255864341)) (node (lf 761931) (lf 864786791604420654) (lf 761931) (lf 761931)) (node (lf 3482023) (lf 9002749773083725561864) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 3178821) (lf 1107963581577953294) (lf 1335443)) (node (lf 34636696838159) (lf 15033172035) (lf 34636696838159) (lf 34636696838159)) (node (lf 532543) (lf 7896071240443822080028) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 131948912214092) (lf 6778560549) (lf 6778560549))) (node (node (lf 110510650499207) (lf 3482023) (lf 14497022008) (lf 110510650499207)) (node (lf 57727112241161) (lf 6346391609265000529936) (lf 57727112241161) (lf 57727112241161)) (node (lf 1477220814650114056) (lf 900806791993557022) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 62129722466349) (lf 738675561106538518) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 96216999387275) (lf 83568521404440) (lf 1153022670817132582) (lf 96216999387275)) (node (lf 61026184060967) (lf 8855446040869469945872) (lf 61026184060967) (lf 61026184060967)) (node (lf 1728595) (lf 7895990184446622285868) (lf 1728595) (lf 1728595)) (node (lf 16443662517) (lf 1071984265065775208) (lf 16443662517) (lf 16443662517))) (node (node (lf 810733704834072708) (lf 783720896249823267) (lf 1099005866923688040) (lf 810733704834072708)) (node (lf 134702322458773) (lf 900803493995544600) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810525) (lf 8855446057362144362542) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 1153029265873731592) (lf 3375377) (lf 3375377)))) (node (node (node (lf 10000343173) (lf 3391821) (lf 101165002326036) (lf 10000343173)) (node (lf 1400995) (lf 1008913531800387648) (lf 1400995) (lf 1400995)) (node (lf 141300197744825) (lf 8855446047466539712540) (lf 141300197744825) (lf 141300197744825)) (node (lf 7986864231) (lf 118757658787848) (lf 7986864231) (lf 7986864231))) (node (node (lf 7379454317793767399558) (lf 3506559) (lf 127556637229126) (lf 7379454317793767399558)) (node (lf 101716168335497) (lf 756683907872915472) (lf 101716168335497) (lf 101716168335497)) (node (lf 13490495625) (lf 7084324435803647606824) (lf 13490495625) (lf 13490495625)) (node (lf 62129856897071) (lf 747687708499165220) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1187857) (lf 864780749122306076) (lf 1153052357631524902) (lf 1187857)) (node (lf 62125695688749) (lf 711652309108768792) (lf 62125695688749) (lf 62125695688749)) (node (lf 12617996332616565440534) (lf 123156845821996) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 7852597305) (lf 972855593964519432) (lf 7852597305) (lf 7852597305))) (node (node (lf 711652314142883974) (lf 1008900880973791267) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4362543129) (lf 7379409283991684235292) (lf 4362543129) (lf 4362543129)) (node (lf 778271) (lf 98961684267060) (lf 778271) (lf 778271)) (node (lf 3473693) (lf 90169349013516) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617368583) (lf 3473755) (lf 7305658333195195957270) (lf 2617368583)) (node (lf 99517413499013) (lf 131952334995532) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412161093) (lf 8264916051025648255006) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 118757658820620) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 42334217707533) (lf 9664225296) (lf 17181802604) (lf 42334217707533)) (node (lf 11611234443) (lf 783705505100316688) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 7379508369780556333096) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856913457) (lf 1044926383417786406) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 10940039198) (lf 130856380121136) (lf 10134659219)) (node (lf 62126769446929) (lf 774702703892070424) (lf 62126769446929) (lf 62126769446929)) (node (lf 8191327264458147414166) (lf 8855446056262632734764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 210014103650366) (lf 9127198728) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 119307280507029) (lf 107214061273134) (lf 119307280507029) (lf 119307280507029)) (node (lf 417835) (lf 94568469331996) (lf 417835) (lf 417835)) (node (lf 15101305049) (lf 123158724870216) (lf 15101305049) (lf 15101305049)) (node (lf 3211559) (lf 118756651433996) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 135249460641806) (lf 1106053)) (node (lf 1286173) (lf 622627) (lf 1286173) (lf 1286173)) (node (lf 12953559213) (lf 7896017197248293535772) (lf 12953559213) (lf 12953559213)) (node (lf 1990851) (lf 963875879145603136) (lf 1990851) (lf 1990851))) (node (node (lf 40133852209157) (lf 3244397) (lf 17181229094) (lf 40133852209157)) (node (lf 1035920284480454790) (lf 6198808649475800924176) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430052551) (lf 109961766567966) (lf 14430052551) (lf 14430052551)) (node (lf 1925227) (lf 1098963530759962638) (lf 1925227) (lf 1925227))) (node (node (lf 17043571204107) (lf 878296495538143256) (lf 8707755005684329529380) (lf 17043571204107)) (node (lf 130303739125901) (lf 864770298930003984) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040648847) (lf 1080956277062467624) (lf 16040648847) (lf 16040648847)) (node (lf 7986896979) (lf 1098986071620747332) (lf 7986896979) (lf 7986896979))) (node (node (lf 83418980840614172431630340) (lf 878296496611885096) (lf 1153051260133146692) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 105563317338136) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12765570287955020955674) (lf 7896107279136445759534) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 7305658325498614562824) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3342661) (lf 1153029266276384782) (lf 872488965)) (node (lf 105014031999119) (lf 16107044931) (lf 105014031999119) (lf 105014031999119)) (node (lf 12953575599) (lf 900805693018800156) (lf 12953575599) (lf 12953575599)) (node (lf 15638241445) (lf 1080981565829988436) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454789) (lf 3408249) (lf 134152767569976) (lf 92918464454789)) (node (lf 31338833158153) (lf 7084261372214724771856) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512069) (lf 86867056361502) (lf 13490512069) (lf 13490512069)) (node (lf 16175177963) (lf 1044920335768289302) (lf 16175177963) (lf 16175177963))) (node (node (lf 9731956871) (lf 734173611149213724) (lf 8781532975879558823974) (lf 9731956871)) (node (lf 91277957943850287122169870) (lf 85772107743256) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16309215443) (lf 7084360466799689891884) (lf 16309215443) (lf 16309215443)) (node (lf 974963) (lf 1099008061853302892) (lf 974963) (lf 974963))) (node (node (lf 17044108140551) (lf 810742494416699427) (lf 140753864687732) (lf 17044108140551)) (node (lf 9002839869819446395028) (lf 1008889885857775640) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820749) (lf 12080283700) (lf 6241820749) (lf 6241820749)) (node (lf 3522833) (lf 9002902895471056437256) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11074117765) (lf 3375445) (lf 135249863294996) (lf 11074117765)) (node (lf 29140078338053) (lf 109964249628744) (lf 29140078338053) (lf 29140078338053)) (node (lf 140750441922748) (lf 7084306415907579953182) (lf 140750441922748) (lf 140750441922748)) (node (lf 7986798631) (lf 1098963530357309448) (lf 7986798631) (lf 7986798631))) (node (node (lf 9597722763) (lf 878285499884830736) (lf 15839461484) (lf 9597722763)) (node (lf 128105521160357) (lf 6641602564839673528336) (lf 128105521160357) (lf 128105521160357)) (node (lf 15638143177) (lf 8264916056523206393896) (lf 15638143177) (lf 15638143177)) (node (lf 13503521126143666995246) (lf 891802896575283236) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 26939175837705) (lf 89620667269148) (lf 1062950674377408560) (lf 26939175837705)) (node (lf 35737416622097) (lf 6420223625954293252120) (lf 35737416622097) (lf 35737416622097)) (node (lf 135804250415315) (lf 7896071249239915102252) (lf 135804250415315) (lf 135804250415315)) (node (lf 17248985325) (lf 9002650693891923230728) (lf 17248985325) (lf 17248985325))) (node (node (lf 963857191877664902) (lf 1080971124496269356) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716973658265) (lf 8855148809891132719132) (lf 101716973658265) (lf 101716973658265)) (node (lf 1827031) (lf 1008905279020630068) (lf 1827031) (lf 1827031)) (node (lf 3408159) (lf 107761535320076) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 101166076067876) (lf 4765048839)) (node (lf 8412526040113757855906) (lf 131948912214083) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 55531042086981) (lf 7084333437505344225310) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584161865) (lf 1098963530625744908) (lf 7584161865) (lf 7584161865))) (node (node (lf 80999653353768227677749252) (lf 900799095143686160) (lf 17181868148) (lf 80999653353768227677749252)) (node (lf 15771984011) (lf 98965710602256) (lf 15771984011) (lf 15771984011)) (node (lf 12249124496039062568972) (lf 109962437656616) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1657386792662171696) (lf 107762541953072) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14161207443) (lf 900827138461597726) (lf 1071984262045827120) (lf 14161207443)) (node (lf 91882494649641645491159056) (lf 6641611576436974796824) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 9076798001593970114710) (lf 810743596075876398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303352131776) (lf 14496628744) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 101715094446217) (lf 1008901984982138926) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 7895981168451274506268) (lf 1548459) (lf 1548459)) (node (lf 843877) (lf 15033172044) (lf 843877) (lf 843877)) (node (lf 3457321) (lf 1062968268711362572) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 7231871352502177021966) (lf 1597573)) (node (lf 10478164998020038606860) (lf 688195) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058205) (lf 109961632350236) (lf 12685058205) (lf 12685058205)) (node (lf 7315726437) (lf 8855446067257749012544) (lf 7315726437) (lf 7315726437))) (node (node (lf 79790579942186610048679940) (lf 3211631) (lf 1769520) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 85771570872336) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430036103) (lf 123155906297886) (lf 14430036103) (lf 14430036103)) (node (lf 15906726091) (lf 85222083657748) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603766799) (lf 10939990040) (lf 1062968270321975332) (lf 25840603766799)) (node (lf 846771849111306380) (lf 900799095949033488) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1646737) (lf 8855401018067335692328) (lf 1646737) (lf 1646737)) (node (lf 16577880275) (lf 1044943975603830854) (lf 16577880275) (lf 16577880275))) (node (node (lf 86321931657349) (lf 11274616867) (lf 1071975471858434118) (lf 86321931657349)) (node (lf 134702591025331) (lf 123155503644696) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810587) (lf 963865983540887598) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 828737101985349640) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 1153030365788028942) (lf 1409392645)) (node (lf 999903581552459918) (lf 900827140743299136) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1581121) (lf 963856087936237596) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 698139315229851656) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001391241) (lf 3187075) (lf 14497120324) (lf 92919001391241)) (node (lf 57728186064937) (lf 8855148803294062952464) (lf 57728186064937) (lf 57728186064937)) (node (lf 14564270279) (lf 963857187447930910) (lf 14564270279) (lf 14564270279)) (node (lf 132507057823917) (lf 12349300792) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 96217938911371) (lf 774708756574732316) (lf 8707755006783841157158) (lf 96217938911371)) (node (lf 855780147877691534) (lf 7895909108658213191704) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12544308438262509879364) (lf 7896017206044386557996) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16577872102) (lf 630578717843881992) (lf 16577872102) (lf 16577872102))) (node (node (lf 10256777027746147745798) (lf 11544059948) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 35737953542185) (lf 1080947480969510936) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101304989) (lf 7379562419573154644020) (lf 15101304989) (lf 15101304989)) (node (lf 3375385) (lf 1062968268442927112) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221798021) (lf 3490133) (lf 8707754996888236507156) (lf 13221798021)) (node (lf 88255274378863047984037892) (lf 1080973869248479299) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 581699) (lf 8264898036627138740254) (lf 581699) (lf 581699)) (node (lf 15638257863) (lf 698140415009931276) (lf 15638257863) (lf 15638257863))) (node (node (lf 7453250302387237781643) (lf 878288798419763216) (lf 2097368) (lf 7453250302387237781643)) (node (lf 1044936279962468516) (lf 774698305845559312) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8560262138234951729288) (lf 7379481348182792060968) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192058031) (lf 1071946881670430756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1225005488064790536) (lf 85767544659996) (lf 118760409694256) (lf 1225005488064790536)) (node (lf 26941055115281) (lf 7379454317788934766616) (lf 26941055115281) (lf 26941055115281)) (node (lf 135804250415303) (lf 8855337969871575646252) (lf 135804250415303) (lf 135804250415303)) (node (lf 140753864851676) (lf 7305577260705321746440) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 31337759301641) (lf 13087653934) (lf 31337759301641) (lf 31337759301641)) (node (lf 105565532881048) (lf 7084306414808068325404) (lf 105565532881048) (lf 105565532881048)) (node (lf 193520556818524) (lf 12885524544) (lf 193520556818524) (lf 193520556818524)) (node (lf 3522847) (lf 129751768203276) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 129753378816036) (lf 13355786375)) (node (lf 1368103) (lf 1080987068958376032) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 7895990176750040891422) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 108807456308923179341512744) (lf 698140415144149006) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 95118293049483) (lf 107212048007184) (lf 7231871364596804927524) (lf 95118293049483)) (node (lf 59926672416811) (lf 810727103401459728) (lf 59926672416811) (lf 59926672416811)) (node (lf 1958091) (lf 123156577386536) (lf 1958091) (lf 1958091)) (node (lf 141303419363565) (lf 129752774836272) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 15944596496403) (lf 86867056287774) (lf 1153029269094957112) (lf 15944596496403)) (node (lf 16308936883) (lf 783709903146827800) (lf 16308936883) (lf 16308936883)) (node (lf 123709622395033) (lf 109962840309806) (lf 123709622395033) (lf 123709622395033)) (node (lf 3219847) (lf 134149546344456) (lf 3219847) (lf 3219847))) (node (node (lf 828746454143238280) (lf 12080930868) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564827) (lf 95667980976156) (lf 1564827) (lf 1564827)) (node (lf 1892581) (lf 16107044948) (lf 1892581) (lf 1892581)) (node (lf 3440941) (lf 81373390077966) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1597575) (lf 3473729) (lf 1153012773601722382) (lf 1597575)) (node (lf 990895282651873428) (lf 14362001475) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1548445) (lf 123155772080156) (lf 1548445) (lf 1548445)) (node (lf 7315693637) (lf 1008916274136907848) (lf 7315693637) (lf 7315693637))) (node (node (lf 79791760605869320014209030) (lf 3342703) (lf 16509747248) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 702640712344371216) (lf 26940786663433) (lf 26940786663433)) (node (lf 40136939708425) (lf 864777995511398430) (lf 40136939708425) (lf 40136939708425)) (node (lf 62129722712141) (lf 118757658886164) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9961448974183116652550) (lf 900827138058944536) (lf 118758396264486) (lf 9961448974183116652550)) (node (lf 8707709974640019669132) (lf 1008885487811264528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101141137) (lf 7084333445201925619756) (lf 15101141137) (lf 15101141137)) (node (lf 2007157) (lf 1107994370387132486) (lf 2007157) (lf 2007157))) (node (node (lf 6641530511650192507012) (lf 900827139132686376) (lf 9003074066341757288518) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 864774696976515096) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728715) (lf 1008901980485746734) (lf 1728715) (lf 1728715)) (node (lf 3162383) (lf 140746615554056) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3408201) (lf 1153052356020912142) (lf 4630683653)) (node (lf 352291) (lf 105558753960000) (lf 352291) (lf 352291)) (node (lf 1441187619047702584) (lf 1008892084881096732) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449944167) (lf 85221278351368) (lf 7449944167) (lf 7449944167))) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 134153572876356) (lf 6198790635083801870468)) (node (lf 89464347826477860678565896) (lf 92368640737296) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125705) (lf 8855401012569777553438) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 15570526312) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 878297595318222876) (lf 1071975469710950438) (lf 10671480967)) (node (lf 1071961176664227982) (lf 6420178589958019465240) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12544308438262509764628) (lf 109962706092076) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 135805928259798) (lf 6051171642093026263048) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 118208171548823) (lf 94563100622883) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825639465) (lf 6420178592157042720796) (lf 3825639465) (lf 3825639465)) (node (lf 794719) (lf 8855301945472603127860) (lf 794719) (lf 794719)) (node (lf 3490073) (lf 9003074032256896827400) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1543577607) (lf 3490135) (lf 101165136543766) (lf 1543577607)) (node (lf 95119098552453) (lf 117653516156995) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630403) (lf 94568603549726) (lf 1630403) (lf 1630403)) (node (lf 16040911015) (lf 85221546786828) (lf 16040911015) (lf 16040911015))) (node (node (lf 24740152582149) (lf 783715955024183312) (lf 135255500439656) (lf 24740152582149)) (node (lf 1400875) (lf 6641611572038928285712) (lf 1400875) (lf 1400875)) (node (lf 1925323) (lf 8264925063722461151272) (lf 1925323) (lf 1925323)) (node (lf 1080995317913796782) (lf 828753601303609382) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9731940489) (lf 1080949679992627228) (lf 1062958370958917680) (lf 9731940489)) (node (lf 62125695672337) (lf 6420241640352802766872) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 1080958476085723180) (lf 118211661586583) (lf 118211661586583)) (node (lf 134156258083004) (lf 6124994647185017716744) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 1261038683667218440) (lf 900815587817930787) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 516157) (lf 8264898035527627112476) (lf 516157) (lf 516157)) (node (lf 23623114846) (lf 131954281152576) (lf 23623114846) (lf 23623114846)) (node (lf 3260709) (lf 738667307924226060) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 11140464678) (lf 11208417415)) (node (lf 10847144904496058220550) (lf 6641512492847125954576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1026930679425286276) (lf 7084360459103108497438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474212521) (lf 85221681004558) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 95118293049477) (lf 1080953530431176720) (lf 828752495148138532) (lf 95118293049477)) (node (lf 59926403915789) (lf 109960827043856) (lf 59926403915789) (lf 59926403915789)) (node (lf 1630351) (lf 7896071247040891846696) (lf 1630351) (lf 1630351)) (node (lf 17248952559) (lf 1044936279022436408) (lf 17248952559) (lf 17248952559))) (node (node (lf 46732801122323) (lf 963857187447791646) (lf 140751985377336) (lf 46732801122323)) (node (lf 29140480991253) (lf 8855220865286147522584) (lf 29140480991253) (lf 29140480991253)) (node (lf 1008925627905540248) (lf 123156980039726) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326211) (lf 738665108900970504) (lf 3326211) (lf 3326211))) (node (node (lf 972878684850651272) (lf 1080962874132160564) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 855787295240175770) (lf 783712102706954268) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1876131) (lf 900825484228100160) (lf 1876131) (lf 1876131)) (node (lf 3408175) (lf 9529851918) (lf 3408175) (lf 3408175)))))))
set_option maxRecDepth 524288 in
private def p38167 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c5e22e9316a63f194494e531d85da0ffa951d2a310514c6e11e864f04fd4c5e02a9316a63308f4328827ea4c319649305317899211fa956c23d03ae4ab404f5315864a09f2989c839261609f2988c81710764ad294ad2950fd94c3e007801b261b0e8c0d2530b90d61faa32dc65b2416155630486de8aa315542a885a4a61349fc4415307864e09f294ac817107612222b6c45f096a4a522b5c56b0b3215b2982c7110c6e184a981c581091e15ea980c637252d478e22e91e2a5ff4ba441b52fd8c9a150c24552bd809a008406892bd07fd1e564358794a5f7198403b8498a5f301140ac92c8a5ef18ac344410b8476042a975c23d25d54bd60e681cb002604cc06052f38fd21e8e45687a2a5e3156424c52ef8026003c0e352ed801e0722975c64500d609fa974c89b0f690ece16984d5018d0ebe1d983ed075d4b9e2e7848f0ac948960419224a5cb06fc2e88568a5c713143168682839f429c0ec904a8397073c00d81caa0eb4b8c9729075055e42a2972c2b3057641ba971cf711ed20ac47b152e18486013c13652df884a17042c352dd877a0edc5c74b8387920f145c152db89a217b23fcc8a70ff11ff641287fca5b31a5436f423787e20fac2e68236a5af04e401552d58bee4b4e2fc86dea5a3039c61c4889902e22223b9c7731105095e11d803905fe095a967c16703494b360678144a5970f2c1d552c9819e041239ec7110e551ce639c86030e7947ce10491f30b490a46122866305214b1e2179232a58b0fbc1fa844e902b0fa44128814a5870c6419082e7020548be219922e8443081c11052c1819e040a95fc20d040e040a95ec395033d49969329162a577091c173802aa537193403184892536027a94ec06325394ae6217844890631e343b9c7731062122295bc01d0c254ad6328848988ae122223cc45d08f14ace030806f1f5d4ac61f883fd062d4abe122865f0c254ab613f92aba3be1e32954c2c70cbe01d414652a780e20352952c09b0fb71f6c951c8b90f1d20164568804a54319dc13e91df11054a7e45b8800a53b115c244809b253720c445b878c917b22f445f884ea5330b9419b48539166214a94bc45d09964a56025847ea5271c6c2d252918c261c5c2d2528f89921a0a946c05508fd4a2e3298684a5130f1c6ef5287878e3752942c42308794a0e43785da9163101421f47838f0622c2239c45508e5121622b8484a5031f6493fc8b7106149f693e927f210e0a5483a527f855a0a84835527da0da426414d907ea4f708ec12b527980e6030293bc6530d0549d6122865f0c26007c14752738e261692085c3830c3a00f412c40d585ca03540a24107820e004408552718e661d822c3c5dd088213ce43a8877104108d6104823489df13bc2c384f288a716a42eb41a98eb61d7438886310c25068e0d180130351114612180490c720e8416682728193114c1f58450818f032400780c6a4df015423d526d8a6213fc2b347778f1e1dd600687770ee949ae0698104a4d317743b39267a39621b23ddc8b30f7549968a5874522d5498e3168478a4c30914164828ea4bf187412b525d829e018c02e9230a48f117c923525b89fa403292cc55709310cc606a83310289495e22e824300ae00aa92ac2e5062d225645b8894a4a713d4928c4fb0abe1692927ce8d0b4949369248884a49718ec02b847c905b21ac416524991721f6a923c559096e1262922c16907fd1f8e2ab873a8f031e043f140d7841a035a921c0e501ce2fca91bc25f00551f5e27f84fd06791e2e3eb85dd0f1621e23e6d2370f99490635f833ca47f0914148523d82da071a91dc167038d46fe2db91bea473050c19e5237917e21b291ac4ff1de148ce172833ca4633ffc27f9094a45f174c1048143046d48b61228665052120ae415879d915a1e72915c413089d48a630d861f0de5487e103921e8f63226c3d8488f915a223a407c78b101d489e45c8828a44b1994147485b917e216a911c7ad10dd1fd645d87f490bf21dc42f52218f06217290bc207242d487e2088220a43b20b443587e0a437103c8ff52178b72485a8b7c67122dd48661b3835115c9485e20f8220a42b19c412691029f3719c40488f9aa4274824377521185ca0ce2907c6550d0548362fb87368d1b43343a390a68d171a2c2fb868ca417196c39b5209917a22fc45048a581223d9a3c3c7871149481e2078448a40b0f442245203879a471a900c24704920ffa8ffc2e5063947f63a190a6a3f719c437851f98e8243323e1c81b0f5b22ec3e147898f121eb28fbc3d7212147d612e8415062d47ce0b78234901722ec40551f188c2118c2d251ef8a5214ea8f6c39323d147ae1b38440a3d30b9420a83fea3cf105c0cc821ea3cb088410e84170349478e31b847ea3c31f648efc8b70fc947768e08442a3b7045c7ff51d9919210f4411c78b104521ee3b9887b0be9475e0b3802aa3ab082411b51d384060d9c2128441045a474640c91cf917e1f328e6c8c70fab21dc3ea51cb917e22f28e4c3cb238f103422451c5882a0c628e1c441238322f445f8818a37f106c11051bd8846101410083430882038c41082170f931e243e451bb8402038c10b91b982a611163e188bb0f51087e103821e888711141ef8442a36f08042d68405042946d610185c1084a08aa2f0c0bd03fd177e2f085830bbd46ce34d83fd0b49) (ReplayFast.packedGroup 6 0x15b6316856ca7974a3c3ec436f80ce0c94322836ea43b189c93d921d08e94f2632c932aa78f18ec13953c5868629ea9e1c40f08920fd418e53c1809611ea9dfc07303d202fa9dec04904d94eee9248258a773174c11a53b78f621f7a9dac645054e09f29d9c5d50edd4ec6328806f064e440a9d4c335255b197c91f4699866a4ab2187c30f0d324ea29d7c5db0ef621ba99fc069265e0cac99f468f8d1e1b3a9d6d22708e5048e17686128243048c0038120a7570cac36753a981a20bc29d3c431089d20ae30f80cd00760bf4078882b08e54e9632986290dea1a129d1c5b50ead4e863d691b6a73f18cc240539d885e1132947d27f256921a634a88688c47188c23a45f1915a1fa42f8928ea737186c4565399864a09f29cbc2cb01894e4e9c9811ea57b0c9495e53958822087a883c37502e543ee87d910721ea0a8487f53938f461de29c8c5cd04654e3e03b9270a71b012c316847ea7173b3c2d253898ba608ca9c3d3690c3600fc442922708e94dd603383250c8a09f29b4c61b0ced4bce033832504fa4bcc091530ba6164c629aec0692609440e88192b4a67318cc23f533382ce073298ac71d0c254c4e270802aa61b03cc0155305a56a19441929102a5fb17348ea52f58b6e087295ec11f25e609f2881c83b0fda09f287dd2bd22060a7487d52bd854a0adc87952ad8cbe0a32950c5d323a94a3e9aa86cea51b199424c52718cae126292fd1f126e9479622e928ca377083495e48bf8cc61cda44cc067113122ee03c92f491730a8c95648b7840e4792459c40b237522b632292a0914f185c9ae48818c924c4a346c68d21a521fe0f9930c90ef01749b448758dca4ce2435c061262921a622e930490cf01bc999486388ae4bf2430c23b24bd215e2e19270904b18b4947421584020852116c2030459095611d825484b708ec12d42538476094a12cc23b04b1085e10082168433080410c421184020842109c201042511de22a84768457080c1154229840608a2140c23d050109e611e82788917115c245427d847a09f213dc23d04f5123622b848c8f9720943e547af904a1eba3c2c8770f09213643b8874909721dc42b484390ee213240bc87710851efe43b87be8eff205c3bf47a5902e1e923cbc8170f2d1df6435877c907321ac41c4043914e010a423c8a71095210645388408fdf229c3f747ab914e1eaa406c8b310191dee45d877a87d322ec1f448139176211a3f8c8bf0fe10b8e45682e286e722e41b9479b91721e6a3b8c8b70ee117d644085f4901321fc2fa458f90ce163a3f8c8610b1d1e16434858e8ef7218c2c743e990260fa21b9c80906e50b8e3f882e280871e14021400d8ef600323bcc77900191dc63b8800c8efb1df4006477f8efe0032997c069265d4c3e0f9930e876707d41d9531980de4c6297dc45f25f54aa612292a884af188412b52b580de4ad2085c2b1021549be22e926ea40f10bc903526388ba498a923c081248d0cc603d8330a37f081c8df4173841605ca178c24705e10a36122828c85170914145421b840e086a10ec2070439088e103822284eb090c13a4273848609ca137c24304dd09c6121827085130914144447b88ba11ea240c45d0901126622f849886f709241bd453388c614ca136c24304d908ce10482328473082411c4231841208c29abc66126ad498603f9260a70b020c916524b88ba492a9c1c02b0c0a0a32190c1b900550c6e18d83ef06414e06066811ea5430a849504557897e117c2ab92faa6ff18cc23e47ed902e1fb29aec2b726b94a8611e83270dce4a82934c5bf24d14c269848676a6fb167c2b7537b8b9e15a29bcc2450cc60a2a147c245051d214645d8850a6ef1f0c21d5375a4e616940b78532a6e705ac2d25371847a0cb413e447588aa11d213fc23d04fd4c4e11e932f065a4c4a9b7c14901354db603f8290a6d7190c2445307827600aa432c23d260d21762a2858f10ba22cc43253698c8a4c529b3c61b0c7e1b9c33b5365829e026a9b1c7110c6e4c9a147c663051d4d8618783fe91131e5c4448676a6bf22243cb535d8dd219da9add2a301394d3e0f7934ea6b34aac04b52f181024bc2286c50d0b494d5e22f80810ac6126244cc3250ca208f49ab8899115a1fa414053578d221b94367488d917222323ccc799023e1e7e45b879ea6ab22b444c533985fa187c2739338a6a71f941b6436f847a0dba9a8c1f1269f011c06253178d9e1fb440b889e913718b498b4811917e20441f447b583a215f23c9c7b511361e4a991c65726454c5611e829f26294d3634886aaa69718a434a86f50d79121e22b8486a69307c49a3c04701814c460379311263148961229224a6234c443f653458c564d0e37d928a88ff117423f534189124cfe08f87a310694a7e2cf859b0ac920a6342861305da1b4c19e40a1905222e403780a086df09f41b787e5a53e1f9294ac65100de4a5299ec3ef066d4ca632c82cb099a4ca299dc59f0ac911f622e805108f94ce634886aca66f1c6439b52f18cae117c25e92f0a66b1814303802aa667115c97e931926174c2c41c53238c5a4c8a92cc45f0caa12f492c53318c921b3a997c64909114cb6031848890fb22e443e85f4a657091414753298c5a1a22993c3a30e55028641992b4813f1a5435e4001813e00040505325864e1b3a991c4b30d054c8622a803508e9)) (q (ReplayFast.packedGroup 6 0x55cc17d8e5b0486495c0158e6308be3994037849d115955ce105820d135a26a401555678c7e185c370820b041a0914015845d08be398c732849d0cee220c93f956f2ace55c617d8e5aaadf0914105820d2ade0a4c15c8e33009200ac2fe8270aadf083410592571cc618fc122956d0056117c2fe8e6504e21274161932d1c6555b6106820b24ae398c016804900a638cc72a84a3270e19dc29a88871cde1e5431c956b03b239841609562aad70274a2980631ca655a627f8e64aacf117c732849d0a2a26f2ab2c1b10451558e1d0826eaac303b410b555f848e091419b555d8b5a522aaadd217009a5492aacc1c3038a00aaaabc5bf040216b43bd55558b0215aaa98c3a72a61554e175833caaa31ad43578612aa9f1c9c3948612aa9b499c2ed554b86ae02440ab55498c0617dc39555478ba206fc11955458ba206fc11a55438b5a54d2aa0c5ad2a6a54fe91185dc8f9b1f342ef553d8bbe054c3d7c7af10f154ee1ab809502ad0f862cf859b0ad10c263c5822c86070c241f08302aa73472c8e7842d2a2a08b435f9537821a14429bec5cf26fa1442a9ac40b01c6085a04fc6f9013d54ce20f875aa9db16e4a7655258b725492a95c403068654aaa98c63904e954be2dc91e6aa5b0a0c16a433f8b9e125c288433b867e0fd419d550f882e543aa95c2e1060936ae1dd8daaa94707040fe54798eca51e41dd94a2aa531ccc2a455278b6e479aa92c41f043d47068e08764aa1716d4a855523832254862988172aa3f10bc902551d808e030aa8dc4130eb9113620683cd0899546603d8288aa2f1b24a8ac42d0b8e1d9aa89c8b50e990e46203824d077e0e42a88c4e101ad543e0cc821aaa1b10bc901543d8c6250f435e550b8eda1d72a84c5530a21541e0b481a48aab180c2aa521586b24852a82c28307b1540e38b8532aa0301fc91d54ff868e5272a7ec719289553ee3a494790ec949060869240a9f318d413754f789e2162c2eb54f587ce0e32a79c76b019153c631c86350ebd53be1708347060953b620f875ca9d31fd440594e8a9d706ac2a4c5290a9153a618283e7071d539e318809e916b203c45a412989c204a2a72c77d10111ac635b86b10c25538e21394bf8b8652faa70c73329bf109c3b254dd826a0cdaa6dd2130dde162ca4988a2a9b319c437954bb883603f410d8191032e028c05b92bb2975535e29487330a7622f43b254c1883a5302a67c0fb299d53561db83630879534e32c8682a9a31b243b354cf81ea00aa094c12901ad53362da875aa99716dc8df821f009a03dc0c8802aa98316d4a6054c98cbe0a2aa63c5b7043d52f620d94bca98b216440783908f971f2c42c54c3904622d2a60c769292d52fe3998764a97b16dca3254bb81fa086c18e8317032e52d2a5cc31d296f0c5ca5ac63504e552ce33883650de552c61e880a903f952be12e94ab295b1d3c18c54ab84ba0eaaa54c7870de1529e2079476a94b03f490b54a38e4a1d22a50c5c90ae617b2a4fc07b005552763649212a93715cc24b81c10ad552662e585eca92f1ae43ae5469859a51a2a4ac135258d484e9098766a927204c2785491882651daa47c42d0eca4734116548da4e61caaa45c181042952260d88dfaa90f0ec4a42c3f90631520e35f8d81021a4b1aa40c3f5063151fe2c584f0a8fb36842338d92a8f71d24a3cc783118551de217844ea8eb16dc9ca546ba8d613b2a39c189043151c61e880c8a8df04c419e546d8cb20a2aa35c8470f8d51a602480c490bf217c46354678c7209baa32c0fd0441518e3d687b8a8c3014c136545f8c5e09baa2ec5b7243d516e2db8220a8b3039c08b834528af08b4833c1530fa71eac3e94f61a0ce3d84037806d1ebd3d868338f8f00d63d82833c05f00c2018c83354558c4e4f929c7c4c1271d514e02e814d012d51460b381e7009a06928ebc07923ad513e328827ca89b4f940a792a4a89705a41bd544980f64ea2a23c033029e4a94a1354458ba208d292ec09d24ba00029d6d3ad0f1d510e37e86868c4714d43115441828e4a72a1fc63b098611f234cc07b0d3150f6304872aa877191402e878d23be09faa1cc7f30609479631691e4a86f0e0c12954358dfa4b8aa01c053280550ce2e891d4a863126c341542f8e2a0deaa16c07f265550ae0298639074e09caa14c14d2539509e30e93e4a84b18ec02b8480a8470dec2fd8272a843190c2508033283f1874a09541d805e4a72a0dc035013917e630485f90e55506630e863f0dce4f349f2536f805e01749b7541785824892a0ac55909624a32a09c8890135504627a85538aa615342d2540f80a211ea0c7c18f04b15036257847ca81718b4262847ca81301548f15407806a4a72a02c4b308fd4f2616293c88a1b142428648658c962192a01c2cf0c5e50061cf8272a7ff192c43553b7870a4eda9fec62b0d054fde325802f02924fda9dbc62504b1063e9db818ea7f7059c11a53f98c9609f29fbc32d01364aac13e53f5899e1a2a25ec657097a1a229f9c6590d114fc6332828ca7df126c34453ed80ea03129f5d30909114fa603393dea7cf15042bc53e580720be493d53e3807e0e0c12c53e18a8212329efc0cd02964af29eec63904e54f6e2c88568a7b310548ff53d78c5e130432b8688a7ab06ec0b953d385420c9466b53d18c5e09c29e7c42f23914f3692488850ced) (q (ReplayFast.packedGroup 6 0x82476684e71a46332c19580af028a39ea4f3c04b0dca279c76684e71cd5279e149804b055a0a5475284e71e12279c7704ea58dca39ae6918e6b1abd3a8e2738cca9c9702c4752818316cd229e4538ec293cf196414648a7841a082c92b882f00920fc41fe831d0d221b944538e4b1cc638cc30f89e71cba0a3431e86591cd20ae4ab649e7853e279a725c6e505fa392c2738d231abe332c735c34b0a3a2b5a725c2fd0dca390c0a78e4b1dc20a3433286591e0a3c2425082b9199233442908ab89c970c9c14f8cc0914f1b940298049041a082c92b802d0526098c72582fd1cd6390c74d814f114e3b84193864b00c20db43f2827c914f0a4c106820b24ae0b041628efb1e12076431f8e8b114e4d7c92e4e8b89424e147824e6b85fa081c273861f10ea348c5f68d3311220c9c416847308ee062474a8e37058a128c7504e4b85261b943488049041a082c92b8e631c66187c4f38e5d058a39a431f956c93cf0c9c3258061262e09f2417c3f107fa0c7410583f7041a3a8c74582430496495cac6882f0056117c76a89e705fa55dc7368e631cca3974aba83390dca0c9c73489f505a21a04719849f13c5279e22f83fd040e0fdc7358f2d1e163c6472583391dd20c9c4f380ed127d392e324803b05260b0c1628e4b1e4a053c24f806301361b9c9af93689dab3b041f883fd063a08341058e8b048600ac417824b1d460fdcabb83392af255c2745cea307e20ff418e820b07ee083477b93d12b123a2c19e8339048a00ac76a957b1cda1b944e795671cd21c1c739557b88ba139c75c4ed5a7a2081c49c8e6b1daa039407588dd2b023c940ae957b0556392a745d3d10416083410495732ae255e47968ed5064e0cac01c8ee91d1609140a2802b028e1814ac0828d1e4a0a4cabd5579aae6562427395790b46082c2ce820d260a0914015957d88be1442abcc20b041a08240a2851d0a2e55f401585ff139611fcabc557d88ba273cabcc6e51e1955c6ab9820b041a08247358e6d0dca0c9c1958e5d1ca609140a2802b0a3a273a9e8d3d12ae239aa9e8c2f905fa3b52982d30506560c9477553058b4616742cb85a11cfa0c9c9274ef787e20ff418e8ef7260a397a751c3f107fa0c747518ef71cbe20bc982cec905fe082c106958909ce3bbc22e802b048a17fc76e847f098e131471f82d905322632417ce5f1dee0fc41fe831d0416081c106824324ae56340158eef0526117c273861f00763bc44e1895301c623dc9828a4f08e602ec4178e3f0f2e55f2982c49d093e3bd41688e3e9d470fc41fe831d04160fdc10695791d46141419b93d12b22090c92b958d0056117cac98e5d1ca6398c7328067260a127424f8e6905a238caac9c2fd2b2a55caac8c3f707e20ff418e95790a0a0cdc751820b041a564c17e95912ae600ac22e9595ab12139c77083251d05564e72e8e531cb60c9417d9572ab230fdc1f883fd063a55e428283371d46564410382fd126e17fcac484e701ca236c28b851d08fe272c3748f08ab230bf4ab986070bfe1bf44e5835311b6563e28b8682a7a355e4105820d05264f4417e9573069a5634ac1958f00561bf44e5558f8dfa273aac6c20b041a56329e8c2931cba0a541508e5b27a239a2ac6c271048617f4015558b884a10faac4c20b041a27044e1802aab0f561c14a82ab1c79561e763829f1c75560eac182ad05423b1aac1ced3052a3b9a751c3f107fa0c74abc820b041a3ba4751802b04863b5414a95831e1613f478c86511cd6090c76a82f9131a081c49b80390bfe270423f80e50936236c94e80bb1c95560e77482431daa0a5473594550fb2477cac184fd1e31560e328806f2b053a8e1f883fd063a55e47748e6b08ba117c7858f19007619440378ea31daa0be4313829524f61f648ef9583a73214147454ea39dd2117c78c865108ba3c2c01d85fd04e209d41498ea31e4a0b44725814f093e4a72751c2931dd2117c78c806f0ca21174785849d1d46560c41c8488ab0701bc328820d04121fac9ba827d1d160c8c797c15d02893a8e22e8f0b08be3c6424e866905263ba4037803b1c960b6c0a7839f0742026c7518f2f0f1e489c311557984160834122802b08ba117c2fe95791cd63c2c78c803b2b063b54138829305860b147258f25029e128cac2c6432539560e22e8f0b007617f432f820705f2270c49c80e52b023c9437e957b05260aac34384d31c9555ee22e8f0b0c4e0be401d845f1e32263c1658e4b093e55eaac0c8dd08be3c6422e8f0b093a0ab443089bd131e1f8405d87951c9655f6031809aaaf3117422f957705f618844e195791cc63994020957d1cd21ba4321849d2aff0ab49e6d3cd10c155f62cb82fb138655e432f83f10dfa1d7c9fe84cf1ccd55e631085fd08be117432f83f10b2e00e42738f052af23c2437e8f130ebe4d0c9fe82930596126c721957b80c65132abcc2fb08ba1ba44e786ff1e2555de2fe845f08ba081cabb82fd138624e427380e51d9a3c1446e827105860b147218f0909421ba44de8521139d55de10582071cc6399472d861f04e20a4c16082c3058a39847198e69006a128c03186e90c8619dc4438795013a07440ec81a11ca9559e1f883fd063a39ac72f820b041a39b4aba82452ace00ac14982ad0bfa09c472d55759cda39ac30b83f107fa0c7472f820b07ee083472e8339064e) (ReplayFast.packedGroup 6 0x194c37e86830556126c25c944d00c63c12274c477029e0bf4417802d07e20ff418e820b041a13a435682931056495c029862f04c60b3c41489bf09ce3bec7708e9b03b2018404b878d23be4c6c39e8f10937f0a4c32983f10b2e34cc3ae86fb27fa126c4df8e951d363a64030861f07824eb404b49bf840e2fb4448c1891ab120ae01683f10b2e3b1c030875f0526053c315882b0ca61bf497186831d9a126c30f84732546026a415c65309ce50d476646ad89d211dc35688290c564d0c76d482987e220962cb875e8d5b11dc1f883fd063a082c2cb820d24ae18bc35688252ac61d7a412c2fd1dbe3bec14f8ea28d5b0bf415a882889d30bf423b882f07e20ff418e820b041a13a415a86ad104a495c317882999964d0c2738f12904b194c1468323056a0ed40a782fd07e20fec77b8edb0f224d1440283ab06d20eec66146ad89d211dc329814f05fa20bc01682c50a0a39ec06686fd0d5a1e3c3cd80f109ce4b8c76646ad80ba0ad4016809b13ce514a274c4e9058a0b2476544e988ee194c0a7882f002a005c1f883fd063a0fdc34c828d0d5a18bc274860910511c2e273882a8d5b1bf49fa8ed089d31a6432980170416083492b862f255e13a47408efb09ce4fbc41544e987f616841478e4888ef20bc00a801707e20ff418e85a30b3a0fdc2cb83fb0b4246cc274833908ee0a4c35682ab05720ad4448870b1dae3c9c4128f0091230fec2d08e5b1cd23984412c62f0cb20a3c76c470b8b2e168c417859d0b4246cc1fe83f709d20ce423b82930d5a0aac15c82b5104a0cf40168015002e0fc418e814f0e1622442738ed491230bf409a8ad68e171c2c784861f10ea139c24f888f912220b4239470b8c92115c17e86910cb2223c7658efb0c5e187c43a84e70c26222c4df870b10f5223e32c83fb0b424984147888f0c5e3b663098e49aac61c72447c59d090616842b78ecd1d4e3b6427385431ab5209600a801707f6168402b8f0b1da51ab623b829307fa0fdc27483390b2e16742d185a1236620bc00a801707f61ab44478465104a0ab47248f0b8cb218b414786130e3a131497b488f8d5a38cc2748ec30dca1a441918e4310ea222c44a9331111d1ab61fe83f709d20cf409a882f009611dc76186ad104a0ab41548f091df60ecc78346ad87fa0fdc274882f00924f442cb85a3008e1b94348847706720c8c1f8831d0b3a16843568e5b10ea222c44a86cf0c921f5c9c546ad8dca0a4c1f883fb055a1ab42738e691caa134c32c92f7100f39bc1d88535071234d2356c61f0d221ab444588950d9e18f4995447789d220bc016880708ee209417d862124f61f6444a8f0b1c9a012c7864f0b86460ff41fb86910dca1b3c324888f00961f5c782488f87fa0fdc3eb8e4488ef0fc41fe831d06460fdc19e8477111e1a443728e4b1c6621d444587d7112a4cc47224e4b80923ac2447ce4d00923b5a23bc61f005a081c17d927b0fb21f743f08895111e20b47858e6d1c9a139c0238bed1996392c23b4f0b8d221b9436788750c9255a2749d249100520964128057009638ea412ce4300923b32403c3fd07ee13a419c833d064620bc016880727a23a4c310927b0fb21f7444a88051e160db437086e90dca3c9c736865909fe3c6c031944d093e3c8c4128f0c9e170ff41fb8323029e39b43eb86910dca1b3c3248e64900f0ff41fb84e906720cf4191882f07e20c74105820d24ae201c0a78e6d1e5a1f5c34886e51cca192403186cf0912227641c889c900f014c106820b24ae0c8c01682091e163c643728f251e5a0bf41b68803100e22343ca8875012e3a6c0e881d31e5f4bbc7554f2d9cc6127cab44f258dca0834105925701361e3c3c68791244e49fc402836d05fa398c72a861f0c46399c737956f1cd20b1432c84cf25ed3c667368f0d05fa139c6a04f0b841a082c92b80632ad23c2c27f8f1a9e171b9417e836d1006223443a8ed589fe3c12749c02d0b4616742cb85a127a2396c76b814f0dca0db44018807111a1e5443a8ecd00aa3a4c4538ed5012d229e105820903a2074c0e38ea689d3229c2748eb09def053c01685a30b3a165c2d08ef70136018c02f938b1d4e4bc47684ef7829e00b42d1859d0b2e16844f39453012e39ec76ac06309fe4e2a4f3c1d903ae3a4c7688ea700aa4bc4766849f1d9d26ce9af809a89d3279c45384e90526561c15582ad051a196472444e993ce38e44d988a71d861a449e886e50c42095c3ee888f0d5a13a44028ea5029e0db4194814f27a20fc41fe831d041a082477b8ed51cf13bde56e820918d2146c6b38ee98b820c224d9c9e707e20ff418e882f114e3b0c37293d10b2e16742d185a1236600b472d8e330c420aac93d87d923be3ba44d98e5d00c221924d9c6910dca396c310802d055649ec92488850fb208ec00a801707e20fec77b8e690cb20b2473089b31cc61154785887b0e16184c315867d1cde0eac1c28d3a9e17191c3248e711cca496473349b39cc2396c11d8015002e0fc41fd80550c5a39541d4861307061c2c4d98d1b0d9a21ea77bc63f0cee12849c28e649dd30fc41fe831d041a08246608cd10656394c76ac51d0289279e4f38e589cd708341048f2e93cf20bc02583f107fa0c744538ec30dca4f44106820913ce39ac12b87dd111e201443a8ea51e5e3a0a752c32b02960db2735c04b041a)))) (q (q (ReplayFast.packedGroup 6 0x180497143879db638cc0038eb51c863934381862907fa0fdc71d828d1c7a0ce41938387059e558ca018e4f1c6e14d46928da106b2336a1c3c6290e060a3471e83271ca21d3c72082431c86393c923925900a6098c71b8535070e35ba92cc7030c52082c106802b0c161af2923c3f107f6517cac6805307590a3632c828c9c77393471d92469c8f4fd472352479052391a71dce3b0c7a196432b8e3d2b0e3914193806f28aa3c2e8f0827c9db7001c76d934b1e153c9678a849f1e0d3c8e019802f1cb53c4615594549e17072475f4edf80a654c276dc1c91db63afa745c3fd07ee3a2a76dc653000e1a5437c83f107fa0c5c31a83f70d0a0b14745c5051d030cdc36f428d858a1a120e4c00707fa082c1f8820d03920a346199257062e3c92619c4fd1866128c2508e809867391424e8e42851b072424d8eb5000e0a3461984a309423a2c4d98e629d173a2c76d89b31e193b6e27f82b913661b9c7668e8305f2509c7498ea49d1726cc7824c33851a072424d8eb5000e38cc7268e3b0dce0be415694270fba20147528e3509fe391424e8e43136718cc23c428d83923ad41fe820b07ee083492b828d1c66393472186e7093a391427f8e35067a052c19589b305260a849f88e3c93670834105824308be00ac10389b319c2301412f8d2b01da366a4d9c20d0416090c22f802b040e147455d8a9315ce097c23bc0ed15990a36106820b24ae3ad41fe83f70572128c2508e631e1a3c140a7863f09fe0cf474180cd00ba4af47458ee083933ad471c82b9186611dc017814f051a0724ac28eda83930a3471c8eb5186611dc106820b24ae26cc0a782b907fa0fdc27f87d703921e343ca91df110e3b7c25b8f111d1a21dc77586651e153c4637393671b260cac7414f0b9d1a21dc91f8eea9dbf3c8c9b38f069cef017402f8e87248e39da0e4c02f24ba4dbc04d81d11d0e017c0e48e769db7053c017820d0416495c15c82091e363c149b388870f2a497404d88cb83a2017c0e38eac851b38e475a8c3308ee053c017820d0416495c0038635048626cc15c82070d2a3b6c74084550c36141427e8e85019a01749b7878f0f1a489c3cd91df0f3e11d443b811f1dc60c8c35e865f051a0bcc12f825d01de00ac0d38e9d02fa062446587749db738e475a8c3308ee053c7854477841a082c92b8eb51cce398c76d84771cd93b6e106820b24ae398c01a861b1d6a0ae4373863f26ce3b6c4418e6524fe4cb223bc03508ed30ce75a8e3918661b9c76f8e5b1cda00cc23bc4fd1cca3c4423b4f2d9cc63c96319809e9e23141476c4edf9d6a30cc3738e39057200bc0a78f2d09fa3b0a619c9b31d6a38e415c8edf005e053c92c8f2518663c447684c3387e20ff418b8207096e30cc6ab80ed1c39496632180631dee026c7688795110e19dc9b486151d9a48b626184789dbf3ad415c8e671cb618740198edb1cca190c03193ea9db73ad415c84fd1cda3b6c31f81470cee4d7c76f51b383923aaa796d5851e4b0ae42d1859d0b2e16849c594472832018402e8f1b1dc64ea47424f199e0a3bdc7664f118572511ca0c805d1e46143c7434edfaad6026c0e8805f0392395a4d9ce391d6a3b7c4d98f01829e39624d9c0070df21b8475a82b90b4616742cb85a113663c04785938b28323c6a785c02f08ed3c0672d8e651def018ca1049b3800e1be475a82b90416083492b8ef71cc639b4732803526ce018c4d94ef7841a082c92b86e105723c047868f1b0c863bda780c02f041a082c92b86e1057218fc77b929d1e093bde0179369110e1e5404d80631d753b7e71c8ebd000e1be428e8edb89fe12dc75a83fd07ee0cf476c8ae5245a4c1276cc14d029e394a76ac06f11593a8e066814b267d3a6603493409d2b0ab4a134e8189fa3c12724c0630915356634a92ae8393082c104855903913556133831697d7018c0308ef1244a3b724f3c29305760acc77694011d9126fe31984c308fd224624d847e9113082c1069334905f1c0c9fa482b8e061a2a414c6290e06133c34148078c5a13249f948038fb6025a003c0071d6913a65f580e51aa911de15c9584800f001c760417780be074c04b40079d7a0fc41fe831d105e11dc0038e3902ee012c75c804705fa139c27484e709a213f46aa8e9d093a3a8432986fd27fa20a2274c4d109fa3554274879d9d76127475f44e98092011c3ce865309d24bda3cec20717da0fc41fd83b1112234ca274c20717da011c02483f107f602c41698b67075206046994177805a38cc0258049008e398c9e88e5b02ee39a4274865309a61bf49fe44e99caa396c73183f107f6201a0bbc61f0dd20ab44309249110a13f4732849d0c8619da003ce5908ee20bc016814f000e13a40bb86ad0a0a3a22356c0630dd2185c15c84a10c86504a0bbc06308ae053c17e802d019a1ab44018f0900ae01547698ea104760aac12b87d90fba1f843b8879d0f2a03bc0bb80969007053c24f870a8d5b1ba430b82b90942190c444936e89d300b427e814f05fa3c5c37482b909d21f9c401836d064614147429375255a3b8a274c6170b46082c2ce85970b420834913924904ae4e2c92b8f0509ce128c239400789d211dc4178829055618849f287dd0f3a194c0a782fd005a18ac35680f1000e513424d86fd0d051ab601686ad098a498a39ec65328691ab6273862b0c42) (q (ReplayFast.packedGroup 6 0x72275bc04f1d6d495e3149256a66b029c71c52599d620acc75f524783c602fa75bc635062609c2053ceb71d6601d405382931d6a001c92c92469d6f029c75b829d1d69029e05381f51d7949661899258814f029c415c00f008a001a053d33502be001c0538075052620ac58a53358526031c05f84d109a601d47728f2105423bca0c7c6250712063a955c2cf097909e614f832503ae514c9558278a6632b3c0768af4a65b18dc916531fa3c249ea971c051257d4af61fe83f1040e08340818107009e0c62952c49f091149de103820d021149860268100a4bb057c02280c29e63082c1068245010600aa665c62700824a9493d4a8f99962a3a78ad1df04f1332e66580e317b53c1e2e3822c9df7474421f4e93800e003c75f84a309423c144df8f149ce73bd42508ef09cd7128c7834e4b81064fc2664c7f9103d2c5675a8ebf05423aca4f1c9e31dba0ae477349e3853e0a9c77a49a19d2a264e749836c931b139c691479d864e4d4c43241c98e061a12057c0071d6a39640a5814f1cf201c471c400783924b8c003409f88920e1a003c00707e20ff40e4898d00920c5c057809f12661e741498eb507ee39647618993067a0ce427f82cb262e26824c9c0491d620be47358e7902960cac58a40af800e0724499879d131a01241498eb50c5202bc37c899313433afc72c8eb128323b0a4c9c007015e1be41f881c9131a012431483fd062e24cc3ce82931d6a0fdc98b84ff0fae39647588ec31cf20be40a5832b1e6102be003863107e207244c689330f3a02bc2cb85250eb617ac75e498d841608344c685fd0bfe00aa4c6c007039224cc3ce83fd04160fc4106898d0056182c4c9870305a23bea4c9c20d04162634015860b000e264c35e87051d89264e72c820d04162634015845f000e0724499879d05263ad42d183fd07e216741fb82f3062e0b0c16689a113263c14770864300de49744998ee10a0a4f7c74149a188be3b9c78b865100de268428293df1d11268622f85a307fa16741fb925c9327117c1fe83f713260ce4735930513c612747718e851e364dd437387e51d49264e22f83fd07ee1be42828337132612747718e850c8a4fa24cfc0672579264e1f883f714b2278c1a88449146d263600381c91d6a0ff41f8820707ee090c122860d062e1af404f8705067239ac9829573127627940768e72926718cc02584c708fd1e7693081c91d6a0ff41f883f70f3a090c12283172b06263449982f9132639ac28283389327091472e83f72abe394c19289929267081c49982431cb603b44d0479da63e0fc41fe81c9133e012418b927724c23ad47258e591d720be474a87dd100a3af42688cc90f3a13f427f8ec31cf21b9c752531f8392267c02492771d6a0ab4758499fa4ee3ad4106820b0056267c150888926563aca4cfc45f24c20724971899f262f1e7475c52e389a23af293bcebf24c3072400385a307fa16741fb86290e06134c34386530cb2195c92ec3391cd6144292cc0492b193bfe73482f91da5398e77f8e62a4af1c0434252479d620aa475b4f31962a55ca789c5a30b3a165c2d08e6505f24e2a788ce89064a3b9a780cec7064a39ea58acacd015e330256acb15153603b456a4a8f951e2b140768ab89dff0be47664efd87fa0fdc1068209028a143c19c4efb862e1af276dc803286d3b4614f931e9c9f0f3c16a4e4d8c521bd493b4e478b8e523a722c09b2556219271ec06126b2219271ac161157538ce105820700a60e7c0f9819e851b0ad477f41c983923afc76d8eb5000e0ff410583f107ee08343148703051a0c5c1218e4f1c6639347238ed11c8a1a1412f82c5005638f419c832728623a8c4f18e431c69391e444825f1c8d393e7278edb0b46167477d86570a213bee72783fd1db60fc41468317000e1c0c3148ed11c753b6672e8eeb1dc63a8c73e4ed18486082c106845f097200ac12f86869c9f0fc41fe828d062e001c38186291c9e126c345825f1d9722243414e9f805e00d47314e4f89fe083410583f107fa0a3418b9257000e1c0c3148edb1d6a3ae475d8e59006a018c0a78e9f10761e5c04d829f056a3acc75b86591c9d3a7e76184ff1d7619249964e8f9d72127c75d4e4187e20fdc2244e3b8b4616742884387870e38dc5698347162538de1a1835115b90e1e566838715d90a3600387030c523b6c2d183fd0b3a0fdc35e8601051a1a1434182c909720ce47218510870f0d74571428d9c82001c71b83871d6a0a34149924724b10a3600387031c82083410586290d7a182c306802b005a180471b83871db63ad41fe83f71c760a3402983390d06126c26784b91c863b6477e878f0f1a489c93f8e8f1d3e3c1a747cf1d1e624cbc7474e9f8c463a7a71dc0070e063904106820b0c521af4305860d005600b471b83871d6a38ec24d84cf1da23c0426784b91d963bf43c79249276e3c3ca2a8e6e9c83083410580070e0618a435e860b0c1a00ac01686011c6e0e1c76d8eb507fa0fdc3a78e3b0936133c25c8e411c860ce41468e4f24b23c447808efb1df93c4672d8ed71d9e053c324929c9dfb026c0318f149df739cc3c792491e223c4a765d2591cc23bf477d8ecb00c6189ca26525985560ad47654e4f85921a12721c20d0412145c0a24e419c7612e42ce8edb0b46144271dc0070e0618a435e86010d0538de38186290d7a) (ReplayFast.packedGroup 6 0x29c760811d066a00b401a8033040e08340848313273e3b3219ac3350912051c95f4489866a20c404c8ec1040e083495f815b02123a14179831300ba3b3c04d87db10c10cd676086950912013c007809905e603ec19a924910c23ac219ac33510664dac75d4335841a0824031806100ba3b8c742833502891226027804d00a202641038209020e051c244878f01360004031805f03a24bbc756448981323b0492484891d363c6476686e10c3a096435e83890c623c3a244d249244e0264760861b08ea20c474e8ecf0c46096478e837d030a18c4000872b0d7a1e5438886e1110e3c7c3209368823b029c08e81470be23bc403192bf005a190c04c8207009e3b2408382f3091117c60a38099040e17c403186430ee64afc083802d009e0bcc76b848990c24a0424447738c86026410386e70ee64afc083802d00a2013c1798ecd0c3a4f323b9c64300c602643b993668be302641038f1b257e4b8c083802d009e3c141798ecf26ce06ce9268860823b029c04c820b0412047412281b30be220c478d863f0dce218c9b388870f2a026c000805b1195218e04c8ec104160834782845d00a200ac431805b283d20c604c95848be3091404c8ec10416081c106802d000600d401988310dce218c99f85f100f600ac22e86191e31218e2d182070b3a165c2d0820d0c324e2a418c207041a186476b45f1840e083430c8e7a8367029c04c8ec1040e083443b802d1061047605380991d82081c106811d0c8a06cc77885f1253a20c60198ec90c330c4c08441b3836604722f8c02d253906ce761864500c2026419386e70be2219208ec0a701323b04103820d1dba3b8c77586e71dee3b1c189804f0211029e04c8ec1000e02bc007805b014e047403d88311d2606cc76e8e5d005e026c3ca888713ce26fc77241b38132001c08e807b10623b040538e9310c601e402d80af0c8a219c74f802f0062397c7328e57036639b472a8ed51172186473093631cdd219e322800700b602bc04c809b0f1a477c9da8867064e4a74778486781321914057929d1e35218e003805b015e3bd47348ee71e4e00bc72248318a0a0472146c02f1da106ce7348e571cba39c42508866823b029c003805b015e026408e81b31e2e3bc47428e65019a0a349b7878d23be1e7c9ba8ee3023e0c8c1958f1b1d8218d4003801f0d2a4abc37c8554851b126c251924b1e0906ce003805b015e02640d984a10c86507432184a10132394c418828c8367001c02d800f015e02647608ef51cd23a240178e3301361e348ef81b31d5e01fc77385f38ca221aa0d9cec11dea3a247348007001e38cc7518f27015e029c04381ab010a197c0d983230df24b620d9cec1001e38cc02d8099005e026c3c6879f27010476053800700b602bc04c8ec107fa0fdc10492b11e463a4c04d878f0f1a492493f886308ae17cc1918337067a01fc141811d1dea3b4c7348e891d5e08eca2682f9019a1dd42f78c490366122a08ec457015e001c02d80991e46026c3c6879f24fe4ac4321848b10d239ec72d8ea7019a04740d989970ee121a6057800700b6026404d878d24fe190c24584570f3e1e3c11d88691cfe397c75480cd0eea06cc08e48698132190c7609447280e3cb2431cf171de23c4c4308ece8be717cc05780991e463b040538e932b0a001c04382d9050e01fc057805b01323c8c76080a71d26026c3c6927f0f1e492400e8ef51da639a47448eaf28aa513475188631e1218947938f2b10d23ca2719c4a1093e3c844df8f088be7029c2f98e3a97d739ec9978ed690ef39cc7788ef51df218fc94e45f3814e3c8c05780990be639cc77895851de917ce0438ec10df202bc04c8e35256202bc043816115720d1c56540a7810e001c04180a705b20fdc03e83fd066e016c00780991d8213f425785f31dce3b1c76e8e5d10ee3b82257c4af267117ce003805b0be63be47938ed71cda3c3443bc4a3288d17ce79192b1000e016c05788770fd61e5404d85f3065a33044f18e6309463bfa4f1cef509463bba43bc64b10ca09f41fdc32d1cfd029e003807d0106020402d80af010e026405382db09fa278c1fd8ef91dde3b7473f8ef51cbe128c9fb43fb81320fec43b8e8d1d1239f49cd8e8290ef0a343c6879523be221c4f3887727fe3c9a4f3cee71dd64d9c77049e3895e492a1fdc0990936492c74f85f307f6128c7358ee11d5638cc43b8e9b0fd61e540bb43fb9d3e3abc7738f1107f517ce74484a31d050fee78a8f210f1a38cc0bb8ea0851b4dbc72c40a7814e3bd472f800700fa39fc0418edd00b6026414693f709fa3be2146c49b0946492c77740a7800e01f40418099014e13f498240a787ee001c03e83fd01060cdc05780871c6902667608293014e4cd44f192591d6e001c0418293014e4cd492c8eb7000e278c03d93350b4616742888695014e0a4c1fd85a113c6197c146942d13ce0ae41558f171d123abc769845700c6053431a8eb7000e39a400f800f005e03349578273073e0e84750871d03a6058c9bc8323023e1e843d18775106a1e442f992a501323c2424d924a93cf029c1498e731d523bc477a8beb0566190c76484890c6a3adc41d8007015e397c3cb800f005e02644f381d31d2d0a3614682bb05723bb2146c28d1de9072676c8edc814f0a4c41781c90cb2029c71c8ee5053e3bca0e4c2930c52))) (q (ReplayFast.packedGroup 6 0x3a8615694189d3f0acc77b4e9d8082487274dc06727310dce120837285c708fc1714e97881639ea736c5c71cd920ae03b882a9d2701bca274623807e188a748c1e52a013a3e20d946481030204a0a4e8d85424dd2745c43125f93996372864906561a4436748818ba63992434c63511010e761ce8868905318dc4144e898826542a743c5b92a651336266938c9d0b020c9464e81885a473c8e58e809d0710c4aa24e818b8e39b4115872d035615a273fc285242139f6a7a83009cf716ccab04e778b664ddcab04e758b6610fc3e195609ce716b420485db24465572738d24b26fe0c5a737c2212ab60412736c42d0ec939ae2e184270e66470472b4e6988060d6c21d4e678b6254d2465c5b311953996219814304711986330855d0931398e2df85da9cc3106ca654e5f86ea279a72ec0fd2a1d396e43685da9cb316f42d685da9caf0f1c2214e5587ea0fac18c4e53845a1f4c0aa4e4d8b8a06c41154e4586a24a1271fc5c10bba49a443686bf239e4b1c086822c9c771dac9154e358ba638ce09991d49997176c93387649867109c364835124252fae27985dc94ff0fe41f6825d0631279e19c833d019e527a4f1c415290a0eaa4cbc07b0521232e0728216917316ac2ee48a780ea0302440c04f062609d243bc6311ab121a60b4942e906301849da482b89764972414c05509011dce020862708e9190631694048c33186432082b9054e4052320d023053e407230ccf411e860a847a4411d8416083408e41c987120962053c633245902961e882d480033af430c800100ee20ac3208006813f030406181f505ad00060008e3910561dcc053809f1d820ff41fb89330c820724003807500e20cdc41480a51d6920a60388e78814b01d498b8eb327a60c940528ae48ee7027c75f433580de20c213ec06f1101029e2688618813f000404f84d51c71027e7608629014e534c7608e4d014e000404c83fd07ee0ce413e83350c3201c49828773013e20a4052868a905302bc1fe83f1159a2aec1688316813f02bc1f883f705e61a2c05282d3013d1dce19a800f0c3219060af92be8c33000471c45ef8082189c93d43359d821dcc76080a70c523b2a13ec5a30b3a38fc32085a30b3a01c428840a78e063b02000cec104fa029c19a800110523a3a0e4c147257e02ba053cec1000218a438181c90cae029a0e4cebb0002072401780310bde3a7c72a889b1ccd17be760800104fa072401980350c5217bc2408ecc8bdf3b0413e8207041a18620e4c27d03924afc0318099028e026c3c792491d824a742f7927705e60c4c93d8eb090cf007c95b41c99d82000400381c90d2a1bd4329886700f63a2a433c6530d2a1bd41fe83f71d024e9416292b1269507260318099015e026c3c6927f23be3ad476080010c52219c0e48659253a17bc3248e6d289a2fac16286850e023cca0e4c48303924c14a27486780c602bc04d878d23be001c03d8ec310ca3aca414c4c5267109f613e8eb48be31924a14427d9d7a3b04000827d0cb220a213ec27d066a3b04000809910d2003c00380511dc23b8c24f802d1dd617c432494291cf909f619a800f000e014400080991d8209dc03088671e4a21a42f8930510ee1e348ef886504fa194478d4877805a026c0a68e8690d31c0c34a86531d15219e13b83351d821dcc00048318ca2440a3b9c00f0b46167441486530c8314442f8c3fd07ee0ce4003820d0412056c0a244b98dea1b7a19ac0010cae0cd476044af8c4e4f8a232c46514fe060c54a44658312061453c43fb8cae0cd63148703014f12e43414001810e026476083fd07ee029c000849b26fe278c75f84a1094639ac7828335001e00b40268c331d363c3427f833d1d0605341fd8e3d270a3b821fdc1d103a646ca19ac45f01323b04103820d1e624afc0848ee102b60bcc18986451d063b34435803323c2218208ec243009e00aa000c0011d7d016e31980510901000605380871d82047422f8001005a00d401980311e62119419a4001823a13f4053811d0002117c04c805b1e620144026804f1dde3c3437385f1029a13fc741405b814e0474000805b01323b042328ee10c8201847778e83029a0fec04d44658c6650321fdceef260a20c202dcec10132003c02d808300fa4afc0a384af01363b84a1d8e828003047405380991d82081c106846500020fec007805b00fa13f495f8109028e0bcc189809b19963b24780883087f7047427e80010c36119408e845f014e021c04c83fd07ee0ce43b98edd1df20184433804f05b23bcc25b84ff07f6335a433c0990416081c10692bf005604240a3824305e6332c76447738c824c143b9805d1062218e0a6809a90631e343ca91df110e4ed44f347739cfa1dcc03088ac8c83056c77e4001823a117c0538f31009a000475a814d0c8213fc73a464189fa117c798804f0cca020c30d8099029a1dcc418863f0dce2214443938724921e54320809d09fe39da000c099023a117c79880a7009a013c30d800109fa0ff41fb8863067a4e12431c483021a1dcc9b3923490631dcc9b38eb48ee7168c2ce85970b4213fc9274001801e08244428887244e49243ca84750136000402f81d10c824bbc74846418912229a2f8c2091d9a3a6c30e8f0d0c7e19dc4438795000205dc0e88f2e8913061412c43359d9a3a6c31a8eb7062609d41cf82da823b) (q (ReplayFast.packedGroup 6 0x1d7a145ccf72b260f34acd8bbb29920a2a5ddd59b2b1a564ca548eb5281a0f3420a88a52b3a4d7c3a78393008e5064acb428bab1a09dc1458f051e1219640488bbb1f355676ac9959b2b1a50341e688a526be099c022831a914b3d9c452809116f94d7eac98147277e4ee49af54a9a81a52a27cdd58d16fa3e6c6d35361882a16e474394ed07460e5c9b08222aad73e7c891829922090e4e20a83932ad5566e71d940dab260fd4223940d0d725634850540d882a50343ac5593a40e564aaccc41504ce50d28b7c2e50cb245bc7905597882a099ca55516f882a4a2c9d2826906312eee5dd86c922dd564e20a948b2b25565620a87290d761d62ac9d4f329e952ee32a94bb0e6d56460728212ab1b0d2c1b28da6ab13166cac3c0f701ad561636c833aab074adc9c446b18d621de634d861285c70b8c3bc5345885a171c9a29514ab033d9c7b891e9055a0e4c7b1557d8e6637e2abdc58108ce462aab5c30d07fd4d7e9af83cb079a55866bf95612afa01c47ff8117192d4d7e20a83cb079a051cab5957b062e0c6c06a8d7f2ac255b47ff93a524fa4d7aabdc147259a55a4abd8d7eaad710541e683cb089e051c13380bf2ad655f64528cf6aaf72294ab0935f1ffd22961a588a5172d55e60818316aaef08d403c91d4aaeb10540ce80ff043555c605f9569008e086aab7d07f20da424c84a92b50c4e20cc924825aaadb41fc7ff832d213955ae66f8b7d01223d947b382a106ca3dc43838da6aad3011405f55678b2216542885313a6261442ab2c35306963462ab1c0d5259a0c72ab0c34b19ed557e1fc8316aabb10542248ddcaa670114060541da83a3e52a98c0712a1602faa95c0710186542e0088144a9eb53d46bf5501a5de01cc05f54f59bfa473464b506ba9ea0abc151906aa9eb3d9414b8f62a9a3534415282a31ee1534684382bb1ec9532e21594bea97717ec342439987320ffa8e6c429239952ae0228316a9531054227549f80f203524f1c26913c5523e00981cca91710c4224548580ea4caaa32cfe71f32052481054598032040aa27c07505214ab603a92aca4731afc1728433247147363648f19239a5452a26c3c72121511e2e18ebaa87737f43378de6a86f0b94a024edd8d6e3b72a02c433280950d607f8316a863024c0f05427a6f253249c282892a3201fc9be5421a6f24e14144941f80fe15aaa0ecf8905363ef2a0cc3f907613436a978d0ca82b0b9420c86b90ebe50361d083189a1b3434a06941386b6351aa06cc1f1a1a3c442138441280f206c3d69398a80b1b6491c53818e5a39b2788c40508062fc2686c42727020d8468683b5079e2f7c202843f10361eb47884d0da7020d9c6fe938106c2109c0a3936f17be343420288cb0f5a206c92c843ea8034adc8ea53ff8ede42829fbc76f21654e062138c1f080a4e029f9c6b914fd4fc610b85b11be93b9e20a8ee707514fbe12e831aa7d711042018d46a7c70bb434d4897912e4f7e44686aa99933324a9553d3a382399a9e8c3c517bd4f3620c94aea76b470446553ad8ea247c4aa753a9a3e206a29cfc0e31f954e6e3389098a733351c7338df4a717399c6cf538781ca46e29c0d1c1249d4dd62d88f16a6df106412e86b9258629fc0cd83a8a6c710144654f0b80d63c2a9afccdf022e315a9acc07100f207e2779cef311914d4e0e084930ad5397e1f983f91cbd4d168e6822aa6831eb41ad9340a6870f1422153419036110299fc2491e5d4906a8a92411e0d4cd60df8880a62f0fcc1d453079e924282982c2e907fd3c662e38f188f131e240aa4321837a0c82971c07101854b5e5e6811718054ade09f92d6a56310a411652af82824c1a952c20b06ea47a2799c13d1e654a36133819b075d4a0616b807505b949de3fc87c6a4b30f1467b524f983e232c6f7523584ce4b02916d1ed216548ae966800f259148760ca819d005547b61e38b96a3831f0c22051b3a3a211025adc3c5078e2d6a881c423084a31e2811d5590469407634a8318a02b0f1c5be4f49869e0d9c6d3412387f20fbc1fe81229e870fe41f783aa9e6704dc0154f31832600aa53bc4612af91c761bb871c8f7f1efc4104a7594ea29dc309469b89be1a6a797c37500553cb6a54881e9e570a0c09e833a9e530d841ad8cce8f131e244104f2186723c8419e4123a402048c1ff4f27884a325a792c34f06b634a2791c4231afd0a3e03d828e9e4301ec9954f1f8442087c02692c89e3b1f0c2214f1b86ee0ffa78cc11704593c5e61f88cb1c493c562fd85f70e753c4e77383b09dfb105477e4f119a1a232c5ef4f0f80420732786c361069e337a784cf6720fe3c1603a82889e030b9420a800123da0c5a77fc26706353bf618c839307fd3be620a834f06ce3bdc6d3825d1db13bde1b083671a313bd61e390b29de7208c21f4ef1821a4752777c25d14fe0ea2776c8231cad3bae13282dc9dcf0fe418f4ee58da21b543094ee3882e087a770c25d05b93b7620a82691db30b9418c4ed781ce552a36bc48f0ad51b4e36986d70c253b4e21494589da310aca7f4ecf85565132766ce5d297538f614f8e3c84f3018413c4ecb8b5214ea764c2ad288d0dbe150836e9d8f18dc23c4ebb885653420e4c625039138de1a78e369d63018c9524eaf8b8a55920bbc03102ed3ab60a5870a9d571024a454ea9882a52aa753c03d286d) (ReplayFast.packedGroup 6 0x56bc6a38fd71bfa1a9c6f755bf828e54bc04c8106a91f56eca478104ab0b144424785248247174c8f88122a80b1a5c288412388665014ac28285024556f600781a0ab7700640078104ab73009400b8100ab6f171c216822a9e0f10b478355a9891e4df2455c8ab00920ea2ad3d5a71ece051c60f95a9273d56d69779278a3db47b46ee55b3914a56c620692b8ab0b050cac255ab8d7e043419d556f86ae3402779cef30ecd55861759510aa6f091c12283388ddb1e1c37648ab875254dc13847fd8ffa22aaaaec6db0dba184aa31c8bf06754ee693a807f066d4b469688ccf06be3462968c35706ca359a93ad27506792dae2c09096969716542708e6e914b2d2c04c9463114a485cad78fca914b2d2c4528b6b0ede106404c8147020e16e4a928f9b87462ebe382875e96d702645a594632141229604c8b4b28c60df40a383cd07962dac223876b114a031c7828baf0936485c7e594f5277201cc9df8013005a012402581cd091e4b44ab748a5914a33da5d7cb4b088e0f2c1e681472ad25574ab04b6b96960f2c1e684190132518c75495ad175e2dac9cf95aa975f0ed45d795ad1f3556be9688bf101ca35727cdc147089e3d9c7e584311f36045ca988ffeab5b051c0834ea99d523a1aad5cb3901222f7aad4d569008a00640804b6b96d6024466755a7972e024467b555da77201ccab45463872e0f2c7924cc999925692968c0e325a12ebe6018d2916fa337c6cf80910306399ca318bae9a1b1eb4a9a4b4b9a1a54bc5a580991e4a37748f69090a993217c2a2544d8a6216925a5d55d169550062e991f128012d2e6bf8d0d2992485c04c8f251e1a569c651944d1695569e21580d91e4a045c8338f18ab4b100c22055a39032395aad0c0e70d4e16bca6d54c9a9921daca7a47d18fa256763dd81dc94cb298c532802aaabb343420b948aaa6f0ea431c83aca9a31cb42b754c98132032479290a0a7e314542c04fd990262144276858d0a6d3c967928fd91b154f4e0ba9524a243119c29b858d09d5358616b82dd00ea48fa686c0991ac22fc46018345224230a4686944d16713f661a783451aa11f5646387d51c991d0e7ec8fcd0f821d0c8e58e6ca6df49dc182530780f2071a96bc3c901220782950c071017d358689080991ac23c349508ddd0846038c8f693f09ac302649508d511ac234342028f2508462dac22087c326e94a866c58d291b3e1014792842727a54a0621891d4a45b19bc37951c78862471a890c40d291644828b7c10d254144868908d7f08560d148b78bcd25ae30e478c80e720cd45be215916f0f823d2464b516f8816399c78b51218132351a3e4c7c9118d1dde3bb809ca02b10c490142b1856244827cdcc6701c62f327a4d1cf1e31291ea688f6921020a9c8544397872e0d141a58cce872f337c1ab8d2881330e5c5238e87013210542dc875f1df31ae43b74baf83c22df25adc0f7250200aa523c3971d5210545ad825d175e3b643a786b30d721ca43938099148e34349164a47828e291c52295a30c252ebe5d7809922de3d249ff4baf872e3aa47cd8baf23da42441a78d7e975f0e5c5d78ea9874654925d7c6b92ab90e5e60f90151df22d6c20a82e504ba0c5c8b786b9072e4dbc5d787ad10363aa41da8dfd06ce110a754c25d1d520ebc1ba9306a02b45bc77c86b92029503640987ab09e2054c26c9536a60f01340d0439781323be435c874f072e30a462391e986ce42821cbd3071df21a74000874f0e3e02649b794c923da42cc1cb91e908425032983cef90e9e1ae404c959d260e30a2acecef90d721a7438f936f0132532480acf492029532670894c91c1616c4ac880e52b41566e60f93f1880a10fc40d87ad27e13be620a8b5b04ba3b6477c555d882a2d6c12e959a9df345bc77c8f23076a4dbc60f940d880a2ebc9f9c7c3087d3be68b7814701324dbc5ad93f31df2405459c83c727ed40569b78405175e1eb440d84430882108c80a53f384ba10549f993ef07520134961536f96b6097404c8d0d079e291c5228c292aba3aa41d78e0b06ee05d42d980e52b2238443e3884726de1a7435d86b309de184c2338e03017a19ec16e536f813255745ad83cf028e4dbc20a940caabb02646868c292aba5672ad1c28505ae19ec292555d8132343470580e50d3a38442d8871f2aba05d4ac895a18f8e1f1442388532b3f13c42c6853aaabb34345ad83cf04ba10541d483f32ab956766868b5b079e097420a959b86320fd4aae54db86a610ac36494daa9932e8ca648c28a81b1dbc3ac53758b6250325d7c40526ea2ebaac9d2cd001e4b0277bcef71a020d9470b5459aad20114a2c55818b7254941d1875e96b702645ad8f9b07b553260c18e10a95f06f49c44baf880a3c5c10a88cb03062ebaa54c5b1080a50360c18214a6bf01c403a8336a4eb1b74995833696b73e6c8b78b5b21220d8467b516f813237727cdc0991e1b34346ee4f0987f20e6c18c4efd96b634041e48ba297773c34680834b1b150e4e20a83a70626088a04cc41501320f2c22483cb082a0fcc1fa94af01910a2e3b586b92902112a04cccf72b260a2c21782e50b2e1acc35d869d294e1dac04c91e907260ddc5dd928b24ea49f25ddd593051610bc17285970d3a026478094a70ed60f340a38339258e45bc03d95692b0202445cb4597882a3bf418c85970742))))) (q (q (q (ReplayFast.packedGroup 6 0x58662e38d7f1d7623043d696189c67174c2188e32ac37076c5835619983e2e5c6f785b31d55585e3e08eaaa8c34b84a30821aac2b0f2c1bd48678d8e219c309550b80e2542c060561380fe48fa983d291260d566eacd8cf6a86b097ca1a561181fe065c10d560f87ae42cab06cfcb1ece05247ff560ba7ba09cc31a8758ac1307a411a40bf809202fa948c021003605127f4d1f12521219e433802502893f8e16b82d5017a1a0a79bcfe31e6e0a9c7f4416d82da581e38c837aaa0f050419d539988124e62a39c24d1a014e662d89472a5a30a24782807f03ed408e100820317993c66a83821e9def174481147d3885a3c6408b87d283b74b440ed8ef721414b4696881db2142529c9cc5605a74a4a2c3158758ac0701fc91e542b844650ac18b47d38fa657a2b00c42b1e31577e0c095dea9f3093483e52d183b64b448505467a8ce53e43ac55fb849a41b2ae6cfcd25c241baacfc6090d7947a6196912283b70a4c0ed91e91bf90e3e200838ea9eb0434ac254af8802100c69c524f892e02120edd24f03b637729d3d2172ab639bc96495529e9314bc2d2437fa56e52bc01541db813236cc0ed8411274e3a1ca76869d0d7250e47a4939d040e10bc2dc8c97085a0ed4900869d0d723d2438f8d47172e37bc20394f50f9e1fd4405881310a20dfc1c781851be90dfe073840707ce0c1c1bf871f1bea16bcacf54f58b8e28a43578f071c9a08ac0868df90db206ac2e7833b050a06a4aa8937d09ea49ca7a4c0991b663d2464b543987a253ca7a4d5cd1a8e35fc6f782e1068a101c0738f492871493eafd8ddd03b653b4743841f0132580435994f50c62081c21782e52402493c1ff87150c260a14aae9210ac033a1ca76841f0b7253d42178099028e18c410386bd0d2a0bb498e833d073a50bc111801325911f5621687d5297d56162e79584abff004401081a4abfb5494aad81a4abf7076c9d38ddcabf3155439553a788224e9a927d24f2bef10741ff55f584c20c6aaf9c6370e551b1e011801d028919ae363866aabe319a404382d8abdf1c6c298837a83b7076c67b55e78d7256343ac41db8132076caf68ddd1b66109c20095e7087d57b66d983bb1bb93bce2138ef2abd712ec0604e299c520394621437986f20ffa927c60f00520dea778c0210026040a197c0210205076e778832f03b6307c2178099249e36caaedc66f08ce1292927c2e50812325c92087c1249d49068e791cb2481076e0ed8c1eab93050c96341db8132076c6d94e9d81a6576a1b8c1ab1101076e204924f065e3bc42078209085e0b941ff8371081e547c3e2880d0f761f1c42395c908120bcc6f78b9701ca06041c5838f04961c9476c869d09de220474e81ab03b557a61a981529de33bc460f4f17880256ba778cd7f1de210ac78c87cf0f5a026478b8db29de33bc464b4f17881256cc78b4ef19de202646ee8db32b9a35fc200834f0882579e40d87ad2bcb307cad98df4abc70d3c9dac4052769578635c8318abbf061461f55dd8486091416b4ef199ee02646d98c1f065e35fc20792052bae1dacaee8b970302026477855dd86a637f2aedc25f020557660228102a40b10c490255d788625756207844eab87570c40c55af884e4982a03c81924ef472ca5f432f9a8e307c1978ddd06b649da9f5c1831b9d49de6ee8427280e4faa197cc1f065e33da8ddc8c1297d0cbe19795af013236cc3b591bb06be37f28ddc0e3085e104c0a38fcb2baa0f448dd92772089575621795cb88261122ad7d491065d344e3928d1283b7024c0ed432f865e56bc5f88c671a5210a404c8d3908123c643e787ad11963572ad7c147020e56bc6bf83451f9519ae33586f0a7171c8439185f4865f351c60f832f2b96362c04c8d7307764e2aae9c5290a714e2e213938b1cd1572eae580991b65572e1978f250856575417095cb1036102cae955d5865e37729c5c81b0f5a4e2aae9c3bb0875572e07195caaba3472c75d55cf8ba60fac8ea548b8e4a14ea93bc18103122ed273dd4ef24ee39ea197c32f1a8d45be38895490e6d0cbe19787ff886238ea197c32f183d0e5e3379310865f10c404c80e30ffe33a466f83971a320b84215832e8fff104c04c87ff1ae6369c1af948b07a22df40c08ef1834641123ffd5cd01c602641a2916f1b650cbeae588c10ffe1b2475d832f0b763bc2ae6c42b1afd45be21882e12b961ffc6fe86c922de0cbaae5c40b04021eb43fa83e904220dfc180559dab3a1f12930c3bb087d46ee8dd9260ab930f045cb55c7884a1102ae0c6352b8157163178272ab87473c78355c1809209caadfc62f063556ce20485b103120852920c42d248156b63d68214a78f015c9e3559b9b660edc6ee558d863a0c64ab2c04f27b94e66ab2958d19bd3e6e027804d075122960838fdc8133229491780988e87154484b4099a7321d0c90b80992b5e569c7e54743a7321d0cacd91ed1f361dbc75490b29f371d0c9cc91ed2b360264ad395250b7210648488f9b1d51569ea098ddcab3703643a1939923da569c793959aab4f37749ccc743114a02647869399242e56cc1e592d12b4e351a9ccc8a5085e106404c81472b664e6410385b92a4a0e541ff82eb1cdd4e6604c95ac9e1b10bc71d47439e1a57041e695bf2a5e02646a38c1f192e4e640718742ab832294217844d0e9e02643b595bf2a5e) (ReplayFast.packedGroup 6 0x492c756d0b71fa6401c86690971ede433c2518eacad174eb43af5689a45e01f428a85d52d0a5a1e6609096ad0b1604aa38578ad0716fc213858699af0cec8b38f9922ae458c810911f09460cb41538cd6acfb177cb39c4f3088559be01080130209597e121965ea46b105418c92350639598e2dc875eaca7598c2dc84632cdd01f637f807cac67109c9344e759ece4264153907e97b3102c73a407d8ed601f2114d21d043d01f611486b90a2a01f4a9796332ca659cc3838bd8ace7105409d82e52ce64f62b19c5d500fa54bc11486b9082a145409c96330af255141fa831d2ce70c640278102ac6708a403e81392a5e1ae4b195669882a099c9468f090751591e231860f0c0a1cdc2b75189880a085a624cc492312127c8c9407d8452175435c85150dc21604b23807d0e0e13fcb1780cf27a901f635c84150dc216e4b3595250ebe0e9c18c80d500fa1c1c98456478452175435c82090ba604e409f9647082a16e4a92875f23e248741d3965f848e0c62b23c5150b0258ce370870709fe4f52b18c7ad103658b6213843ea7ab58bc984805102053cbe6248fa51a0b12747d44c498942128c8c245038b5616a470344e98b5616a46ca43338d3a0002114c5152cfa13a420c8c492a5e1dac37087050e0e041c1e782db00f6001c16e8263066213fc28196792d0204342ea93090af2341409d8333050a3cbc78d873708c659cc2b781ab045248c6213896c9a0b177c43787ad10da473c68296190b7e177c43691cb2c8e4264b2f874529bd312609f814304120f3c3c5870705b60b7491f82630c0a59a2616c53127a91e4e3c981b49573100c213834308812a3e5478be9069e2f8a547c35b068a2fe2274d67d0a2a1c1c3b5952f2cf204342748cc11572050c62496652c6513a6b3c810d020e3f2c7b39099246213a42508ad489d3177c43987ab151e54f40aa8c2d012a13a2b14c5ab0b522c72616c5df10e61eac0aa8095116658a46164ab9acf2043466081432c622ae4b32962cacfb13fc38387050baa14542c084192cfe59f2b40d24b08f249bc31b83aea2fb45f415a82b71f6945f67d082b922f959fe2dc8f1eacfb041cb175627ac4e2c3289ec29f057244f2b35d66b08f559ee20c9580acd35904b3481f69097212c41056798b5a59de2d585a918693c4e02b8f129e13105478456758b5616a452e56739dd225aa73bc40b06aa39dab38c4192cdf553c3af566d8b7e332ab35c417033a014410d566982720c841179200ac4b16b42d48a9e95732b1455c8ac10b565892b33c01504ce165c174954f290d59962168ee8acc7081cb30c5b90b49596e9b685648f17090cb2d42298b821e2c11448dfacc2237c1a188daacc30d6c1a789a8acbf21bc43c87ad1046110c64e964398c23a5c5e253d586ea4f52627c05d029a1e725ecc5df10f2208c43787ad10da473c0868bd125c63414627964721323d9c918844309420aec5ec4d058b8208b41ef8425085236145fc88cb15c52f46008800f02892a3ea9e8a8f01ca039c5e84bd9ac862f6468280e515855976b2e965f06c20d2c6c1565f96160d24572565d9586335c1a78cfaa0d741ac7b4906f05564242152d0cd210a0a948534f31809a3cc2b2dc24505a959663d68e96a90f1054a43534386924d0ab2bc0470761595664683c518993cd60a6814b1e69594e20a93ef04ba3b64ac95309a18a425c7b790cf21a2433485b864909423ac430b82b92611594603b80490185593e2e0878b0455593607380e31791592e55980ed1519592602492e2ac8f32745578bc501ca54f2b22c1f9073e07f2b21d53d158559060cd8193256d3c4e20a805100aa3c4ab0cd6372c3158fe24c86030a655066317862b25860c6c18c804d283158c6184963098930c241b0835b189158f614b906cac4f2b9c1a18ad6ac0b03945f44cc199825812797d2011e5e0ffa844c32b064a4222b0ccc6118de0d145574223882e0b7416d8263270a14442ca926b04455816b0c96052c4e331ab0ccd1f19aa0d5c571513f86560c9489f4cc199825862b1dc32d22cd58e6b1c8ee89c9f09747275639861210a46ba4c4fac72313c1a78361189558e65548aaf06922a92627cc6f0696313ab1bd63718b60d3c553563786860d6c55456359fce0bfc8805633989e31841ab8aaeac632a9c1aa8aa4ac5f43147b790971fa6433c866802f029e1ab2b16cc61155e58a464e562b88523ba2b14c0e706ae54f2b13c341068a2b02b12c30906b62a92184c5c1084a0c22b11c59f0a2158861e18abea05740ac0a68fa0ac3358645668355157533061ad834f06c23302b0fc5bd0b0d587604984a68f131e24221561b869e0d6c5af4f0f80323c3ab0cc34306922ae2b02c34b06822b4aaf2c1332a8d574674b87c32b49476621391d9297d539e30785fd0e551fce3f994ee9cf703b43538e7a8ddb1bb4462543b9d0e539ca7650239b6637f481195e52ba2103ca538d7f0ce250eaae8d5e51bfa408c20994672ba2351aaf2d02319ed57461268359220950ee364834d22e658148b847f3aba21fca969d28b0ca64b4a811cdb30192586c6fe90231d0e53b4a52943ca04738cc81183d1183e325c5cb8409085a586409a95e5085e1f546fc85c7076a1f043e291cf239649043c1822b2a2a39b416f81ab0d7e1cb4408833b26fa0b04164848f2876446c1c0c3810e99)) (q (ReplayFast.packedGroup 6 0x5a76310969ca5ff06d497f848c9c43388468c866f1a11388633886751c4111d60208474aa7316d4a9c569d85f60aa493d569b8992492ab4cc061053e1e72923c1f5018911ce0399246807700ec239544380c600c40ec809c81430284311470d82ba5922140c653288508f611e870d0bea1fb4140569780be075ca0d56958c36128c990479d8dca1e726d5d2871721079e6d58dd482cf059c0f381cca6b74d6c990447389ce11caa0dc4a3283528863998d7c91771ccc51044bf897e15640f588baad27194414a8e9b23c217baa9cc4132a715a4603a82c701855a3e17d927a9fc30bec7f0568d80ea012416180c2ad17179c2a956858822086ab35c6530cbe0b62b34c06d0a861232acec1832b3a4dd2b33c5a91cc5594e3649268ac7717342188234831b07540b1803f031955961d09564ac5f58bc8ce56398a0a46b2b17cfbb093e462a3f2c06f064e21941b5c7e506d5588e03880c0a6cb00bc14f93649ccb018414f809a911f139c01d888f10e9227644e8e6484b7010412d560d88ce428aae1c5c10bba499c73655bd803656f2ac8d53f0425558620987589def10c477b55398eda1d6aa74c4130eda113aa6bd5c30885397e1ae95a486ef0ddcaae8e5ea8f31bbca0ac78710e54f8e1ae843ca75b10fc9c1c4f30bbd4e062ef84f32b5d4c5693385dea6270eec8ec5309885a52fa930c40124c14b462de85daa563102410a426f885659b2136c26d04de003c2fb932aa2fb16ccac841c9807a072236dc13b2ac10ff636d93e287e30ff4000869d07e20c7271fc42d1c7d279ea9b89e69cfb101c73e51638b8e54e289fc5c329ad44f620394e8a073109ca3c4c2d880a30b21bcc20b06f1406e4378e6293c718ac4f14fc39f86406c81c832720413f0e89f963b223d3cf6205821680fb147403e4ee1848a4e0a756ce971a7930b69f9821694ef064c616407d8dfe01f2458c5c10bb621b48e595148cc7045cb154619909a398a111c4251c9901f603e8223024717549f8407d8cc60f3409185d52a5e0f3c11181f3076a1c1c03e85150e0a177c436886f10f215e48e587ad10463ab4770942714ee2afc5568a970c3239d48448ae3084a22c253bc4350b2e0b9ca1385cf14ee13ec185810324fa599c62684952702199a770c33b282a4894ab34ead820e13ec75646638e0e01f43318ee12a5e177c083886f09f61eb4756cad1152e3a5c58046638ed6048c2ea952f0e0e088c03e85150e0a177c436886f0af259e48e787ad0cc63ab45238abf189a58e408b8cd29d5b4e1479e4663867609149f185cf14ee54bc91295672ce2198c9be81ab03ce3ab4b34810709f62ab454b8ad1236a3a5c5864f3da5a24de40f3937c989f045c958436f8baa1602111c6ff06de088c03e86e10e0e3b8428a87052d020bcc627922526113cd621a83fe86df1bfc111836f00fa1c14ab387070a2a1b848e383a10e520c6c23e930886df1bfc383822305e601f4370836f079e4894627cf6f200e434484b9085227a313a1b7c70700fa1b8479a84370796489484b8f6f200e4334842814d06dd3cd63838223082a1ae41ed825d05b23b649c24ead8b9e30b47564f138b9e159a756c1c114ee4c4a665c5992c452d2e2e0953e8ef309243bc44fbac1a3cd479e814f1f85088e37f8ead00fa145438287072d02088c03e85150e0e3ab4b408ccb1e260b6c3c587050dc2458c20b8b4b09f64f8c9c244fb882e13ec33296529e2743347b79007212e42dc251814d15851de61fc83770ef13ab637f807d0dc23ab428a87050e0e3c4a8b1d3092c5e59ac0834f13aace471c394847926113ab6382807d0a2a1c1c3b58f130e5211e420c95811d5940ae2d585a91a153c4e20c91c70b723ab4925926f07620fcc1fc87d7270a0b64b434ead820e3ab266bc591238d048e37f8122999745f48b18f990576452a358cf1308f509a630982e90d61048e03e85d50a2a5a1403e85d325021454091968d2d0209a43838ee1286e332cb2e843998923412134c07d0412174c09187070a2a5a34b4086b914ee1054b2f8ee123aa4e2491783f307ea4d5c9c283190d3609a421c84950abe4eb498a4ad5880a161a21cca4719ae2b54b458abf205610e43998cfead1b048c35c807d0ba61054b4685110b2a471c1d0831907ea4752682cfa51a0a3ed2b46c1230d72145403e85d3082a1c1c917938523aa0fd4210831904ba50941ed95472d152b5666b85df227a21b48e585bf15a95a2e66b85df10da472c89e94bf19e944f689e8fb505423e42b44c2d907b551962fb849882471c1409153d5881608528e3c4190ebd3bae2df94de99f73f2c84d84e721252b56a6f8cec8e170fcc1f583aa824733ec9ea870705b61e2c37f85150ba6082403e85d5024648bc9c2870b0a2216042bc859509be06fcb44866326f91c2e083968d05b9088e0838ad5200e42dc7e990cd1ede433c79a84a30e15048e20c870705ba3bac37f85d3041216e43af8727074e048c1114cfba7aa471c67d533ba676144256ac1071fce458c7cc915728ca128c56a4cfb8e0e14549ea807d0baa5a14b408cfa9a0f16fc21384030b0d33ee9178cc11997458c8a58f9922ae0aec2518cfb1a0e109c2d485bf0e8a332ab44c4192d154f5637f807d0ba64a04b3d807d0ba6041c37085d5245e5a248ea83f52a22145438396852d1a0b649c293d4ad1b) (q (ReplayFast.packedGroup 6 0x7c20896d50b7259d435e875f29ce24fca928edf0746485c95c815f2dd248fc21082d50d0a291c4d29653132924fe20885b92d9124e62ee96670b8225e2498c42d1c9923a6a0e82990566450a46ed0d1218a401c13e908491b3234c46e8a0d11ed0ac6686886e855343ec15882a9055a0a5489242b193f60a5c158473f91b2005c2fe89cf04e23a0c21886050c1e174c39f801f0052005c012922f1dc222ec4cd907b211a0a5c14c90b12c123de246cd5cb11b2453447488d3127224c42ce8a290b823c3449f8ed312a523a646c914d2b721dac474893513863f7249ac0e31fb923668a6859d1452572c4d6859d145218142fe89cf0d0a005c138914d04ae007c995833b24fa04344c788d9134a5b6449a49cf939e572e8a68017004a041490b554388563aec4c5903b1dd126b6aa196f3135a235c21488e2939f5bac4e7914d0b3a28a4218842107a253ccaa1d6f3135a238cb298902939f0f44ae549adade216fc2ee886d10de472c3d69543139e3aec4d656f38b5a5894b78c93f12c2473449856eb8826547a8a6c5fd002e453405b947107a25bac38382dd2de2543413a56f1a29a0f4405b8605003e48fc16d56eba29a0f4405b86050bfa007c209951f247e563c16d514d8c0a007c995851d0bfa1a1400b827124fa266a87ac1f503d215aa80dc7ad203529664de8a4f0d4e29627c0c5bf2a81270e4e188dc911f187c4474ec5a1ea43fc14f8f8093f7447414d914c84af095c4eeca290b3b3b142ce425793f6095c37f86f92de61afcb1989dd24d127ee4fd82570dfe1be4b7986bf081a49a4210844e93f71afc4fd82570dfe1be4b799269084238ea4fdc2570dfe1be4b7986bf13f65bacb7885bf24d21774216886d12da472c42b964714855bc635f82570dfe1be4b7856f3a9da5b5a4fdc2570df21bfc35f89fb2de353b4b6b963293f727ec2df8e7329da2522b75d6eb12395bbe882911b054243f2b76c40f29035204aea56eb924a16acb194fdf86ae09347ef56b782625ada4eec42b0db22772a3cc4251cbd47c61e896e89d6b00048f88eb4a5cf108c22051fb869a47ea8f8c6e91d7d39eea3c85de94bb16a447d48f1821a3c1a12bc2570a02297473d85e711e247c2918c18322f939ee302860b0dbe140451485df10da48bc22f846122c625aa52ec60b0c0a140436f86bf0a3628a49178a5d2dce177c436845f08c249a48b1923094bb181430586df04ae140428b851b08be183c23184130b024ae490581ed0ade15e2506d53f1d2d26062058e7a84af1afc30586050dbe095c917859d145216fc4c088c7109a22e42ce8a290b7e114c52e49818b3a28a423185bf0ec2545439692e710ae260212bc25714195ba62088448a3d703947ee503ba076240a8e8c425080a47aa111c22323a2562ab73c5a72dae5b9610391f0adb30d7cb6c56e38b5a101496f562b930258ac4f556e1908e21cab63c49b2d8d5b7e1aa95a4acb3596443756dda9ce5b32b6dc57b21ad5b662d688b2adaf16b42d58952a62f4c5c22556d58ed63a1c2fe860f2a4a4c9c06456ada94a5ab2b23c45f0ba206fcb2356d38ba658bab68c5b12d9f1c948f756cb8b72107cb6594ecad9b107435c8758a92f1074a4b5631ac620852b65c6b91cdd5b260128e6e8f9756cc3e5853aad8f160412b56c58ed65af635c951aad671ae476c56b187960322a61d4c30e995ab635e94eca80f109ca03568fa14a3da425090a8ab5f127c7b854078802501cad756698ede076ab1cc3cd019158be10385b923e156463e18214a8673a5c9f0d2230bbd4afe52e818312494a66213966ca35706ac396856a92df060cac848f1803e005c95f80068b3b095c8a08513146e109c28c8a590a3623c41b3845f08c245ac104859d040e25bc4a684050882458c40c516b8b6a5ab28a0c76d2d7940ee4c5811713e93fbe91f82d8989310c4a19489f87ea0c5a3d2c42f25311cee44f87a5023d18862db85ec88bb1884b474257ad663fbc624966905a24464b17873b00de095cb598fef2d620a4c22e918b23565b0cb6087d92076477c43296388e775acc6248fef2cd20b2c8a042579fde3124b3482cb2c5e0a4c88f806f04ae1f648ef927f263645ac88f865100de181430793e10e75095e22e8fef189259a48ab82d122025ac48b296b3052617bc12b82f31fce057ca7695b8ad675accb3456c385f617bab60c2fb2d2559a6b3490ccad7f164410f56b1acd25ac4381870523515ac6b3496b1219959a6b17849d08ba42dab17c45f21893fbe22f90c5093618142fe868908ba3ed6866849d216d3cbe17c8fee9a0b1934b344c4988ba117c6828c49093618142fe868308ba117c6828c490e0e58ba682cf2f1f6a1c1c6824fb588ba117cb174d0588be11746824f2f8bfa181424d845d08be3cbc3418fb4938724e407289c2ad7b16d4a4c56bb874e0c6ab5cd0b7218a127c7b74fb98a0a3ee2b5bc43323a95ad62f485a4ad67126c30285fd0e0e1a0ab58c49b0c0a17f434156af8776562a1f4c23f04820fa2b56c5cb23e151ae072946aad571f1442985389d8b17ac76285e30bce47c2300c5f70c021af213dc32704f55aa60a48096a6cb017c9b256a78c3a19da9b2c03303ae0abc04e52a380c24d94951803aad4b41cc84b82ab1edd5a8e2089476ad43425c7b7814d200d00ee30f803aad3f433484b82b7214d) (ReplayFast.packedGroup 6 0x184a017c05d005e5aa2686c16506e61ecc0db427b8c8e0a7413d4ce58e0e1a2a5adc15b25912d56028805b09022d4631b875e802f005c8eb4377802e0dda5a5c0171ded08a600b822884d3005c1344a73802e59c23bcc0170ef1298600b933e94bb005cb204a59802e3cc2529c01724390dfe00b837e8643005c1904a4f802e560a521c0172ab928de00b8ee49463005c5ad4a29802e4aba50cc017256d283600b8f3293cf005c4f34a05802e356243bc01710ed27ee00b8e608da7005c36949f9802e55624fac0172aa127ae00b954e93bb005ca6749d7802e3b324e2c017257506a600b81a88c27005c309402b802e00aa3c9c40d262d017e02f81d302c61e4c4e249cf82ba4b8a4e2c03300be02724e1d24d021526f602392ce937319641659484935b190cb5349a18dd2187c02082fb2afd266e0af9532928b052c4a24995808e01cc0f180c0931705ac8f9897387d6087a4b6c0172ab655624b5c4050b5a2d2c10b49658306084a4b0c3670b0d254e00b831d0632033c91b494d892a4df24a4c3f907de0ea24a2c2ad05f22682498c24d060524b600b80f9261924a64948b5507762d42494c3c1078e3392492c05b2be61d7a31ac0170c6a356208ec017023a001a001ce9900064a7245dc01325d916765f886a7188d118673a84611ee20a7c843446185720a847b2445f83564df200bc01711761674514845f08c228642e7966722c621b248ac401270122ee45d859d145224542df931529bd247e1b08442802f005c4b5491d8b7e538247ec543218923c620094d491c70d6cad240178412005c8b58a28802f005cb2396d32dae16fc48a85dd10da472c45d94de919f1ccc81c484990a6212200bc01713b9118e1b386f2802f177c467801708c62524478962e88c7233c231894491a70d9cb3e446388c6177c213886d239652fc20f962f11a6173c49448d390da472c21394bf10f2208c1e38e5711a639a41b3834f06c2238c51889b9123a266a469c42710f2208c21f840113f1118e467846311a658bc48f85cf11f9247e213873314ba59b2478c86d239e173c2e988f0923b0974b5948fb878e13ce2d68e6309e6095a467c5ad08c624542028e6310de1eb448e88fb119d2476202821511964afa48ac0171409243e9d0886e921704c4219923291af100446b4903a39e472c8da91ab29bd23c600b891d12da24c452148d7877210fa39fc43328dd183e18492df0c170cac93445fd8ba25ada231c9dd0baa5b1c00b84630a2e28dc2df891f078e17f44a685ad080a176c43787ad26ea294a2fec60b0bfa183c20f9525294a16e452c86bd21564c9c3af44638a2e005c2918a2908c628dc48f83c7084e293c2d58e6310f2208c21f825708062534a5289bc88c7148cb634257880a58b200fc07d0edd005e46b84630b3a28a412b801f0e7e16fc2ee886d239e472c00b899512f223c478389d711ef043448748f19d76259200bc8d70b3a28a400f85bf0bba21b48e5873f002e118c12b88f11d7652544b248f191ae167451485bf0bba21b48e5873f11ee3aec47848f791ae16745148e3f08c523c68e7845f08c2245421691631c9a238e2e789ea91af005c231859d1452169c2d685ab1d1e254a39fc8d7002e1cfc231859d1452169c2d68e8f12c1235e39f801f131610b42ce8a290b82118c12b845f0bba49a443691cf239608b41158e6d021a06ac39692c713ea0cac9be8a73004b150c84a401f9c66005e2ce8a29002e23dc2d5801f0e7e240c23182570b7e177443691cb1d765724471401f8b3a28a400b88f70b56235c231801f004a23c471f814491e31674514801711ee16ac39f890308c6095c96388e30c0b10a4b2945bb90da177a194c3530856527200bc0172da61674514873f0b76095c231899512f259d430586050bfa118430788672b0a275c45d83288b77005c2ce8a290b7616ac478890b0b9e25cc49287d514c1242e2d396e491e3167451485d32dcd16ee00b96d30b3a28a42dd85bf121621b48e788f112d5242e2ce85dd145123c612b846311e24b1a2ddc73f0b3a28a412b860b0c0a17f422f84610c1e219c28885bb0b9e242c731886d239e472c49689ad022e1f544f549ad9d5e58aa496c73f0b3a28a4aa18964921724b448591cd1229005e2ce8a29002e1cfc4eb85df10da472c51889a58b7e3aea014c5bf1ce5005e23182570c0a007c4bc802904124cac23182e504ae4b1c217840f002e0ffa014c25708c64b1c08689790c0a007c4d2932b085e118c207844904ae25e417280290c1e58541648eb507fd26962ce8a290e7e25844c585ad2cc91cd621596528653167451485bf0c0a182c30785fd10ce1cfc12b845f08c214442e785dd0e6a21b48e583291d7640ea194c257207a409c1948764802f00a400b860f06f64b048fa499588c6103c12b8605132a10bc172951f1e412656302801f247d263e81491e922e525e62179210927f4234874832d201d243e844956c91b303f418b473f88c6005cb6a86b90ed65584b6e851d081e4b0c1d080c888c724fc4a2859d145224fc231873f2dae25e446c85d910de1eb4a9a890f138625bc4e249798b7e28a247dd37511f524e6205937488c738cc2ce8a29127e5b5c39f893910da472c231842d12d5118e00f8029038e181430787370b7e117c23187651176173c2b7493f8b3a28a430586050bfa)))) (q (q (ReplayFast.packedGroup 6 0x3b1612282432ddd0a667628f9705324472052c2450486029299dc2470492103cb2f833307fd4c7e20e965ea62f10c42099200a62b103c00a82470486008cabc531386b60d9c4e5530da4a64cea976c6070bfe091412182a921fe4474343829901723e5a971c0b70f154b5e00a80232982041295fc93701ce253a95dc2fb1f95237e46f8fcaa55f081c1238249083e0ffa46fc8df064a276a4d8c9b1121a060449b5237a46e4aba8edc34523b505260a48f7aa56f045ca6b507785fe41dc17c909a85ff0bfc17e906ca55f0914121924da0de420414a9090a46f0914121963d20fd4876058825f05a9484619e8a05066d47ce9128978a3d3026458c51d7867a54dc50651b38032003c08151ab886253a277dcefb045545ce16194848e1f0064007870ea2d716cc0728c2c90a716cc0c1896508ce1f1c3e2884710a6453627691218b1a14e2877c42306865742855c425069e46cc6274f3188664bf277bc32b2a2908a6114921686ef1aec189837707513b960d8964e99f31afc93447bd82664e22234c433026208c2114c22919323b942348ddf0f7a0d3c1a18b0901fa35223dec1511bfa37c42d584691bbe108c3de8b0901fa3524517c4030b7e161a3dec15108d23cc46ef422981b205446fe84691bbe170411487bd16120d3c08b9067189d1ef62348ddf02a237f407e8d491be208a41a1839f8b56100c96f42298b72107c6c0839f0f7a2c246a481511bfa37c42d580f308d2377c201821f0b82109451685dd06124b7cb198879021a0d5435f8823067633e4141892d045206446da88d717311ef62348ddf1a92100c0a88dfd0b8210941ad84411042213445c8df08e7716ac96f439f82a237f46f885ab1d1e2c242348ddf2c660c2435f810d145d005e219801682a33bdc5cc84691bbe1cec1e3921701b254940ba955b083e146c58484270a2637a404981e1214e3dbc3df87bd07b60f5c1cf9581018201dc49982c708061eac83990c5212e42dc842969302a13bde2348ddf2a4e36d4200851b161228b41dd8ef719325494aad8489032210cc6c0834f23b237ec0df8a4e9def11a46ef83bb0802562c40d88510a2654946fb8de91be205d4770c7251cd7119c2d7853e8f6f16bc890473b8a362c242348ddf145a54940ba873b193212242198d81069e1eda5a5c40126251ede28d8b0908d2377c3db8b99078e39ac72b8dfb103a15c43dd90aa8e7754943db8b990e7617ac74347b788d2377ca9385731b6a501c6fd473b8a362c242348ddf084a05d46fb83c70faa37ec2b88de91d8e024c3df84011b6a0e8cb068df08e1f1734190812b046511a623487b716963264216870f1bee1cec5848df10b5e171c5169525242e54bca528175032236d46a4892d0e4a44fc6fd81c108a621bc4058851072214fc67c8467296215d46f4473b88d21cec3dbc76d1bf91cee5a58c991bee171c2298b4b1932171c216870f082221b443991cf23961eac6278f0704563b8473695151b0204340d58d490e5a1afca8f8cf91be2039c2e2953b1bf656a46f4470f8b722e645a58c990822487c10f80d902ea1edc6fe8ef71be216ac3878d8108523ba4b27810d035659b4934872d0d7e0cb4a44937d270a4c0c842470fa5720ed42d583230b82176c436886f10e2473c8e588130f7607740d78f071cda54543988b090a2e1cec6f4870f09d93bde5a58c9917321edc6fe85c10822087c0ba85df10da21c48e787bb189e360496b8cf9279e36d421781470822087c90f804d040e0df40d28ef700420b9473747b78eda11a6064841108d22e641e683d11bee36d467c872521de5524a7695252ab6582c31881ef20fa1a147bd82b321c111a606483b51696326420884691bfa16dca2e821f02ea146c58485cb0bda144c6f4809303c23dec3db9349239e472c77095ba88d307442ea84691612449628b8e4d8b02435a234cb4b1932177c43691cf028e10b47268dfb08d237c287dc7af02a942ae0f080931bd12d2e5168e8b1bfa48bc6c085df10da472caad94cb1bf6312409c8b4a9d1710442db945b1d16087a844c5bd08a5421e4378452a07b16b47314e8bac7639d4745503b8b82313a81cc40501c64d0479e5029891e3c4a31ac2e5066e47fc31a831682770b9407b813b2a21409e1e3959c8e77136c26e873b0d9d28be6c092c71bbe0b9419e84331932171c2d585dd10da472c736872d239e46d40d581470baa28bca708dfa945f4df427a95848e1f119c6fb45c58b8a16ac2ee86a190da11ae8e5930888d316fc2d58b090bba21bc409886d2396473c2ea8a2f1456409c64c8203085a08ac78395151cda043c0898ee1035606b408686bf0e5a191c6a4937d2b0a039c24784d91bd21fc427684f108d611a438786a129c9409e2df85ab0bba21bc3d68a2d086217448138c21189208d409c896ca04f03944b28df69e671014b1847bf83c21efc21f4f31869e3c7621b93fe9def49140d240178b9a4bf400b82349dcb48bc6c04ee19e0e5804a4195149dbf16d42f647d18fa208aa766c405078e3ad69f993748f9716c40c487ca84ff00cc14c8061263e09fa188c30d06220ffa757c0b3015600aa74cc29f10c939d6067804d002d39a68ea8e6187d608826acc35b1e3a54d2244c5b50b9a107c10f945b2ab64bf411a80cf002d11d601e92272492122423a486380ba218a32ec6950cba) (q (ReplayFast.packedGroup 6 0x740138023185a23fc2d68a6491b3106c46c49479f2e562a28fc6070bfe148c28f493b9dee3c1a49bc403080a24da497c5b90ebe17fc30889468a3f147c341460d91ee24ea05dc0bb0c1a0c7c28d876e8f1701ac43292eb21b502ee3c5831f02a2428405d8245211e181c308822502661cdc80890f10c9e4bca47fc5b3185902ee18f860d0f16260c05d83b5130e24bc47f8a00930f1e2c18f815103a2181c2ff82450486423c83e90a1130602dc16c8f7b0d0601840198097093638f43c690eb251e13f486549838c0e17fc4d1868521c219bc28b899c92c70914762829b92c6448c14d917092c70a541569142928f5604395478b84860914149934124f9183630385ff048a090c306878b05261a144a3844705511e2e4a3860d063e111c4cc80bb8c0e17fcaee878b01761a0a4a3d33b0149183651694910c1a181c36f90eb0d92274a497c31f0c1a17fcb5648e58d9243aa196c35123ba545a18fc15111c90a5e3b794ec82a30cb4500829702a2289214bc297255e1084122831f069e0d9c49789f30866299c4c385ab061256ac934492f86b60a5c20f88df136d0c7e18f8297083e16e40a380231cde237e35c965e863f428419681510edd0a5e0a3831f052e42840a8832d0ede0c7e1968151028e00541218023063e1b1c08088df204a3f2c497835b140124be49b89c11376245e2d9901b26c5237e0a3801500460404522895b13920d6c9cf46c7883a5aca18fc147002a008c081832d063e1b1c8128147048a237c7e446c7863e0cb40a886c7122e24bc4e94917922e298a497c345125e256c4a385ab1a0d24be1a285b311651b1e81289a9126e27044dd834f23724d8a18fc2470486107435c831e865b051c011832d0d8e4c5405246c78ed6104c2dc96bd1cdd0cb619692af085e274c98b832d255e051c21786c70c1a181c36f824512c61834303842f0dbe261c36492f6865b0cb4052842f26750cb698b81510c1a181c2ff8611065a27bc4c191cd14e90cb698b832d0842274c4f28987246e24ba4f2d31713a6183430386df028e1b1c1228963822e24ee7fe900d064e3ffa196d317028e1b1c209860d0c0e091400a801d24021b7c761832d1276258c2e09541267655ca196ceb31cf20cb4761497d81ca47624a7c5ad1859245e4e08a39129e27942d691bc84ff10244654151828e008c2da8a11083e0544a608e6e82a34c4c50892af04fe27dc0a88433004e00740e386110c0e1cdc879842106ce110c40c91cb122e25f436b896706ce110c40f88411032472ca8a94d70d7e0434504937d0cde024c24184aa92fb25f43ea8a1c8daf15c436b49f794224aec4e9427f9422549c4fb8a1526262844a938611083e4afc2da875f0d3a549490b80d9124a4abc21087250802549c82d86110c0e1cdc0ba8245048642bc85f90ed20f2422c21f81ef0c4e0544327881b1eee0d9c89e827ea6274c4c3b68a0087470e8c1eb531394223a1c2da8015004e2804a3a80c910fe526295fc5ff0c22549c3954ff58e663fd2812d025257d39de1e28e76a3d74e1c9b14297802a008c0818296942347ac9898a110bd625040728fd2a3d74c4c4a091eb14214d160498f7a852f091c1219345052e107418b5345848e090c209831701494c5e1049316a627051c96bc0150046040a95dc323028e1834303841f28b64b5c36f92bb02a24bde1a9909ca5771b240a852378b5a594a8ecd03b022e419a4aec1ed07b524ee49d86c912b944760f481f50ad1441620285b304291c2e3a7870aa2031b249a246ed8dda545287fc3c523b115362a68532a1e70f1c48b505b877627da812c0e301ca270280fc09309550cce199965e828b0914123814529ba0a5a4bed4bf12f93e5e40c91cf23963e2a75ad0771fae0bfe17f92bb1f8d292621f881d0f06091412187bf2be21d324bac405149124262028eb491ff23fc12284351282101421f88191036473c8e587ad1f162424a5489749f173c1cad595149eff3eec83481d320b52fae4e4834313dd25562d685a912a929262e085ad13972fac21f48ff884a259a260c245048e10cc7cb421181c608421a0c5b904390a5e14b931311b60d7447f429791da29241af89ba828b05144d489db06ba27ca0a2c14513760d444e5414586860d1c52440a5814a4e0421789b713a605144cc83cb27420a5c1a394f314590a5e3c594f313a6183430385ff0dbe28b434186c909aa459a0a2c42f13a60d041f5824904860a5c0a283ab088e428214bc607052617fc122824321e6441422382a921fe1a241518f7f09aa44020a2c6110c0e1cdc21789d306820a4c2188245003a009c121814505360a5c7c5956b22a645d48b883cd0e664bdc0e38a1d098213542b54f8b888e48da0a2c607052617fc12282432246111c154911d0d120abc7c584d5223d02969c0843112ce029480f9381085e00740118431028a4fcc2ff8611136e23941a281170e56409280fd01f270102969c0842f014a274a80fc42f13a502962e38027014a27dc48b851b144a39ccafe8940814b02944fb901f28dd029605b80a4a8df090c4db899925db09341a09104a03f4e0422392e3136e26643b583bf06824bb24c7c6bf131e0cac193901ea7e727dc3928a14a7430f2caee5381802a091c00e82490046104c95783ff0212001a9a0c6070bfe1a1299fcf89053e43f27cbc131066d) (ReplayFast.packedGroup 6 0x5a742f790e505e64d2c0ad90e90be2403a157c00321820adc1658f79006a0b24858909f058a41ec14982af0f1e4924b4e93b7013e4392157c00321820adc1658f79006a427c14988630f39076600190c1056e0b2c7bc8035059242c484f82c520f60a4c0ec82af0fc21e54a29900f104e127ca2142af855e12ba1b6c00321821c0c84f90e505565b0a15bc2b70e0e43c215bd3f521a909de16881768007000c26190d482ef0ecc83d4081a0c639d48074003a4de000a02bc3b32119000e001909e805f0a4c15b88308007020483d863b00064a5c86a40038006403c4138f79005e437c8278031010241ec02b90e50d5a053c7ed943f21a903be8588747013f3b14878405780ae26fc86a40818006403c01790df209e00f404080ef21ca027c44292491d2a016c7ed409f9ef2437c15684ff2192027c3738ec281df3de486f82ad007a1ba422e9249110a209c04fc4a11359020601c908d21be0ab402580812492221449990e50dd2027c864864304ee5a9c858849b058e273a04fc04b096a11ea040c2ad1d2a21847ed82f325f1000e04f8003098e3de2001c09f0936000c83d802f21be01740a68ec901021a3c7ed409f800641ec01c908d005e437c827803d013e0c8c19590e901de43940bb8f79029a02020bbc02f21be4aa413b90b0810300bc86f800320f60ab4827803d08ba1f843ca86e9007242340bb8e9f20c6432404090d481df000c83d8039211a00bc86f904f007a027c19590e90cbe0c8c319847f001e48fa04fc09f1ef201740a680ef21ca4dfc7ed89451d921b9c25090e909fa4322077c2ad0dd2117417d8992813f012c077809f1fb503be4a286e92672439204fc04b00724234156937f21ca1ba422e82fb0fba20141b6814708fa5a4431b809e8007413c31d8003006e00c47ed8f79098e11f2001c0031ef2131c92540038c76015c01790df209e053415c80ef03b2074c85890630006423474687eb0f2a224473240038582505c03f828926564324191863d0942000a077d24b01de432425890d481df492c24d82b928a61e3493f805d26d500be8278807201e427c26290c9005e423401c84b320f500be2b68f79029a00c402e86410966014483d8fdb05560be4066802f023e0c8c72582c921620fec75387db28a500be06680310f421e8c3cd92490f2203bc1298181005d131684f904f281613147ed889b211a492c3b9907a9137131401c924b20f5201e403907b2d364352418d247216112ce259924a900f413c1d9908d213e502c27f8fdb21921dce86a82f9007a4ca47bc82ab029e018c40382c921620fec76d468f80b643921fdc1d921aa226c82743b38072427a04fc09f216109de86a9301013f1d1c876403987663de401c90c9013e43042b690df0c3a13f449990e921ca1b9c17d86911062403c74693df0fcd027e04f8831201d027e020803921920ecc7bc8077052a092c13b832500ce0fec7ed80450ee6051c25d84fd21d2192c43287e70fd249249aa845d0bde4394179835f0d1e027c86a468f8c521c0c34786bc8ee70ecc7bc83fb1fb60114033803921920a5427e815f21d2192c43287e7249217bc17981050196267a1fdc0670072432414a877328a90ece1d990c1006600e486483fb0f391916456873c8767018401c90c9052a0ecc86f86451d9e219474690e90a1e403a767c0330fce477c924809b1d2a117424d8fdb26fe4392418c039104f13fc864479d89fe403a1fdc3250072432414a879d08ba439441383fb21bd209e03082950c8a128c41891df01350fee01c83fb21911e7603087738fb2477c432873c876700e486484ff201e0a54a058fdb07661cf627e90e88767192c9f44039852a01bc3b9882700723de424f90c121aa502c7ed82f9029e1cf4874879d014e439201cc82709361dcc328806f052a3b3c860804121aa00e41d990b11da61f9c924845d0bde4edc87282f321da1c0c30093fc9da7219474d90e90a0a403a767c82709364e343b94ec38a0a43a2413c4831d851dce86f88270ee64f2c74a4827a1be194414a824b04ee126c250849d1ef2430486a80390ee6012c04f8e9500e21f6480791df1d351dce86f8fdb0ee6126c24e940f21811dce328806f052a1dcc7bc928f013700cc30e878d0fb2220c04d927b06be19da3b9c61d0ca20a5494787d9104e220c33b86e921ca43c449990c100821dcc12c87251d8b1d3c876415d9d1a403a01cc651052a057c0ae8fdb201e0be401c8e9b2d261f9c8609249099a218486f4ec3a1920a549884eb389fe0cea0adcb5b02b6556c0834e99883e598a73cc62b0c521d5a730c233046216447304e3d806a4d6a664c013001e0732610c16303aa06da53ac04927d9299e2f584cf0afd299641196ae948b0eec4e549d38686274a4b2c5b112c928c60c496d0942b0aecb4b4a118b823b4a504c0611d3111ce023847289134abc244425b8c4e096a4fbc229184127ce07f8a3093df0824a0049e5883650aa4f1cf0f291d274e2118cc88d6326cc3584269946e09a2145c41d051527261039360938300e476749bb8c52278a4d1c6a10bbd267621288e286670d148ec424791be1074199824691bf107446f4247848e092405d95f6930f263c81f8325228d0c564db931f136e267418a869d0002091c12486b9130d26764db824704860c5c20e89b6930f02ec1ff4983802a))) (q (ReplayFast.packedGroup 6 0xab4123801500460be417d82af1fae040608092e309820ed44a78bea855f1c044c183b52bb90ab612380150486008c850907d062a0be40848fdc854f090c12280b70a3e0b6213bc343062909c61238427014a28020ecc247014906361ae831482ef16b42d88a6a82bb09141219341053641f20adc8e9283a43f4153911a82931ccc017410b83565342077c4332bed03161308ed8814340440a48fdc813f0a0ca83405782c601943b8403980ca03349c9402fa13e000e02b803921be000c860802f09463de424e90c900ee435424d80a080af00e486f8003218200bc2518f79093a432427e90e9093603bc03b809f2162015c83d909f0dce03143f387e9111a4d543a390f121da1d3c872869110ea3f6c92e82c3264a4232062c03921be000c860802f09463de424e90c900ae41ec84f84fd21aa03142ac90630f1642343329172818b00e486f8003218200bc24e90c909363a1484684ff02b9015e04f90b1005e000c860803921be127486490d509463de422a823b008203140f581f120c6413c0b1810b07061f643ef87b1031a083c27f909f201e015c0328fdb0ee201140af80cb02050316017849b0006430401c90df093a43242518f7900ee266c7ed909f00af00e486f8003218200bc24e90c909fa43a430d86e700ad027e01c90df0006430401784a31ef2127486484fd21d201dc86a849b0c3607d44cd909f1fb61b9ca34907b00af4f9417c87dd100a3a943ce402f805e427a01dd66f2bf900be00190c100763de401a80570072437c0178883110e49fc3ca8863201e141427f90e9219218fc7584081ad7e08d2017c0570072437c00190c126ce43a4282803921be435401784b72192190c00190c100763de401a80572852403a02bc03921be427c15c8f79007700bc26890d4805f020486480ef0006430401c90df0c3603140178f7902ee43b402b9227013e439401d8fdb03b219dc4438795006a056a0ecc03921be0a4c15d82b32162559483d409f813e05de01c90df0006430402b92270e8e188c86a90b121e2413c2f581f30b01056e27f909f10c6403a077c03921be18fc39e40c58072437c04090c909fa43a4373909e8103427c01c90df0c86000c860802f1ef200d415c90d501024da437090f10bd6510429240818c86018c441888724fe1e54724941b0a821ed202bd09f110a20cc3c78003218200bc7bc80350072437c15c936710c643a4807850f2192018c32190d50916506c2a081d10afe17ac878402f8006430401c90df00ae423404090c90c8600bc84f90d5018a03bc419888526ce43a434c90f1201e17ac03493e7091503be00190c121aa015c8468075018a4d44827909f005e00e486f861b111a489c924862321da03bc85881f508a22d5c23a907a81df01d400190c10072437c30d810b20f643c4024863904e24cac179865f21d21d3c373934d21c9031602b908d0102432484f803921be190c00190c1058641ec4d090e5058e03ba017c03921be00bc83d82ad213d00be02b908d00ea00e486f8049213e00bc86a408180ae423403a803921be427c86a808101430ab4017804920f5020602b908d244a427c02b908d058641ec0408fdb058e42c486a80750072437c00190c109fa057c874934926ce270c82740818072437c750873c80af00e486f80570542427a02bd09f00ae4324040935d201d020601c90df0006430430d909f00ae432476a8ec280af427c0408057201d020600190c10072437c30d80670c89015e84f803921be000c860861b0a1e43a4456806b20c612fc86a4039810242340bb80a10ca643a401c8f79018a4f5c864804900ae134c4e7868b201e427c381932f113a4392050c0391ef203149eb90c900ae020484680032182056ca0184510142413a0adc15b2161028605090ec82b700e47bc80c527ae432431780570102423434290f10df643a484f829d2761015e062805721a9031601c8f79010209dc84640578102423406290b100ae41ec24d815b053a427a0adc08100723de402489cf0c5e0a0449f833b19a50316040908d02ee00e47bc849b05a607d4040908d0c5e012425e8689018a43243298071213e43a48078899105e439201cc081211a000c860815b2162076424f90c921aa427c01c907b0c5e4aaa0ecc081211a05dc0ec906302b642c4040908d00c2000c860803528060b3c82781d3213e0a7c04e878f0f1a489c8ef8623141243b48749565274a3f6c95190e483b3056c8588081211a076402b907b0c5e0b3c84f8a0921d209e637e928a83b3435497890c901024a54846415b810242340308003218200d4151827902b61fac3ca8839013a43540eb906325e2076213cc003218200d4040908d093e432486a92f109fe418c84f8279201d056e040908d00c20a8c15b82af219213f40ad42b7855e4324040908d0a1e43a4504909e855f020484682a32631076695a90c882b74234874893f27f1015e02b80818006430432c82b705260b2c16282c91ef241ec84f90b1006a020424d849f2192435497884ff20c6403c0eb94530f1e49249db836d27fa43b2040c1d9209e000c86082b7058a41ec31382cb1ef20b24858909f0526091415790c900c627047ed80810f1e49240ad40818006430401a886326ca02020adc00321820adc162907b0c4e427c1658f79055e432403189c11fb600d416490b10526) (q (ReplayFast.packedGroup 6 0x146453789890b5e080c2e387f10f82213c29b871f0dd2257cad98e9713fe273435890b68dd311542d7845b08b2080c3f8884f27a614e2371c45508ae5872004c00912bd131626285730cba287a320c47b08f2003ca32463b88f226cc31b87568c23190446844c5800a115430884c5218518462da80050a2611e44d986370eae13163b489f7001324ac31d8a6e800b002400284c50b5e1842369d0b7219a4c8c86246118a261154aad847b0a3623e41b39092898b115422c845b0012171c10187f1108a13b406c84c5118254543088819084a1104202921712851a3e03b80c0895313ac4248536801300244a1921701b225a424484330b6a173428984a90d1e0d44369851b2ab6549490b841f0412115422b95bb2cde39bc121933309c216942af8b5522a91b4eaad9525242e107c104845508ae06443568b550486006427081bf0b4a58fc8aa468f88aa278434789aa895325a4244843313aa485c07b94bd2ab6549428986c906a21ab422a84571416239c48c866f01261bc4254881711511ab60c882468d3306143df468f8d4e0d74277922d108622a2078c66f0949002630980090a362352004c4050c26144c28d88ef084e19bc91788e106a21b247968440800b00142e382030a26115422d845708b200244a589570b5e1e143f888c7107a2114a8a84eb0dc61292005c367276900262d98405084a080c22d84590f0a1fc44638821108a11043089514800b1094101800b0012001422d845912a2101434785c70f0a1fc43bd88c710421f043e78ebb23a251e410b822d0f3203c2347c5b114b51a062db841b237e001c10f465d884e1892322c7250f9518ee22a845b0c75190622a845b11f2233431dc5b103065aaca54462588b6115c39994bf0b865322311c5931e25186e3bd91ba8c27115422c93630b6651aa2a5c45b08ae1ccc2a5461188aa116437284ea8c0f0f1c12b45ff8982488446193088be316bc52f458580b6430a29ec53d0b0a14fa2bfc151047115b62ef87af2a9515161b184428a3f473c8e5893a89ab11f4911827e898b116422d877a85c708fc17a82e2898316142c187330a8912fe20f85b9274d12f637892092a290afe85190a9093a429215ec5b50ebd08f60c882ac83bf100c9f141558ce202441e4836529661bc40ef8155057e0af43a6874b0d221b140328625047912ce8e082168963081c4c585a488fb16ac73143fb8d7201f4a7643b3883e59fa1c1d1e91b850dfe20d822086ef0ddc1bf8b3103122e9a1bfc181030a30ba1bbcc09170a060c6e0436d8d2a50121aac15f008a01c4960806b133505660ac956886430b44386431f858629d2003c0071ce90c56003837685ff001c38742f9800e3aba162c0070cb9005e00380168577001c74542b7800e25b2157c00712a50ab6003892c84d3001c13442a7800e29ca14ac0071fd109de0038a5c84e3001c52c4249800e294a123c00706fd091600383208487001c52741d9800e290a0d4c007146d067e00389f2831b001c4f74177800e28a20aec007143105460038a0c828b001c9d44109800e1b4a080c00713f102ee00389f48173001c4f540a5800e2772035c00713f500ae00381a8804f001c3094023800e00aa00ec06b2635001e00e80070526008c38393408047001c122824324f9007600e80070526057200ec8df014a04040a888ed0176001c14986070bfe258c34480b912360f2400e8023004d040600e800706aa0c5205dc007048a090cab58007048a02ec14a82ab1f2902ee003824504864cfa013c007048a090c8848295224d008e003829307b500760038245048655ac4b182930c0e17fc34484d522d900562009682800f009c4cc8007048a005400e8243048e4abc20f92172a4a02ec210843302ea040401194ed125e3a6416b82d50e3e1a0437d80c102b207640bb8a00804726640038027255e10cc90b8247048a00541218023020a04240af82d88213091c0119217002a02ec08281012a4a05d4957842103b2091412187010dea3a1c38f83a305aa0564850898702ee276a013c007004e02ee05d92ae804f26640038101048a009c12195fd02120b5416c967b0e023aa2084c027020257f4a929217083e4abc12381d9048a005400e82490486042416b83ab0d0250240608159031a53b437a833b033e3bd40a2419f848a28f451c8a3313b6119c47b9002831b091412182d70df60cec21a4177828a05dc4d48403078e29220bbc24504ee55b20a2c245122624341a1956c8213485c957824703b20914b3d8ea90dee10d497c833a8203107c2dc82470bfe09143088243004654bc3958e991d0e1c0473780b705b1001e0ec82710202001c500810912b6091c49b8905078e10fc410884d12aa398a084ca0104e20404003831521e62f642798a62800f00540118247021205dc00e8007048e00540138243017648040a2841921423f2c0cf875520ee26c4822410193320404153831e82ef1da415641019402040413889990c0e17fc122824302ee0b5c9718fe30486054412392d711b60bfc15682b70e023f5a0bbc3b51282259c4ba8a24820309c40808a0102ee25045128a2d143a10142d6818d2c3d05de05d9544820309c44cc8a011282091c4db82ad080a0adc080844110361eb40bb8f3c82030ab415b8247055e040215bc2430e0a41da080c0150486008c0808fc6855f) (ReplayFast.packedGroup 6 0x1a8e3c584430d460f149f78b5885670acc46a48d181fe008a159cb050566234470a8c450b5a16fc2ee886f0f5a4d8c71548d185662c146ed8367062b23a4b41840518390ace582831511a20acc70a8d650b7e109c47b42b3960a23b447c83150566234448087779a0e3512159c8d10b7e353c1598e0884a31a941288302856729040e885ab01ce1a9c45c886d10de21cc8e787f5102621443d58787245e0c0c27884ef02a6055c3798ca10b1a137491484a3006a044c159842d2b8608ac71e87770e82058c29d43159bf60c54480c5a90b56388a18acb0511da23e46ed876f29da0d9c2df841f0bba240443c819910460d0422180ff076a0c52480cb05084e16fc4b084011b6123e658288cd27fd1e6ea9281970f36485a47bc40308822084717884d08a523d60db800da5d20032477c4270b5a40e238bc0e70d4e0c120b7c71702de14ca476cb050fb6376c1b38dfa91d316b42d58c3691ab59a458241cd80fe0732361c6bb0d66009a351c78b171119b633686a30de51a7e361869f0ddd234646a88d091cf28841a98dfa91c3238467f834f19b923861b0834b1b11237e613834f1801236e46d8ccd06be345a46dc36506ae3592260c25d1ae1000e001815194420d2c67a408188660b9420d887d010213040a882452b124752040c1b90322020246ac35b06be3852468cd4f06ce3592466c8cd1b120d9c6d248cd869e0d4c70a48ad8812085a44ec5c11171226e02581fe91331ce4510802e9123041c4318fdc910f16dc43e841b00d6087c00c86ac91070eec221487d8836584243dc2e50dfe1c1479083190bee09ca43ac77d101121864308c4490c7218c07380e517dd218e6ad80e3186d21866218735180121760cb80ff2d09005e2db801682ab1a744e94005800a0552171c00505c5015e00280568073001401c4777800a1dda42ac00527150036002800c8eff00143bf4809800a2022429c00510f917d600285f49097001443d477d800a1df23bac0050ee921266278d7c908b0394429483d8e821bc241cc09302ad20c616980c6905f419c7834829a1861ea62f590b68f4f045c0a987a70f52473c409947f189d209e1a7968282130b9420d843304123b7478d959902124a948eb481789c2561a403c35b1a0d073695281cc8fe30b9492047e992d65b8c0a583088fbf0d5cafd47db8af6425a3e5c117085202441a58e528f7f31dc39a8cbe8f6b19c41c883bf2a251ec62198f31046a06e40a8479daa4a001c90b479b81ee1ab23ccc5b92d891e4675480c88f1b109c1a891c31d751e2e1e3967c8f0b10c42e983b323a91dee1e389ca8ee70d4421185868ee356cc3abc7ad210d1d562ee887910463c5a38ed46120d9116e3b694a688b3596445c44558e3a009a002c0050b7e11542d6845b08b2555c941471d8a5e1c7239ec6970eb91c3e21195e28e1b03640ba83408473174408082388deb195422bc65d0d09016e22b8ec700b60d0232ec62b0c523a62312c4971e25184606781f926b20114011445780aa502499c8e9888ab00144a195250b7e05d450b845508b6115a2ffc5d10a9517c624b937c80b7016c74c452388021c94291843e8b1f17446248431242e549400382348a9716e409982331cd2556c07981008a8f14c40e18195220d14dea92921701e6556c35644c59cc2049609581250045130621981510461115e2d484570a7100160028a268953107c2dc8b550682015441484810c663a6222bc851250503c60c284c4800b115c07880050b62080432e4457895203c437a95390e3e3a2434e85c3000a115422d845708b214dc427885510b6152c4238547040613ac0d5963b12e112a607886f5000a115422b85a70b5e25449ca953902ea1c7c29e884f10b61302078c6f5000a12a407889590e1a17c425486f5057625fc101945d01b2115422d84590b1e211c2768a5e81e300142d884a90a26295437a845508b654e438f853710aa210407886108a97116c22c85c30fe100162548a69000a25dc2168624800b17fc002870d095258ec15d81ab12b2152c91088c3245e532c49e4005800a28fa386c4a90b86171c4ac82bb12fd17fe0028a3f23561c34387820108ae19742ff89708e1f080425485b30cba29a2386c4a914d1197622d845708b2170c399885c8953285c254865c8dc713b4424853881e3115422b80f08cbb197428d88f48cbb1bd432e857308aa1c3c39e8a5b12461b8c41f88510e1a16d4a9c8951272a1c7c0ba853c8e7b1c3c37a865d0ae6115425489270dc620fc409873d12ae517406c84ef0d3a3a2239ec45508b203942d984ec8e1f144c5268a51095316bc37a845508b6116474495390d3a1c7c254470d8b621bd422a845b0a6e1c7ca9c470393664cb43ab46f5800a280a374c4f90b49197636980050cba1464525465d8dc21b4c0028513146a19bc32e46d38b92184a32ec45508ae1b4a309c5b50eda17b2308c51914e100160028a128a47212c29e44c58e4a14f2004c10127210016002851300121bd200bc41b237e03dc10f80ff002d002637485cd098a001400485230ed219745389547037e49b4308895f0c26146c4804611a42e556c06782468a4717342628ede80130024262851308aa549493790b68013131400285130012148c3088613120e115404986f7a16e4f047b746f58a32295a374c4c5000a144c22a845b08b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x239c29f8e6310f2208c5a083c71cae234c48f834f18da08a462688e984ba1b1a473cc8d0a7e398c43c88231e2e31f2470c2a709da174410385d50b7257f429881c3046614342b7916f11bf3a1c77c8e9891b70fd4abb89c4854f175415386e111ab1dbc443c52510c315d486b453f8b5216ac65742a7854e2184443952f10fa320c6458c850b56398c437929910a21cb4a9292170d7205d40c880f71d32008c38f853f08ce3204466c57526a5221e15388612a5e31fa430c8611e2e2084426966708fa32ba430c5bf10fa327c64e8ca50b521c9422985b92a4a485c254886f292e05d40c880f710a214fc0118467193615d417c84930e0e135a424c1c1296120f62ba8524905b54140bb87a4902f5434903842f10fa0b941039525242e57dc0c881e503e653f407b8023092e15aa404c1bb00451efe2d58ab72a9a26923bbc1bb032207ea389c5750e251d9e17c84d68ec727141ff471380460be4a5146ad804603dc1bf44ed8a8e55d4121815d038a04044e28816854f21f4123d54507e6551c0df8139048e1ab4a9040038a46020420982a70d725b343b1800323fe4e74ab286c68007020c4748b05183a1c4c582852309da1d8c0418c1d000602044748413079a112c21087770ece37b23bbc1512cd91d9e6be897d1929000e2ea87390ec62c1400187da8ec7020415385230d72020c4748413160a57541fa831904ba3074389c7131bd913b604085232bad0a9e041852301022c1415394a711d216fc2ee886d0ec61efa153c5230102529c0408431160a1754291808311d2218415384ed089a1c4e3898e6289db2c1404185d511d221842ea88e909da1d9c5dc8e2f0b7e25ba3b3ce630e6a21bc5bd8d9d0f5a2592291c0810eda37e42918083160a30742df95411a89148e040876d1bf202043b3842f010648bc291476781021db40418df90ed61ce460e85ad005e37ec39a8a208a4716fc1728c1d0b5a148c2ee4763a39e40ec6be471390de1eb413f8db0875f2524a5683ae89db38a4474886101ca0a9e71587351b2d063612e91f506361d3c7a1408381022c142dc818d09da479c041951b1d0e18c43958711054e3c34b6285191bf200bc64a8d45144228446f642a781022c140c684ed01060a9ca9280c90b9607cc30942a79d0e16e4a8d91e7287a16e490f80d9294e0a9a041c083010213b40c68b050ed6104c2dc921f01b21db4153951f11b6549438981f3212d1c4e21796e88cd739bc06883ff0a770e74a258e990bf6567a041c08109da556ca9281910b72487c07b802309521dac3b680d9031a081c2098b05054e10bca8f920705ca0ffc4f3935f03e60e7474c93a502ee1e9404184d70a490a9e39c82a7005e239c29d44ed8b72020427696c5031a0ecc7868b050e7200bc64a8d4523b62882276c0810b7213b4a8d869d243e03640c68413160a51dc39c802f192a2884214866a89db02043b684ed160a37ec6a2835f0fb51bc62ef869fa4ce269229dc739005e32548ec8a2089db0204276853b019219b675483d88a7702040c6853b160913b604085b9243e0634582853b2a36529c18984ed0b9603247548e872a4a184c987857d099e1344aa48fee8cd71ce401788e7192a28846f6811728ae160c3d344ed89da076a29dc76d1bf213b421782e50a75176600d800f034914ee2ef852390da490464a44ed8b7e13b43e6884889db32c42d587be854f38c46d191cd197906362dc808108624e54aad80e18ba64fec0c640818102146407041798e4a1d3208ac3fd054d03866fd8ded160a02046ed811502f203842768bad2a5e144c6e48e231c320eec78b87250cde530a276c5131bca37cc23384a9105103866f68489084e0d9c64a8a1b01c112262198488822b37ec6f68b051bb604540bcc4270016307208ac0811bb62c144668b05084e04548e689e901c22deca9785132a4a35c46ce85231b1d03862e383c71cae535c40c881f0226043c8e791cb0f561e1cadb87671cda19b40d686c50d821cbc404877d011603840ab41158bb2109c08a8b492a5e144ca928c87196e148c65441158bb231dc364897b084e395c40c881b103e472c40987ab0f0e3aec3b1866b0d3e19b4378858b0b061cbc404882d242e036429d95e902ae13b4018811502225a540bc877c8bb3549490b873902ea03640178a21143614ec5ca88871a8a56846f9453b8e621cbc3648e571032206c40f91cb102621443d587871d76055c41c869f0cda162c2c18589101220f4276882d0a764c82291c17509830eec2338522810302046fc44b3a7920cea18ac5ab08ce1764b7084ee8567101425940819bb60204582890111da1dda040c2b31bb6130404086b9083a2c1446a8315069e237c48b8d9681032c1447089010db2107435c91ff01ee3a643638639009e0b9404085bf0bba21b48e791cb192a49048da8f8b07e606ac47b93dd013e0a14011826903221c4c0b948f78d8e0fec28a968c91c324043cd85bf0bba21b48e791cb1dd63254b008a20898313046ed85bf160a238423e84531c452386213887910462384476c35b1a892386ad286a388860f1c5b444c19bb60acc35186b9083a2c1426088d5a86e47fc06c8c1d12d63252260c8e90bbe21bc43c87ad1046130406c9189166e237c3c546a385661ae474c8ddb2a4a15ec1d190a7078e2e52260cf170d460d3c47084c10635) (ReplayFast.packedGroup 6 0x30cb2880451dcd1fa635c81bf25ca25142b5852f238e125439482688f2f0d9c1a7836119c1017e4748559082a017c44387970b5a1fa436382a704ba036421396551859221e02f87970b5a1fa42028427110e002c64c4887910e32d230cc619104123b665a873518e5017e02f943711d31e5c20288e9084e11041a785ad1af2406c46548e98f2e206c41087ad109a4d8cb338dea910f0d9cb41483b8cae15aa02fc7970baa1dbc41d886f10f21eb44119363110e175402f8524910f181c5c9483ba07a1e5e474851511d2123c24d85d5127e177c43691cf0ab20df417985410ede432c2428833107649243cb888721ae130c26884cf21863dec870825b20fa097447683db236a2854859491f978640ec5fb48e9803e24fc2ef8879104621b48e7855912ce26fc48f83c511d22f5248fc2e5082a247c4e08bd504ba0f3c76c87052165270620a85d50b02435c853870500fa0f6c1668318937f2fdc1a79601088626fc1da9681212526fe5e38bcb08ce2f2249fc93f0a2a175400f922f137e4ffa02fc575037e017a49fc01f245e2fdc2ac85df10f2208c2ea834f16d629dcaa3810d04ee0574133893e937f0d9c1a78c04927f110ca9e893f076a0364043968100b126de6208ebb17fd1d561a792e68e7b16fc3aa41458e7a05124d6c5ad0fd1267e2d685a9184926666358181167d235624e90ca802b59e400a84f3069e2fea1bfc41d0b2614bc3ad837f0eb903be17280ee914f59748484559914e235428a85589317013c9604559803e266420e88d50d7259e42e7898b135a177c436886f239e1eb42ac89b7133e2f14b008bf8936f31fcb008d6a93631b8417990d7219e1c1c37f9097219a434431f86170d221aac445889527561b3c803826f064e13fcab1872d283e42124d6c98b003e266420e88d50d72173c4d685598db21b1c8ff804f2582040c19d802109c25a340d385112d42156491282c103ed26b62ef886f0f5a21b48e79679122a26b41a796012d0610145e049ad9ada4d8c5fa498b8baa007c46a85811316435a4ccc999114f007c4538b0f15e22a644d5d3e12b65229eb3c88a692eb17544ba49a987ae253c8594999803e59e44cc85df10de1eb46d48c15133f09fc95881891c0d266646a9437003e59e42ef886f0f5a2454603840526c65a0c1a78d6c802b5a0c00a84051811264e0d1846520a1262e0d1904b06ee1c1c84b90cd0dee431424b84ff200e5a840a5899b1fa51bde24e84a10ded121624392b5090a01a484786492022512487545078a0e154a4c4cb250e6a2ba24bec97d130f261c24e95ae930f431c2518f6c92fb42d485c84a11ed523564be85d511a9260e925831a92ff052c8504837841651323b3c04b00aa07e20dac3eb062d02769d990d680bf40a429785a10b26123c2b5849b044a22fc905873719961954499813901663d8401681d10b9e15043b3942500aa056c834805f090e20dc41d92e90f2e06d404e81631eb9017e82c911500be3eca4aac541090a121c326806d12a925d62c0897492fb17544bdc3d7129e4fda4bbc4050ee525d60d18974857f5a3c02582be92eb412c232c465153e2a240c08af692e3593c212896d88522b8a4b5c3c715f925a61eb894f214d259e2ea852492c7106c10f4961a4de503c10d47678ace1494298876692bf07040dd892292b71acc4acc5f91d31255e1a7836716fd253e4a7894a92ab00bc2ad906492a7124c26b4951829a3da24a7c3c707762e024a5cb8f078236a2491c5f1242d0fee1bd86032655007e00f962912960fec453ce6310f2208c45343fbaa5e0fea453cf1715dd0fee4a5801f2c52398c43c882310e21e0c94c872d084e49a42ea88df0e3e1c9c39486bf041e2a041e38e570e9a19a437389f707f609a449184950cce1454453494b803e2bf24a2c59327b523e60d588f8928717dc32a848109ad250694c826f15c524fe87d85de927b2714afb493b884e10ac6ba492b81ee24aa49bc4cf05b124ce0ae85310a1a3c4a2bfc4330afd24be29785688f5f177c3d78156925b45dc7d1849f22f524ae07f810081af165406b492785ca2412356c9190d5a332a491c0ff1237011c1a049198ade244e3969298921b14342b7490781fe097c18d4905883650d2481cccb1e2523de1e7825d015254b2476c8791046595448f8c4c91a321e441192609013070440446ad8d7e58ca2f8c0f711a10dfe35d872a854f1ae48ff401f854e0dfc00f85f111da55d421685c10baa0c242ed966d24d2593c086886d0e5a1afc0d5937d26061ab22f8c5f111db16a42d58dea803f0dfc153842d0baa23b4aba85032cda49a4b278ee90e5a1afc0d5810d26fa4c0c24b848f21ae030400f48ed8a0617c621685d511ce398cb3692692c9e3ba4436872d0d7e06ac08685cf26fa4c0c740437faa5e21f420d82a70b8223dc47685a70b5216ac1bf821f1b8e03dc0c8840107763c5c0118ef31032070435f91cf23963c1c736810d0e5a17c2476c2a711ee21f42169525242e064407b80230382125c184966d11da49a247cc6bf26f91ab62e785c11d02240c2c98531092e1ab247bc87d085a140ca929217032203dc01181c1092e59b49348ee911db1cb435f810d26f9239e20d85930a620dfc10f80ff0349238603b95ea91a7119cb0e48978dc21c1438390cf219a1a4430b88970d9d0a9e47082a7191a)) (q (ReplayFast.packedGroup 6 0x472c26495c32b6e545439688f8933318a4adf4491892219542b5495f87f205cc4e249498992198c669491f96ba26945a7468d80920f3487a82730bc317ec9064295803e1dac4b341c78cb615aa067c295019e53cc00f40cf9292173c00f840f052a1124218842107ee0fd41f993cd038e04345e89291019e4f0c90b87530e9e13e42d281a72cf214bc7748e630d8623b4436886f10e619ec8e787ad0f56178448f84d10d19247e08681f712be247c072917d2bd226624afc9f7197648c45a645e1a60e15442f040cfa5222f4406792cd0e26257a0e3c01f052a103c22483f507e64f344a4848f038e12dc2ba84d1099e13ec16d82910036257eafe91b285230a4491f865f26f9071e4a4801f052a103c22483f507e64f3424785cf093610c4149895f00e602f426881c70a621594a2784b292bf13ec4db895f037615d42f0804d034d26de977832f13434b3ca92496f84be52aa4a4c01f052a53cc4b348678a5e1cda333c94923e9135699c94090ebd12de247856b2052196c665408589260212185c14d20050a5614a801f07a217542c08515052a177c43787ad10da472c8e7801f07a217542c084cf096e134426184470796103c2e7830b021a141427c896f260e1664ac980af0cce1cb42a785a50ea6219c26a95b3123d1356b3c825b09aa33ec6ca4867acf2177c43691cf1e0e09bc63546678ade14bcaf7836f260a0cc416c866704c2219a4b7c10d0b9e177c43691cb07a217542c0849b088e0f2c1049577046a26c42a8825f0b4e0b642c787530ea248fc18d863d01b254f44b784d50e4a42fc86e90e3134241e24b7c4d50b7e2e044b78c068617007c1e885d5052a16042e784cf096e134422383cb081e312427d89b723660cbc4df937d0ade16841b7830b13830b64b35923e937f46cc148865b05b23a74ac249b789f6173c10388e701fe250c18583ff136e559c78c49b7840e13dcb3049438b9e0b644a19567043e176496782910add250e32d966b2c2615ba324d2cd062d166694895fc852b007c3b58294890f0b34961432fa5de46cc1974295803e111c1e583d1081e259c4df848709fe4c1c4c58bd10ad6164c2cc859f0b420dbc4cb82e9254e250c14a867f04c20b62243c9bf12ce007c223849b0526150424785051362097c05a909721a243147b7907300c6192424393b124fe421404d82c9219913562df8df7136e0d4c26a49bf92ce126c149848f2d420b1c25944d59b2a13546b749b18b9e08d40e1815c931f14c44e2836e866b55b483f83352129262e983902892ab486c4c5831885473e648a582a3223d251686690850542425a48cc9c50ad30ffc1b796070ad10cbe19781c69227564c5e894b891d30b9420794b72435073e0e78f6e91ab312400f4763881e10c411881c306f61d8a445c5a106dd143e28791f2910f18bc343483d9f6a4312384c20b24891ab69c282910ad5187e8d995328ab310ac4c792688993312c39a8c588967425c84290c526ba401a242d29117a20692134c5cf04d20ffa1b7d5ef07fd09a6af785650ad2125c91e425b8b7e177443691cf20761cd465d41238aea40a2036c94f07ae400202fc8d521c1007e03685cf003e048c02f85590a2a1ac42ef90c310da5654b6694970e4e1654134849522c6327c64d8467193901b600f81230ab208942a085d50a2a435c2c081d12a8e06fc13b850509fe419482890eb2196058c036864925fd007e00f805f15f9007e091855906fa007c17989670936123c86590d709a2130c4aa8f7b218620cc924825b20fa4284133814f029a3f74960901082470dbc9d982e50ab2105400f86c7054e1ae4133825d246a048a1b7d3b30ab2007c1b786b900fa017c20a9679090a15d40fa81eb03e223a4443883d2a561bfc9be872d04de35d2242d3b30ab21ae403e86e106fa0bcc28a86b1219e42dc38386ff0c3e425c86690d10c7e1a44355888b112622543c093ab127e096c803964920e50dbe00f8559276614544a240cb88ce375204ec6bf29e9017e02f801f0ab202741b786d90d720b9420a93d9063248d438491b30965017e2ac809d06de0b94191805f082a0df400f854112ce126c24790cb090a20cc41a92490f461324065858504ba3adc4e086db14ee15d417c88092c891616179907d062e096c2c244c9a1420df4179802d04ce565c83e8f7b0556094a065c41506320c7491a8267020640440658069023d0dbe04e805f0ab2105400f93b3054e03642df96250bb621bc3d69189152d048e08180d30b9e01f436c882b0a21027626486e1013a007c02f96250ab20bcc2e7812306de15d435890c30d725654b66949721ce1c9c2c9861f04d206a431e849521d6432c34886ab111649fc7588f7b03d624621b7c4c90a2a0dbc04e41238ab2027426485cf003e017cb12841500fa1ae4091857503d607d40f888e9107a221ca9586ac910f125c443483daa8a551c1f987e9ac920ea2264c09d0baa20f42ac805f013a17549d9896709364c0c8658955106649244e0825586fa0bcc149825d20fa09542f7861d21861324870409d813a26fc00f805f2c4a156448986b9082a1fa4b1289b093830f6c8599621150126fe86b809d0a2a007c2ac8945882a01f406386b904ba4fbc02292c2927f0df4179829304ba41cc12d825504a642dc30a802d090123a620a8eee8d6311e431b86b0910f) (q (ReplayFast.packedGroup 6 0x11948228ff720923f1419acea320990a8e00f840f05464df2186c4b7099e123c2e7849b0526021416c811d131e15bc32d95852ace0cd4270802322de1d7c18683130e1208842328ff720924d74821432f92ce126c00f83cb07a2056c1498005091e0dbc160807f1d2248fca92863d08ca0cbc7a8803320810dbe00f83d107960dac4b3848f076a06ac24d8293000a4b3c2ef84b310e2156c3dd802f2a4a11947a8904903ba4a6a1b5c5d506d602d4292436b803e0f440ad92ef04be2f440078967091e12dc148893682b7007c218840f0892007c20788d50ba210c411a81c32aee056c157820907960dbc3a986e882b7174400f8431046a070c46d815b016a259a0adc005003e163c74185d1086208d40e188db005a55dc1e5829302b64e1491f863d12ce126c197c1a308ca3d4494e904882b7007c2e88431046a070c46d825f05d20b644b3867b0dbe123c24d8293099e270a002c01f000a529c0ad42958d725b34ab291c482b7007c00280c9052a51c40ad90eb2142103c22784310842509c8478327065e04342748ee918d90cbe808814b029a3f747bd882b03d207d44814295800a428400f840f089e10c4210815b052a43aca13908f064e0cbc08695311ef60a7c8158ee918950cbe808814b029a3f747bd882b018e54042688902852b007c002840f089e10c41798437019242840ad90eb052a404494883cb05260fd419789670936123cafe90cb2b264ec418b82c1211d0cbe14990eb21421b8428a950b1ef6053c7ee84ff259a432c03d87e5211d0a56149832b029a3dec16982c721c2423c373863f06d63a6a147d5850b3e13842928575091e048c94f880926da487213cc5811e2509a6433856a84c33a5431f83271e15071e248868483771a5432984b881ab0354324415b8a0a056a0b6c6510919056e002801f019205b400f815b07a21bf4969416d82b6001400f816d0376071c27e86f90192103c3469480838f05b400f8005284e1afcaea846104d106ee0ad8005003e155490581bb09fa43d406441bba5aa056c2ea84fd0a4a15d426b848100a213ea0b6c15b000a51c400f415b800a007c207816d019209841ec815b274a506413c415b82da09840ad9459018e145426884fd000a007c06481bb00924efc0e341bb800a007c20781ba82b70984002801f081e05b406484fb07b2056c36886d50df20a3cab296cc851f0c6496183f9009a02e41d8415b89f60984002801f081e03240ad83132aca1d620adc261000a05b4a1384fb01b259e40ad85df19e621b443791cb0f5a247c4b2855917a5098614a86fd003e00140b6828f23660a542ea851509fa266c4e082610352312419795550e225b3214ac005003e103c06482950ca60b3c151c6df05d2407214ac28f09fa1754292816d2366007c00296b10b9e0a5418989c109a21554905837f0ac90a5627e816d051e46cc00f8005081e5ac406485cf015e0a544e0804f0aaa482c3b1832f06fe15ba14ac045090d0a3e00f8005019213ec20782cd03774b1418b416d82da1e6400f416d800a05b432986df0d2a53b20b6c55525aa007c00286bf02da06eca768313140a103c336844b055209a6210902b24d106ee2aa92d5000a007c2078e870b7227941fa844b13921caa0b6c55525aa007c002816d1d0e53b41898a0505ae0f2c395416d8142155496a92ad1d0e05b412e872a82db0d04743932705ad0506089810f0ef9033e41b85f0817f55243ac4005803e02fc05780050baa05b40a0840f2a3e173ca8682e5085e0dbcafb8817019e1d4c2d2850b12f20a3c1fd81bb121905b6207951f015e5434172842f06de4b1c3d292750cbe50b4007887b02461492067c2e5081e2552002c2690a2a007c05f80af04d2033c247922f240e10bc17283232bee05b429785312c2a59e4731886d10e621c43d587ef0f0e1eec3c19241189a32640028b4082db173c14a8141247a15bc38c920b02da25e2057c001015e0a8634e92bc84d302fc00f8f0d12cd033e207842f05ca081c1ff922f240e556c2dc92172a4a0e5438480cf04d2141c4f342698b9e10bc172840f06de169414a81410a1605dc1348978852b173c96387a50dba580c99b856e84d30de40b6d23d117e15ba067c5cf04d20dbc38c816d0e6e12542b340bf817e0a5406785150546007c7418949081e509c2ba82a1079a0a72150d42717a2123c2ba82a1024615ac2c9852f22de1cdc3af8491296a49f2151c2950a2a123c05f8575003e3a0c0679427096e1324151829da10a425c14e90a6854715d40f496a0817f0a5428a80cf11f2546405f42a18f3a527c48940bf91f20a54067801f081e0a842248431129226fc05f82a285430a5424785cf003e0ed42238751137e26c411a856b0f96398c39688710f06425c84282a10e9526c614a8751137e033c1ec801f088e23e498389b104ce49f426996a48ea3033c1ec801f088e0ed447c85cf052a1d4411a8949a05625223a8c4f90a0a123c24d81ab00f24c1c72189b104ce177c4e1886d10e215448e587bb0ea61d4448f81dd02ea521a4e1d097210a43149d890d091f3033ca138295003e033c47c89bf189212dca8096a0937f13442678460817f01c426980bf055123e62478c49099340ac26447cb8b0616ac2d484e90a7e1f2c5d542a3854602441e48fa085472dc41a582a2899316fc2ee886d239e) (ReplayFast.packedGroup 6 0x152c5b888fb17ed08e611c831107f5121e2d585a917550c460028015090e16acb138310890f16fc21182b706df0d0c56842398ba2152c1fd823906de121c3c5834317cd08e609985d10a960fec1b7848709221ae4211878b07b20d242008c0717aa4fbc12e8e5501f603d411c44918f160d444fb4487884610141ec436f965e14742d685bf06dd0fee6ba83fb002a2bf2230c0ed15a50cd62d683350896406c74b43fb8ba2152c1fd85df10de1eb41f88dd688971cd470643fb9bae0fec224c51d003d0fee2d587351bbd0fc67568c1487b30f1c9d643b194fa2d7cb0d8d0686ff2d7c74b8b2c86df2e644bb8b2e86d71cd461543358e6a354a198c7351b7d0a963538c32820302948fa40d78ba2151c06b80f901e60494080823281af17442a382a5098a040409280d6854b105c0ce821a802b00141528d3d002a0d146ba4015800a00541528d3d0662039c23e88730f562e3c41c85151ba90cc61528dd6865f21bca068872854b001421382a5065e5694410884d1a0e11f42d4878b17550cbe3c58b62802b001419782db00290cbe0028295002b005485043118f162a1a186cb210d922b9a16dc2db1b1a0d7c68f42db86a60d146a942d79a3e039c6c242b78b0e177420188791dda29ea152c35b069e3472151ce971599035e8ea83f501ae39a214ac3671c6e0d6c6954275858a1a3a113c249068108860a78f68802b00542ea85150edd01b613a8053009e0d0200ac0050baa4ecc00a806d00fa56d4a8584190442041c37f87050b02240c9c284970c1a03040248eb51a3908862dc955b044256ec060406d802a00144a783d721225864036810d2a1648ac7b48fcd029e589c2d58ee9061225b2036c01507ae253c0029091052a417cb0c806d044e00ec0838fcd02965894934832b15c100ee002841f0b7200ec1104295ac320f5c4a781ab260e56d40368f69029a589c2d58970802b4ecc2e78015052a01f40638419054604fc0608049008e08d41f983b107521ca439381a9054a17542c084ff056d0b16022891a852b4ecc3838294857f173ca464295857e04fc1eb894f002a175400284ff2aaa265c14a42bf802a0a8e2e78232802b4ecc00285d503860a8c0ae801500fa031c4ca92f90096012420c8581054a13fc37f8705212e431486790cd216e3f4c86886f7111d0ade0638293058e431486686f713850a9637d870105a619e433e8779075100560e182a302ba04e49d9894f07ae13fc38382b712ea0afc00a8dd4854707149d985cf000a0a8c03e80c701822654024804508320d048ea83f307620ea43a787290e4e0b1c75a81a90c1a34845af8d251a462b344228be2854707149d985cf000a253c1eb86ff0e0e0a94288956709c204041518107212240047e682bf215a3a8c85242a5800a4e1414ac29519824242151c41f1cdd0a8696a82c4852b0b5c16d804901810a2e34d80b8824710bc17286251e26143c93a40bf885e0b94207831928460ffa00cc00105420fc2002c019003e02fc00296291c7e2ab205fd22f003102d69c280b51e25006600f8123052a58e4002801f052a103c0918019089e0fd4af3840f0f321ae405f85bf2c520f44aea828b07ea097c18e92c1236648fc2ac8ae915be1dc454942958246007c00c840f2baa03241fa82a32d621ae414a831c8547006400f80050f3214544ba42918cae1592146c51f212d048e00f876b003300641488123000a0a34430868b21c219c458441238032509c4b380052c520c3400c801f05223a0c1518575054a103c22383cd02450a8e56385a90545048e58a8461015602cc0f4898f02450c361488575091e173c00c92d3061a52ec2b2430d891e007c1488e83000a332c08680d485472b2c55d86051549035603d842d01a90a4600c9427003200142ea828d052226fc2c04291a10a425c4a2829f0d16134c7b7428d95962aec562815b8b561cd208eca47110e41aa06acee900f502d69c2965a8033007c00c9471003e006400296b11326259c24785cf016a0fd4482801f00325ac44738e872a4a45bc967856e816b0064aea801e80f72adc03cc735155100660ad801f000a103c00c810d252201e403d83312ac64b3406a923f023a47d4301837b06221084b148ee9155901e600c829300f2259c24d848f09a214144e1407982b60064146801f081e0b5416d89670cf613e426780b5052201e4a5842918b9e558c08e86c30ea63d2205ac48f260e09a44c54019851a00641489385255a0b0c165944f00ea35844b380b51112173cab3937d09a24c32148c2a300310a3e9258e710631040e32e868280330a342ea8967061a00642ba828f096e197cb094019803e0a34207844907ea0fcc4b3830d279a123c24d8005065e0a4400c801b001e0a1c2ec95fd020611949e190451fee41247e292d906690cbe00f828d081e11241fa83f3061a4f34002815b0b7e10840d5807f136e2b8491d96852c4a593c3df8ab2861b0a344b3848f09360a4c16d84cf09650a360ad801f081e0a34166830d00e20352186c28d058e0a8e2ea8525091e126c14984d109650a3600f815b000a103c1518967051a01ec16080d4851b0f441e58485091e126c2cc959308ca3d4482290491f8a0a3482142a3865e259c24d836b003e0f2c1e88447000a103c2ea848f096e133c18682c1052200642ec82870546196c2a789430206)))) (q (q (ReplayFast.packedGroup 6 0x3a5c076936e802b4c0c1f0400d80b235e400681112cf2163c00a81112c5214fc3e696008223016400a800502222a1c0068b671f022ccc331846f168d04460e18111002a0164006842b24d20c34331858f11d9070e02c8015000a044421585bf0bb649a4437830d0d921eb46af9535187504460068059002a070c08883450baa1dac9f8916c822316fc0068059002a04442ea85db0ed6163ca76886d156602ee9f880ba8223005402c811103863e0460c41c3800a3502088c335153a16fc2ed886f0f5a24e458e401580b235e4088851d0de20052088c51d00b210acb298df08217123c06a407b858a030202cc00d00f61dac02c85d51c9902ee2e780d51d02125429780ba80f7016403d896681173a5c6a4407b801a38cc02c85ab0baa160403d85b91d1e12a4aad9217216e2d6c84b9007011651f4215860a811716ac39a808b18e2119c63a408b9162042c37384950206433203dc059001a01ec6c085d50b0216ac2df85db10de1eb443691cf1c66173c0a38413011631b408595b71e0e3a0424a8497035a14c4297811117ee3a5c25c89a701d600e2088c0a50d860c7418d82e9138a09ac013408b8b5616fc2ed887310822dd459f8b7908ce19bc0858483094901ee2d5873500b217542c085bf0bb621b40068e33051a326202cc51500b216ac24785bf0bba21b406a851700f60014045811118f503568e591cf0b9e458cadb80d51cd904462d585bf0bba173c08584c918b5042e2df85dd10da473c2e791632b8656dc06ac59f0215022e2d585bf0bba21cc3d58517000a123c2e785d508561cd413792690e5a191c35f86cb01aa198c6348b4d130a039c1a2872f0f5e0cbc0a9808901161aa408681110bea56143bf84d9040a096c29693ae81ab16fc2ee886d239e035403d810d08be56da02cc5ab0b7e177443787ad0a2e001424785cf001a163c02c84a705460dfc23b84b906be1a9c26240598a2e0014006858f020e10c42d585bf0bba21bc40987ad091e104c2ea842b0e6a49a435f84d524863f4c26884c300b20434a9e834517e62db44b28d6280b3082411895852ace070c0e284d909be138401184f105e21a741ff875f073a50bc1cd805889ab2a8c74b8adc89930d7c35380e7098b39ec35f832e89732f8c4b28d2485470a8c549447788ee03940738be288ef11dc54944a795da3014aa08d2a88eb10ac59f447183aa243a1d2c35f0e2d0d561aa92f885b7189c23a429585b6051c14a42a18aaa0a821ccc3a5073111be719878487b30f142a242a7883a0a9a001c00500050c86269832082b301c40ac40af828e02ba1d8c4251df5067e0f189bc831f0c4c0cf403d807a063a1b5c41d0d721d7a19ac00515ad0466201877a811f106405c875a802b16ac2d48e26801b04642748119011e00540068335084a4a64b1986470baa0f6420193f1112e435a19ac015011e10942e085dd10da473c115830903564a6439696330d7e04342ea876f0baa4df400fd30321ad0036006808f002a10942e081190baa2ddc2d5873d0bba0c24b19929916de21b443c810d0d7e1cb48e78823045606ac19a801f0a3a0ec200fc5d5003e03f446f86b906d50cd65bf876f1cbe3a1ca768b5f0e4e0cd2006c119001a11262d685ab17f900362a08119011e0054212800d0b821774436886f10f2473c3d68823045611241ec840317c6007c28e85d50ede4492006c4250b822ddc4888b2d0b561774184886d10de21e48e787ad104608ac8db918904ae058c0328c21006e037400640158232005463640f188ce03c2047c119002a3614637842d0b5659b45b985bf0bba21bc3d68873108221c43c1886d239e08ac04781ab0e5a49a435f8ee9021a361c9be851d0906123c57188d31b05023e0d681ab085a16acb36872d24d21afc774810d26fa120c2478d831b1a27642ea876f0cde407c25581d303ae023c3a680390e3e084c7438bf8889310148db81d52b150cd64a686c2856f119c25384eb03a6448208cc4b9002a046415b853f0f16147c2dd42b78232108c25c85bf0bba21b419a84490cc6147c28e8005056d112600a851d000a58dc3c543358b7e177443c88230e6a181c4fb41198a0612e422484290b7e177443691cf045606b40d58ee90232046c086866310de1eb419a92692cda1afc36586cd0e5a4df4247851d000a2c344758ad30e5e3a5c54c82070b72107c90b95252ab639bc06984d50aa62c3c85b847108de21d2225c8df01fa0daeb5d8340866b112421485bf0bba21b48e7822b035612e4331886f10a2204c2ea876f08961cd4b368b130e5a145c70284c5066a0daca768e870d3a1c7c3db8e12898b112c2ea876f098a0cc4014836b040e16e446f94ed0c620afc2c083e0898b3814358957b1c25112600a84b908561cd465285cf002a49a435f8c9d0b7e177443987ab10de1eb42248c611d2e2f142dc841f0a3a2abcb0c8e6f0766039c27088390a22123c64d44b9890e12e400a84c5099217042ee887910462ae433184490a3a29ea264c735173113165a385ab0b7e1cd42ee8b4d10f2208c55c8449167912e600a8b9d168616ac39a8663174a147454144b788a62eaa259c0eb07f7058c01c43118b8216ac2ee886f0f5a21b48e7896526ea03ac1ef8ee9045606b401c42398a2e13f4aaa401584720fec1888005084e00545668a7d0923100c1ec43118ba2) (q (ReplayFast.packedGroup 6 0x1eb418f836888bf232c1f8c3df297d0da61b48aad01ca259464942f1960a148c001889085d30bc41878958839b0ba4439411f839a14742d5800d0b7e047c22f82290bae21b48e583f088bf16ac6ed826b863e323208fc1cd0a3a38cc2df800d045222e4436886f10e2473c40987bb073616ac39a8411028e00346be92b9076a529464a85ab0e6a3c1cadb8a1b1a8a01940d686a7242e549406c817509e213bc26e81e1023e00d43ba87a0839b0734135851d1c6616f42d585db10da472c6ef83f1934a48bc6ba41cd84d614742d5800d0b7e0fc470a8c2708b2177439a8d4f10de36243d68433026211a41728eab066e07346dd43f19c6609ae00685bf0a3a16ac1f8831f191a16ac18f83691932116439a8c5f04d631b21f8cddb0b7e32542d585db10da472c2168ee92a2a37ec60e810d0d7e1cd422c8d7d258e35121cfc131277211a21ced55b13410e6e39c814886d32f0c18fc42d1dc90776a658c6c822b1ccc137400d801a007c5c9400d863e00340028114801b00342fe81dd294a045600f811506d2007c08a84911a810da62128c90822b045400f8dd6858b10142d685c1084a176c4e584712c9d077600f811503b909e6201840517d907760ee85ad183107762df85db10f2208c6eb860718310456162801f03ba17542df8279000a2a1c5b395411666163c5a3811506d109e6162801f175616a42ea800d058a007c1cd8b330bfa2d1c2df85dd04f221b21cdc01f058a00342fe8b47085a051c2df8921064616b471f85dd1dd22d9c436886f0816473c3d68215042e56dc01b83fa858b0034917801f192207741cd85d5058a177a1cdc5df0baa0e6c00f886d192209e690b80f304f10e6e006801f1922051c191842d0bbe3064507886f0b5a1eb471f964f1dd2350479e81ad01d200e21c9c3592bf50da643685bf003e12da158c2b10bbd00ee353835d00750cbe2018401159d0c7e917800c86231afc25f401f801a48bc00f430d8b7e109c3bd403b880657441f28058803f00ec00f8b40851b180492b41af8c6618dcab0401f835e2274436828d0baa1dbc2ea801f01a90a362ea803b035e0a342d585c10bba0b1608a886c856f20dcafe428d913a21b4006886f0f5a10bc92082e505d617541468279aab616e48e795b70356035424b827900450a365b18e97165d084e1ad839e835f00ec0ee851d000a17042d585dd10f2208c5b18b8f133a2a020a9c4271cbd00ee23e828d10e61e1c3d5886f102600ec0d785ab0baa0adc0a981af000a084c62f42b78076084c64c428d842606bc5564213807606bc109415381ce1a9c1af84f102a6027637784d90139084e43685d5022b042c292403b88fa06bc00285ab0076077408a8119991a1e2c1ad8c5e822b2abc2df8aa7084e046205dd66f034900ee0d7821310da473c8e58e6d0e5a545435f95b7035616e400283b3001a175401d80bb129a045212aca970493039c5f3421388fa06bc002800d10de1eb41248f0d042509260d78005051a0776786800c835f11f428e88791046095412481af03ba00342ea876f084e235c63e878b1d0e54941d382b704520d7462f42b785ca236212ac1dd04923232096c403078e58b2093c127025a008a124c5ab0b82176c28e81af10da08a443c882303ba0034124947904aa0f1c3c583d9198a472c8e785d52a2a03547c582b70ede1b9c98182c923510956436800d0baa106c17280fd11b247fc2dc82550726237a12ac3d7129e0ada124c51d035e08a40ee85ab04aa34f43538dd910da473c06a95b70906123c1248dd4856f175406a876f260645fa12ad4a5035d0926439884110de214440982b6835f07740d782c50619084eb2183c7049106be0ee851d001a06bc2ea876f12f6435c2c0821307b659548594213828e0c8c12a87d90f3e048409a9010805330540148da8835f0b942ea81470b560c8c3b7897b082a2274436886f239e204c0d783db042642ca0d7c41506fa428417985ab052609748fa831901b21a742c287d90fba1e7c4028369236a0c2427881af09ba047a109c86d2396473c1728f0704263e2c08680d9062e058486b84d1063d0c362d585bf049254fc1e39642858b17042d585dd051b21bc3d683f1078e0a32109c86d10de473c3d695b703aa084c1e38c14851b17042d585db10de21e43d6882307e2095cb16840317cd09262df85ab0bb621bc43c87ad1046590c213843f09e608e62018bbc846324a41de8b8283bb003421782312dd21474a5281dd242e036411c83cb2cf61a7411481a91152317c1468c4c84730b1411841dd801a08c428e94a5085e5ba41da8411040e549490b817501b203cc162967b072a092434e8601263a04b435e85fb0e6e17042d585d50bb621bc43888130f7613c40ee84d9035608e419f42e98f0e0a32162d5fd2ab6549496785b90baa09e629885cf106e145c27a82788547489406a4231801a08c45e185bf04d6116462f426b8b7e10bc20782e51ce609ac63e428d86b25362118c2310a3a22744368873108227dc06a85170906306caed8c16846308c4006426bab62096e95285970d3a1aec0008f011e3602940969210846310bc0a38323113a21b443792410f5a0b9474b89b50622350a102c6a703521feca7741c3906e008a0d4c5ab109a210ca7b408f8b9e0afc93985a5011e06a424a8cca822316fcaa6876080b3) (ReplayFast.packedGroup 6 0x66c01144bf8b72479c25cd4ed287a3a1a25bc2e52bda4964952810191ee0402253c25d079e199a252c36306a2337a248c2e70251123e28b868a88fb351c4c08d7e851710641f983f5075a1d3c14544779bfa00ec6a3447587ea0fcc1e793cc848314a4322423f847e0904408447188e2362c01d8da688e326048778e1688bf10b423a4445a8ba54e474486310eda16d42098e6f0d7a034c304869508bd0fc62338fec87bf0d2487f4397a97e22f4ae943958cde1baa0b4d20705ca10bcafb92172ab654940b48395105a17c21bfc73316d10c7e3998b7a861b1ccc59b411ba996046a182c5290c3506ee5cb851903750b863f082588577039c35384450fe50a861af94b30ffa24c20ddcb97061a0b8422d82bb03762ec459d8b7f1d121a7428d8a8b05421f3cb0091ab16990a860728813176e144c2778467175106ee170845b2a723a243b683050aaa0a840dd887721c2432c8478671072d0c16170845b0eda23945b842bb85c21db406494bd08b61db475482bb28ea517410395391d1218c42da85cb0c42144c99394510afa12148b7855528224df2170d5391d1218c434e876d0b6a1af430486950d2e0c145d88b6d08e22dfc170831f1676102c02c834507bd0c1674495390c621af434a876d08e20c144728b76860b11c42da84130eda3a24a9c86310d7a182434a869708be1a7428d8107060a3fcc3648b5f06fe29f43e3835f0f0e0fc2238c76d2921117ea3b831f8576517410385cb0a361694310966f24565424299430d861a2e6418f8b8e88970ca4222c58329b50c7e5c98b63063e146c22280e7150111161ae8403084e110440f87870d4e274c1f8d22d0a262dd218fc3f116ca146c5ce8a8306be039c353831f0a262e6a18fd22d1146204c18f84ee87e311145c9851b07e2146c244842708962cf43538e5f103e1e1c91685131689112e5b184270d4e397c40c881f239e472c3c395b7297e39b491681ab01021cb436b8b90888b11145b38b3306ba146c083939f150d111628d810707e2146c1828fca87f716cc8c443f186ba0d9c53d411bab6e3c1c0b1811b11e90f7e28d8a8a861b2e645c98b8f0a360c342f58a8106ce425a1c5c5670ad614bc905946287133c24ac64387883a1aec315875e8623107435d80c4861b0c3418843718dba1994759430da97a0dc4186431f88ce2e7a188c41d0b6a1d741b885cb0a3617b405388290a260c4418f8467173e2cd43878a8886e3144c2da8371083a1d741728323083a428436e90eb0dce438434586590cae0a4c84790cb1d2626a43f3837d04ba49242c24371883a1d74359875b017226a218fcb75150a2e6c3878b3086232dcc2138310861b0c34850431196e629f40058b2c861b0c345b9895714f90c361a8835315050c1618280e701ca2caa182ca7901da29ea13fc0e52bd2111413f42d785be4902162d5b707f63c1a12ac427001506060c08c0b030a30d20c0c1810306371a070c43101c100a60068029073637b2113c2eb004504b64a783d720bd046614a838681130aac88c4029805210dc2d5800d023200a42d58109011200a400685ab0c3204b46a24089811200a42d5800d02122c1411394a50b5637ecb1987350d7e35f44858c1d058a3252113c4370baa1ae41e384f30896307208fc5bf1042213445c4089805210dc2d5800d011204660a381090101022601485ab001a04240448b050b5623ec1868c0f0806529469b41098e664a6204dc3e7071502262d58401061900a6014800d04aa16fc08f808102120dc423e886d10e6472c3d580890232026c21987331a7a1d8476b86bf19da3cac0a188812aa6278c113409b823e095400680810b5611c2044c00d023e0954040837108fa21b48e581090052046404484330622215a044c47d10da472c1f8847d10e21e0c3dd886f10261fd443691cb0b561ccca658857297e0f0416b8d1f13b20f941ef87490e9615b438f87230e4218fc74c869d060e0c14278838909b650c40f0884b0112026a08cc5ab001a020418f811886e3003408f8255010216fc2d5831f155e176c436885b161e1ccc2a483711281042601485ab001a047c12a80810b7e041c2ed886d10de472c3d6826b001a1754a5f83df11960422135cad31d2e2a62084cbe901ce15ec7e9402984aa1754014876f001a5b6a014c029001a047c12a80810b5609ac22f810908e31ccc49d966c88bf003408f8255010211f443887830052175446f871f0e66252c3a443f1a99635aa135c26b010100a6014800d04aa17543b796da80531b84006811f04aa17541798afd2db61ae4014857b219e1bfc38390d1219a1a4430b863f0d56224c4468781110a24fc1f883db2d3d0fc667e8677108a2f5a070c5b92ab60384a924255823e095400683698736020a178c229134a2b8212ac11f05e20da4083800d07e211c412a8be708be27dc1af87390e663faa22fc76b0e723fd21f8c5ab0b7e176c4378a970f5a3a5c56c88510f5a16ac294818312ca555c272853886d30da4917836905e211dc1f885bf0b56175c43691cb10de1eb422f849088e316fc2d584710bad0fc62d583f10b7e16ac2eb886d239648e442b43f18b7e175c43691cb10de1eb424783f126ea2622248c9f70e6a2fda247caa30e6a2a4a23bc7ff06d111c643691cb10de1eb422f42f1801a0bc21b4c00d05e216ac2df85db10de))) (q (ReplayFast.packedGroup 6 0xebc07d81bd06ea06820dec3cb279a0fd48e441b9983e24246fa419380020744892851d0edd035e06b8e331b66000402c80d7294a307c0c9842f05ca37bc64b85b32482585a0c9c51d1b66016406b94a5000238cc60f8d7f1bfa37bc64b85b32a2e1f247554161826a076419d40d79bba36cc00083b905ae07441eb80d682033a04a0880d481af07440d180d7208e4fac60840018a3a04040dd800101920f348114001820206ec0008059240611d4218950d017f02fc6fe412f94ee04bc05180a4825f03d453b8809284e135405240bf992e35fc0dc8cf6815b10743a7928d07560eb418981930922008c05182568003016405680fb083a04040dd812f05ca10bca8f8135246649d400d84f70a0200041388825017d0006172869d0d761d4c9088001252657da097cdfd00b204040568e3301b252946bf8c972a2e23043d68db3183e4e646fa40ad80b2107408081bb037a04040dd812f00b24f0c1e8831b083a0c7428b8e210d1602b40b08dfd0d9235fa056c41d015a028c22881e9269e1d7c2c9895e82c3058428290da825f016434e86bb0ea637f40dd81011afe016428b8e3308ee04bc7108c970d92545c37688c5069a1e1c1ca8d08825f173c24883d1016e0584234812f09f2097c0e1427185ca547cac641bdaa3e04d40de4179916a05e20b9d54714ee0492095c2450b26164411a823307e604ac092827102e50b5ea528058851b2ae42d8840b1032206c8e787ad1e0e56dc8c4821500ca03a406d817c84971dacb1c422383ee02dc455416582ca10b42e393090eca06dc39783730f65035e0d195df208d016628e80591bf902e60c48725298a28c202cc22300b202e47198d50817302e4719805881730164917822300b202e414680d708ed02e602c824b01723a0c23b40b98172092e02c8e3307ae088c5d18dbd07824fda02ccd470496016416b950d01710b5e02c824b2a5e11f2146c4b31851092e02c824b0972104ca8f8db319ee0d64338839328be4262125c0590172092c209847d097e0a3467b424b80b202e41e8847d016e01b4a92921705aa0b7411e82870cba01fc34184cf03f902e60e8810080b3351c64b84b905d20b5c0dd8381085e104c6f78c1f0d4e102c74b80ed0faa1f043e380591bf2490406a87f906b20b7c1fc82ed092a0c1c67b80b904964b2a1c0c42f2d465ba49e7967b0c02495c67b835927350ba621685c71bde35fc35394fe85af12e41748b97085e136c6d982d7080e10b41018def183e1a9c74b80ed00b21f043e387c5239649043fc87832a2a0b7c18386e70702204226dd21701b2556ca9285b9172e10b46f786a70faa37e4afe92cf1bea16bc2e381350b9e20dc26c84db0eca545439686bf002b00549be42e9897206ec23e9525242e13ac29d80f309ca485c10384132142111c17483fe88fb11f46f744eb85ae4244272c3471afd0b5e1e08db280b3102c3538e9700b20b5c3e0428d86b21c741268dcb0d4e19c484d828d2131136ea4988c08973088c6ee44b39b16260470542238966088c71644b38966088c6ae44b78d4a21d2259c35d1e3912960b18187007105f60be88f488fb11f460f42239bfa351c21b810103a247b420186a706ba109c21e881f0f0e088c01d84e4844710dc3b7835d0d4e100c08082231d0e10dc0e891ed094a17fca92857b074645fa252c427087a207c3c384da844737f46a384370ede04040e891ed084a100c1ae8e5f044620646fc810b0b0245b2196c3c7065901b620f85b929e201b2247c73328f6532a23bc7392afa00ba1d8c20323962044736872f1a1904a6094813301f602b40b04101820237ba1cfc2e5073d095e0978160843703f420d821b032221f44eb8161092204bc01141bd85ca47fc18b95c102c106e6a8b88c50f0e1b248fd41019bba06ec0808dfd076211dc92c922f064652940a3876f183e095c62b867106c6123c8b841299c6a1ef41fa81b9037a0914052812888ef496425283b1294a109c23b8cf70966307c202843d1032472c6bf94470a0d12ce252842718f22f343648405087a207c3c391fa88ef52940a384b287630ec468c8d6708ee311c2138e7687630ec425b84771e22496491784b9084e10f440f878718ce1a9c26dd22d0a2e32aa25bc3b10646051c23b84b727a23c4425c8323084e051c21e881f0f0e095c2ce84ea84af080c12b44b986c60d746674477aa5e11c63b784b8820306ec2388477020248bc64b4101883a52943b78c1f1446040223bcdfd0ede12fc850835d08ee2fc2159c5b3056511c63b790a11bfa0d446bf43b18ede0ec425f84db1e2211c43c685c30a0f57946fc44dd892e03521d8c76f097e137212bc405084e095c40d83e9076112de01d8ccf138e12da275cbdf06c613969168517186112ce2e384b3080a1e344f68cdf096f0f141d844b3a7a20cb460143b18b8e10142d9842704ae30b41d88f33103203ac0b191cf007208b2080c5b30202101421383b5185a251c06c82c124a9040609a8323028e12cc25b95ed07e6097447b81010752008426244b38b8e10142d98427185a40b479984b30761137626d84dd08e3359c2388c4689bb3c443c685c718ce26045e644db9a5211c460144c98af207f2234c2dd09b60b521cfc469086604c40dc81bd073e0294264410185ca040226dc6592b1d1356097924e899302dc0b044c58326) (q (ReplayFast.packedGroup 6 0x61e72e800c82fb54bc006407d8baa0204002807c81bb170406e845282cb114c436886f239e1eb4adb8f0700ca059a08ec0571ad103762d684250b8221b443791cf0f5a46d411691b7094a462202bc22300b2037402b40eb898a07fa06ecc6d04962264a9784490b82176c43691cf079a07440758bf701ba480c06483f3084206f4115822d03560434b36926919a61cb435f894d0a2e509c145811d03e20a7206ec5c10bb621bc3d6886d239e15040e88f072b6e019406e40eb889217042ed886f0f5a21b48e78541000a3c1cadb806517ee03766bd89d102ce347202bc05901ba015c02c8c6d044603aca97851d0892001421285c10406088c0e885db0612593c436886f10f201948e587ad104605940be89ad080a02948c48acd05ea20520beca93133a2f8a075c5c12a5e2fe428e80ea82cf102c79e80db042a00dc0be40eb800a2b8caa08d1e80af016402b80dd98da088c06e84251afa54bc224813081bb088ca978d8917f21a8472c405780b231b411185c109d2176c436886f239e1eb4a97816713e236346cd8c05084a0c248da910507f603ac06e926909e6029474b8057078a20047524167844654bc2e084e90bb621e4411886f0f5a21b48e7854103a2059c6ba8309236a0f640328bf7236e46240ba816301b200dc06681b7094e1ecc4c8877482cf170427485db10f2208c43787ad10da473c11181d104ce109418491b502ce51e40328405014a46dc8c48d231a4a0ec40b1818701ba22c434982e284cf36145fc84591a3d096e4dd94d284470164014845f001a13a40988b7a8387100c1ae85a925bd059e5f19479180904462a1802e80fb04649ff405980fa016408881671ad63a0c44c4167a02a35d2088c07d00522dc203ec07d1c66059a03ec07d000600141cd40d78e360dea03ec16701ae0444741846f082610c4227852300fa301a0cdc0e501c634ca0b3c0d700b236a206bc05902ce066c71995e5037216fc2158765118e213406b899f0bad06e63998dda817f0d1c05f419b82ce01640cd81b908621134741807d0a4506e657e819b085606e400185ad026106e60cd85bf2a8234f20cdd0152a5e30520b9c39b0101059e02c81670223044402c8029033616fc070800d166605cc59b419b805216fc0068b9d010205ce2d5954d29950446088805902cf00a42df8e33001a2e8439994cb118648843de81ab0a922e7a088c029001a16b40888115160904462df800d00fa000caa08b6880fb16b408a405980b201f46b44059833601f402c81b902ce57940b985370b56304c0888c0e82cf066c03e81668373066c03e800d00522e1c5c48b8d0b56044639981108337147402c41738a6e302a0b3c4050b7e1e346da40bf8b7e1b24353921280fb016403e80bf02ce035c5fb4167801a00a45bd8b790b7a1ccc0e1891c817f02fcaf28898817f003401480bf16f501f603e805882573a5c5b4407d82ce035c03e812b0326231c42685bf2cf2175a095c40500fa059c2df878d2bca1ce412b802e80fb059c09580d72bca01f40948be680fb100c1a18c1d0e660f7c0cd8bd5016e01f2095c12b0e7200bc3998ded21de04a46a2412b825605ca0cdc73922e905ce0b99545037e066c1f983eb04460ed427941678a3a00340148167294a59e40dc830d167604463648110837316fc202826f0f1a1ccc5dc41678baa10dc28e876f001a15ec01481b902ce50ec39c91ad23621b2412bc7331bf5070e461922129d61ef20dcc00d0b7e16b421180a504de0d0c1bf4193934a27da0b3c5bf16662cac1528b3a825710540b9954501f6099c44f40d7a3ce543c07c80f30255016602c80d715be109c0b388e31a36000c39992990b5635b20b3c05901ae208442696671add035e02c8ae100b2035a05fc0bf1cb1035e06b800302ce54bc224810882cf035c0028029063e2ddc2d5929881af035ca97816700522d7a0b3c0d72a5e0d6c0b384272b4a2084426966716f1059e06b952f0051035e21b80d717c62a3c201842708822084426966717fd035e47789171a45016606b805915dd035e1a78059086e064c06b879b129e59f206bc0590326107c2dc80d72a4a485caad8f1f2b76091c9c4816703c65a8206bc059069e108c21b800d010216f40148b6101ae2e1a0c9c34f0846064c00185bd014a302c2d58108832706e45f28ab9032620820dcc40527061d520c9c84d2cce303202cc19300b206e421b8005010216f4a9796250bb602fe05f886c8373108c1b7952f0b7e0686b1280a50b0e100c54840598326016421b800d005202042de891d11864884a92955b1512065412181ab2a5101660c9962508460164098800280b310dc211800d0052020453c80590b7a02920c9c193034254bc00184232cf204c20d0c193069e00142ea87da8327064ca97967903422f9c1a78423145d068620288268327108c0148487001a10dc0408131a5a249dc43640d7880616ac2c340bfa3962472052c5ad15a901661a793c48003016420e80d7017e082400082e50e7e04c421980ef1e3618d419b92a501f6029432f828300fe1b0c2bf838919ad000605f8e330001063607d8efe80030164a52800103a247b46ee8f23037102fe06b8059083a064c05f82e52b6210bc12d40bf81ae064c0c696b10a3a02fa0c6c0590326035c00081d1031a1dac05f418da94a107412e83cb031a) (ReplayFast.packedGroup 6 0x16a42d594071b8d0a96201829d884a1754b2789cb03560ed429084c8850b16fc29f85db10f2208c0848f17190d063602b84531a6904f664589a50239029614285ad027a05f402b80a518c234bc2e085dd10de1eb4ad98d4c814b0a1409e80a5031a1704aa0805715e226ac587418d827a0632142cc15027b0a9409e89ad02fa015c4778c5d1356319209ec2a50b5a029414e8057050a04f45674285814a0a742e082a50b5a015c14281c383861772142c5c105090a7615280a505390a961528be72cf2201a152c0a5152d0a760be8057155626ac55a426b90a61eca0ccc5c10b5a176c39a886d239e56dc43787ad0b5a102c0cc8f3d01d2058c8e78203085a08fc135418d82fa0632146c7350239073602b8d2c827b04f40e1c42511a10296052967902fa015c0c685c10bb621bc3d681c3039a3534ad98d2e839b3a5c0cc8e07031236e20e1c0a5182906365e28c6128663272052c51d2cf207342e084250612176cb27887910464984b3c85db10f2208c43787ad028e05f402b81c3031a02948db91891a6a26bc69d8351094907360be829d039a0a342ef429d80ae322c0e18c5d0076320a146c86f10f21eb441195b3197631941ae8882839b05f45e785df02fa2ef41ae81cc851716fc2138a448387015c6098c0d17ca070c5e0420b834e082c9b94285aa8216b457a8af101da54fc1fd418d9cbe3a5c6e6417d82fa0a141d99547242e107c2dc8e6f01a654940c8955b0412015c2ea85d308de090c92f818d08e21c1474342858a6e05f2138cb4b1c4507361dd967282fb07340be82711f02350a138c17d04e22c0a0e6cc1b02fb05f42df8771039905f6142817d1d0630520bec5d3050a16a42df8c15086208d42ed81ab10da216c0be8c1c850b48bc02c8271084e16a42df8401086e161c5478a9684e30a1491782711c6637646a18d7b21de37aa142cc1b04e348bc02c89ab245e16a4af28c1d0b7a396c8e58bf70a3a064a0b0c6830c060582137d54117850736917805880fb01f42294137885a0c149848397118e138c0d441158d4e07342eb407da82a1bca02bc37d026e007c02c826f022a015c0c3952f00fa2f2a137c37d026e015c2148115003e061ca978167acee04c208ac5ad06fa04dc00f811500ad04f62e085dc826f061ca97922f026e317c09e813717cd04f609b813d0b8216b42ed886f0f5a46dc8c4803710da473c8da8163135a0c8c4da826a827b04dc09e8d3c826f04dc0b3922f1785059e09b922f207a21bc3d68e97192104de1378c1b02ce09bc09b8425080617041be818703a216a422992df0612593c436835b00ca2a5c60c813107620bd417b83150a42305a09bc187182a10641e6813682cf059c1378271183509be0b385ad04dd059e0b381872a1a30520b3c1670b5a170419181872a82176c436886f239e1eb479e93d501d2543451d82c482cf16b40c381d1085a04c42e085ad0bb621bc3d6840b04063ba4b27806507d2059a13cd309160909c62d4840325be0d744fb426f8b82176c43787ad1e7a102c43691cf06fa061c0e8842525be0c248da82f500ca472ca5f83b084d756dc01c8f0684d31704aa0423980a2478a09ed50d030d04de3b5939c81d704dc09e80ea845b2ebc3ad4187805200340de8b94825700340c3812b166d08aead6886e82c30a140b04227856a0ae4854422386b63342044c08922d907fe0249656837b15041cd408981123eea0d0c22724e9066620585ad042906362dc925f1d3105f6a948c1a825f09a42b340ad85ca10546aa407d8b52045200fc08b00fa092c00f81fe8117047400f8dfb02b637b200fc07d02fa022c125801e8117047403e817d003e0f34206808b000a480c06483f307ea11d4056818d025e0c72045c15b13ee022c2d5901a82fb01f4006824b00fa003408e817d1be20f341158a770332543c07980f9055a202405181f682fb00340be811d2a5e59e43318735164105f603e811d00b2003412585bf196a2694463884d08a632ba03ec17d00fa1474040418780522eb20bec1870446047403e822d02fa06f42d586630a3a10a42e085db0342147c436422d830e088c08e807d02fa14742e0800d03a2001413c90ab153a2c7419a88f30519088e08e818700fa05f42818223037a1704331851d161e1d5c13542238a06198c28e8b0c830f016408e807d044605f428e853f08460014b0c81868447016403e8c9d02fa327c2df845310de1eb4b2181bd8a3a000a0c3c5bf0b0e029411c40b78b5a16a45e5407d80fa047402c8187044602dc0de822d188a096e20285ad0852183a116c11d00fa01640c38223016e06f41a884290b82029461e85a90e6906f661385ad0e6a385205bc22300b2047403e8187037a08b421485c1001a59e42ed88790a2e208c05b84050c1d02de55c8bf326862f8412e83cf016e393c12d82dc84cf16b42d48c40845b0474115d6790e6906f61118059023a01f40c381bd185616b42e085d50bb621bc3d68e0d0a2e3a5c7098e051aa6119c358876f218506f608e805900fa061c0de422380b2047464c853f0e6906f64cf8734830f06f40c38e5d03ff00a45ca41bd837a05f40ff952f085217041158d651c5e0d0c111422baa5e10a42e0835104460cb45d942238b52114c2c388790806208c35141ff8b823854707869f08a506f60be8cbf19420d44a97878b1691))))) (q (q (q (ReplayFast.packedGroup 6 0x15c0469439190605e4629408d814a010c02b817d18fa16a4a92817502f21044626951f045201f639a8c6c80f3029402184110b52028c0be805700f22ac457985c10e4a176c437880b2a4a05d41c88ac32872547c58d873515c901e60528043014605f402b9525242e05d406c82a500f250e457a8179158901e6a928175082201e457785c12a4a05d42d485d710da472c0bc82f10822547c55f40798b522aac55b8179154a547c03c40438146010c02b817d026a26ac60b4043814a16a4051817d00fa1dac08381a9024e0ac40c985a90b82175c437885110da472c8e7887304060ac405181d100ae301c20381af0a8210b478395b707d2043c089817f036e1ecc3ba824f031611b40468042835f041c2ea85791fe24c244314193ac9a0fc45e4412782fa015c0938407032602fc54b41a98ed606bc23c40bf8b52062405f4193951a592c5598189054901f60c985a9056205f402b81990352070c03e89f68087037c021407d8b5217042eb886d239654547368647239e3c1c089840710de080c21683e92b6e15040e8835f0d8216a42eb886f10a205fc397866f036e01f43d986a510a5070e2d485c10bae21b48e582b1261230720d4c2b1180d06662df826e8327028c0be80570325049e0938a94832716a42df81650bb621bc3d681932b662a5a0c9cafb03322a520b2caab13562a3209bcc710e6a32b209acc0915e609a464041279556077457a4109812a19cc25540e981d258d417e8fe081d3445c797916481b7049c065c5cf092e0e2a05fc5c10456176a05cd2411cb5028e052817d00ae104c0518f0d0ed60324a389467038602e405f80cb03ba2fdc9768bd4819753e45ed89ab1a1502fe63692ed189902e609b8dac8147032c05284130172015c06d806d2a4a485c0ba823d01b2021405f80a30d1603a411485ab080e17043538205022a06a42eb88c710de545440988510d7e13c426c858d2916336c09a833e81d303a47138d0f02f23872074d21519e1028e90b9525047a028c1e882d505ba0a1c08140bf8b8210b405f8dd11b9a0a946e240bf9b5a16ac08a80bf023a547c67140db8196170405c854103a20424203816504ce27dc2ed89ab10da21bc53691cf0f5a56dc7838217042a019406d80e902f623d20b2c0cb0b82029420981650b56077435381151da22f54a8f8bf682cb032c0a381991831042606580b90a82074402b81090b82099c60989fd02ca3742084c1470332301a065c0a5082602e40be80570196549490b8c7d02ea0364042810904e20a940c98cac84e332ec0c9c5bf0325042629f8cb5195e329c39a817918e6547c62940cb80ae05f463e8c9313562f0a05cc109014a05f40658f0d0ed638ec064947108420ed405c81c3aa4a07cc86b40b98b56015c09b80b903ba04c460e40b99926325439280b9091e2efa09bcc7d03ba301a065c0a5082604240be80570196549490b85bf02ea03641388137050a37eca9281750b56070c6fb4285880e16ac3538115040a175c0d4886f118e204c42884f10b1a4c24a458d112a3e367209bc2030b560a146e981371ba10a1635381a9118e4c246d84271a42e0364a9281750b7e104c2d58c7d032632fc65d87252d9e44fc42c8421101e47c41c88c588327101c2d586a7022a08142eb886f10262144278858d2916047a065c0a5082604242d580cb0b8207742e28c45022a175c5ee886d2a3e472c0c98c0083bb170422c411f98ea547c62a4109821254940ba817d023e32446f68deb0b52070eb67846b109d047e02b8dac8213015c6d68c19135637aa065c0cb02fa02dc5e1817d192602940be81088173101c05c824d189904262df8c950e4a104c51888510e665534457874903ba0ed495c40cb82fa015c63e8c07028e015c2d685c10bb621b48e593090332374a052c1091a7a09c402b80a50212047c28182850b7e14542ed886f038637640738da90e4a032c7ec42ad821e044c47a41c390a22bc45878b0b0e4a119c735870d1fb105fe392852d02fe3b2a08fc27102120294a92921702ea036408f80851bb20a946ea411f814a09c4084850302fa015c0e185db10de214428b952502ea047c6db8e012d9e37fa138c1091bad05e639283bf0cea05e41c8411f838616ac2eb886d2396549490b817501b20a9408f93091c1d070e2de85c11941047e64f82a519350426138811f0b8216ac0e181090399084e02b8d35054a34c208fc10902fa318c2d580570e7a3172084c11f0b8209c42d5810900ae070c1098aee823f0424138817d00ae0ab408f8f16855b16ac4038aaa8137026c180428b871a0f8cb6f4109814a09c408480572a4a485c0ba80d9047a0a2c2128085055a498424b80d510310ab66d784250b8216ac20182a503ce272a145c0a52a4a485c08480d902ea09c40be8057010a324c2d58403054a0a2c6404085aa4a485c11e80a32ab603cc4048191095215d446685210e26124c26b8b5b0dea0b2404242a58b56119c14e886f0bae162c2c486e2853b204c428914c850b029402b85d508e109c602b89151b590426084814701020d6c0be840300ae0a144ce873b1042213484482711b8d0a1629f880682130a14040962902110a160be840300ae0a141528901014a16fc02b85d508e2549490b823d01460a72152c057055a05f405282850b7e17542389525242e08f405182a4855b) (ReplayFast.packedGroup 6 0x378a01cc01f007235dc0ad8de08073007c28e8de8803f007c01c804305ca10bca8685bf073e015c2d680590bae324463e886f10a2022464940598b7e16b405c4039803e147401c866f0a3a17543b7804321c21a2c18881608073015c021839f0646051c64c8a2b1bbe03746fb401f80b2147402b81d1028e38cc03e85bf0b5a10b4b278ee90bb604c4436886f003e1eb401c811d0e6a36d203ec0570b5a01f464c40598b7e147402b85ad03a2051c02c85db10da21bc8e587ad011610b4b278ee92612007c01c811d015a0cc201cd1cb239e16b41008409115a4ac411f80cd006e05ec01c408b8b7e176c43c882310da472c06b8f17123a022c09e40d7994a1cd463740ad84b6047201cc11b007102260c48ee080af14744fb8043294a015c056815b17ed015e0218057294a0b9421780890b82490443688b9183102b602194a518310226a528e331785015e02b821b0085015e60a89f700ae02242e08401183222e45328878811359dc02b8089080216fc021877302522efa044c043073e2f0a02bc9f71832015c0ad811c80af015c60c8c070086107421280ad02ce022406b83cf11ee09742628a610751035e2e088b910da472c8e78f8b0546307202bc04300ae2f0a036c59b00d902fe2e19528816f0d9c8f540ad81f602b2052c20901dd028e08e8d72803f0df400f408d82e2035a044c0f5092100a60e88028810f08244994085883a579a036c5950289016e261870280b304a40214057873e0162021c0431a8601b4052841300ae016c3b5947128ce032402189ab17ce54940f981ef01123312036c0430399016e042806d040e016c2e085a90086015c2dc952502ea021c69d872508a621b44378851085a44fca4580830a4e173c0804087810e01b4052952502ea16e4042841100b616a42ea8725085a44fc04183b31cde02dc4584087810a0294036841100b617042d4804300ae2b3c331818d023a21b4439951f2b86268c4208cc3010e34dc084810b1a610216046806d00b616a40219525242e05d406c80a31abe10b439282a5227e355c0428d6481470294021806d2a4a485c11e805b0b8216a4216813108a61cd4051886d09ba349a051d525242e08f40c8955b08224ae40f281f301b63512046c06d00b6170402180571a66114c4369525242e472c0ba80d904264c240428d3680db010c02d81cd00da010c5f34087a39e56dc241854301aa34da036c409017d016e021817d18bd010e02d80df014a021c02180a302fa015c036876b28723c341d98c9320fa404408b811d049a336a02dc05b01be023404380a5242e036402b806d0822010c19981151b42547c3ef8d14822b029404380df242e023406c83330b72104405185d506be10b441789a3021a020c08a951f1cde13a467c8064822b021c05180a501be015c0369217011a016c20880d91346020c1af882f021a10b42dc85d51cde0e4c069902b19f2561202dc0df011a029404380430146015c2ef89a30106485c06c83330b7221b443991cb02161eac02d81271b81023604380a500ae01b406f804302fa3214203808d18ea32ec15d8cae811b32ec642921701b21044191951f023e0a8434e8e992a92023206fc0a300862c0a05bc6bf00c9023622b9214810f05f40518043010e02342e09541183502360be80a30086021c54f81dd1639021e55a80b705622f2a03cc5cf025d019627095848087019428a804280cb021c114805702fa028c0218079010e02342d481d100ca015c0be80a50146010c043808d2a4a05d420987250f6a16fc229886d23963aec626951f18d902362d48c7d1cc621b48e593090216020a043c079008605f402b8087011a037c2e089ab08a621b48e593090216311206fc9ab179d023602b817d00f2021c2d481d1011a01962e085dd10da21bc3fa885102fe472c8e7820306be101c21695c3116256dc7839309047e1cbc39886c100ca043c0db87b30eea214c06f8250811b01e40be8198810f021c2e09541180d021e2d482b1178101e60518b0900ae0294051807902fa54940ba921701b2021c0468407022a2c041028ae0822b015c05280a300f205f4a928175242e0364043808d0826547ca9281750e4a1ed455f408d8b522bec1468afb0b82104c2d4951f157a045457a408788262aac55b84070e4a1ed4552951f1552081455940798146021c02185c108a621b48e5807904f1021e051817d00ae059203cc10b10d9010e0be808d00f2029402180a300ae01b490b80870ed650e478694ed1d0e41f4add86b52a920a24344829b19dd021e90b80d92a4a05d420885a9026a1704331845310da21bc3fa880b10a2021c39296cf291605fc1c8852b239e198c06c841103a233bca8f8d9313be22c4ae18f072b6e0d7c12886470d82044c13581b6810f371408e835f2a3e1ebc3458ce7010e41d433881f3219904d6a928175082216a464087250bbe21bc40581370722547c628408d80f2029402185a90146015ca92921702ea0364152808d0b82198c2eb88730f5654ec09a94391e1a336209ac5a90b82175c43987ab10de214443691cb239e198c101952502ea485c06c805b0b72074409384070e4a47bc0bf853d08da10b478395b7047e0ab2093d53b0822081c08e951f0d1633ac1af866f26121ebc86690b90106021ca088986811b0294021952502ea485c06c82a502fa)) (q (ReplayFast.packedGroup 6 0x203404d42218d7a172c30984df0c1216d47448413040e517478f85a52cde15341b6408f9d120a8c11086a70559022e20885b90ed61d74357875b0c62022c10381bd242e023c041421386a60d1410942f9800204c609882f78132046a132c26508a90bd61f6955e8007000caef41bb800606ea178c0030705076e00181da85db000c77e42e980062eea171c0031e4d0b7e0018f2285af000c6fc42bf80062baa15dc0031a510ae60018c788563000c5be42ad80062c9a152c00316210a8e0018b1e8543000c60f429b800636ca146c0031bdd0a2e0018e1e850f000c712428580062ed213cc0031be909ce0018d9e84e3000c659426f8006325a135c003191109a60018e0a84cf000c701425b800634e2128c0031b95093e0018af88497000c5c54247800636f2115c003172d08a60018b388443000c56d421b8006351a10bc0031ab9084e0018d668423000c6744205800634020f3c003185107960018c3083bb000c61c41cd800630420e3c003187d070e0018aa08383000c5ef41b780062b220d7c0031b3106a60018c02834b000c6d141998006362a0c9c0031bf9063e0018e1a831b000c58c418b800636420c3c40b042105fe3b3847a82fb1784907417b8006307c28d8519152e0d9c4fb40898112434a0bccf7b03a641420bbc6b72be905c68d9925c82cf16dc8f3802882cb588457e4161880a4ddca54413d869a0d245894137a12208847e6413580ee1262091c5b71dc500060018000820723f401740b98006146c000408b80061464000402b837a020caa380b92a8900a60de80832ab6091c0949525011607bc0f1802b083e485c2db81bd0106081c2e480212ab649ac2d2852f0ae614641d98e6f01a200a40818135045219bc866410389760e2a045c1bd0106081c09485c90b6e008490b955b24d616942978519083e022c32e872b057a180428981028117022c0948021037a020c2b983b32d41022e09e81bd010604a42b98519083e048c15e80210d3a04dc1da820f02c20cbc213808b087a207c3c38aff245a27da0b0cb0b15e22c4c587866f0e4a469a091c1292a4a04dc0f281bd010617242b99549024604bc27f96a0824704f409481bd010615cc2e4871f2a4a04dc0f283b5083e485c10380212ab61464107812315fa1084197808b087a27dc40e878315fe19bc3a6413d8a2604a2045c08b161104de094841f242e16dc0de8083040e1724010955b24d6169429789250ae607f40b0855f087204d60f390a6805706f4041952503e2078c015865d026a1c0409b8e98826b197409a813c8253549409481f30042040408d8127212d023eb6583b301a6023a094c131004204a48484161a42e556ca9281910e26034c2ba85b9040e07f492884a909ad00ae32e8e87083e16e40de8083040e55242fc802b07c20afa0adc0031bcd05160018f28827b040c907883a826f1cac297871126f504d605e81c68263000caf6412b80063544a398dbc8253000cad3811a824f000ca0940f781ee000c7924123acde04140688568823f000ca57411d80063544ab78b10822b000cacd40f780062c4456d834315d5032e0018e0316320d3c6c8402180d621740de808308360084172842f2a3e222c47480f71012048c0358021240e07cca92402180d606f4041802100af15cc36940218006047c02b8021022a01ac42e81bd0106106c10387992a4a485c37a916f28421784a7e8e991d0e032c139830f07fe111c08e411f80ae008408a806b10ba06f404185e109021e64a9292170dea064407b85f105f2254a02bc02100d606f404183d110921ddc491402180d61e6400181bd010615d4010868b022a549490b81f300ae032c74c886926f204761548d1319d1015e8b78114804306f404181150aea01ac42e91f107a251c41f9916f023e015c01080f7023a1c149e1411f822a01ac8b783d1037a020c2ba801b2872047690b8e990d76483c0c74117800633da08ac1bd010601ac90b9525032217c446687990a49032e0018e210d164372035c11500d621f400d811702ee045c08a81bd010615cc03581c10195045e0de8083022a01ac0e0841b0b6e087c8df8573040e1e6ca4d86250a5e00a48b7830f0579045608d8003022a06f404182e5083604ecb3488df0d721b1c36c958d120e18e404f872b0e2a015a08ac117023654940ba879b000659a428a9103022a32246598cb9098232aa08bc0031b7a38443928e0b1b16046ca928191242e17c40ba81bd01061e6c65181170006125c06a8e47109e1cb473588cd1c05046e0018b06822b000caf68109069e4ada084c0031afd04060018ddc81f717343d840438086549207ac00308ed03be1dd824d0515037e07386a706050266001809881bb000c59140db8006384206bc0031b9d03369c8823501730fac78f4085800659a2021d217083e16e4103866a8073170c4674029a8963cd200fc76b04960212002c3eb0469000e01c80b92cf216fc2ed886f0f5a001401480b9003e000c0954005800a0e6a00fc043003e000a05cc039037a001404140ad90a2522a045c35d15a100360b581a4800b00340028042811347e40174085abaa51c41fa808480fb58146a5405988020edc1b0843a80af2024a9180228073061c00fc51700ae010c00f8039073e01642d68e3f191d016600f804300720e7c1918057028e323c6ea8a0701ba) (q (ReplayFast.packedGroup 6 0x2644a783d7053603d446b881910361eb406a810b02b60a9404982751ed1026e3b5819280d30b74a6982d480b716d4000405980b6051c0148059048e026c0e6405980b2051c014805b00d2026c0504059828e00a402d80690136070420380590fee1fd4406881b01dd01660a3802900b601a404d81c1049a0d6c20380e706020f9402c881b101639f4050c725038d026e2d98d5880d30bcc0a3802900b6039c095811d03ce16cc034818901b501a6203809b0431016e0a381308093012415180ed0385012607380e303b900b632184a12d4e00cc0d940118c964dc2004c07b02720fac004801100a6559c28d9389014214642898ccb0ba21444218843308420fd41f98087005a4a7c05a94990bc205f402d81bb250e050c0248069009a13ea034c1cf07b60a4c46e4049801e031c4ca953300920a4c034837703fe1d3c306896f1d6a3482034d04d20923fdc13e904280b711e441e402d80f604e400480532ace146c9c485190a26003c2188087037608942a0855b0bd6016c017802d012640447bd953312fe3f72016c02d12d62c2480890eb219642cc323806912ba0f5c246829306fa098c419883520fa49243d1825302420d1c85040a1a8b624ac737405b837610c494385eb086610841f5805b008e0134a2d80a10285016e21981bb08624a1c0c082930bd60fac4b980b721d6432c859905100b61d6c99783d721860e8441982db20f9014e0048139086210841f5807b045e144c029815d00f604cc08680870ba2082428c84f90bce169410f854f016e17ac2f3810d001e06ec017816112d6419486590b320a2074c68283d707b63dec419829304c654cc025924920fa3f7486194552141058610f81bb02f60f1c0b0417b982a37644228dd682c3146404981c51be21e248b5817a82bb014c03d81390a2608bc0998009001e10cc04381bb0d5a0c1428c80c70526270c0dd8305009615ac0be883c80a701ec09c8513045e002400784310866011c02a805302ba15ac356851902c205f421c416180f614642b58087037605f49439689214d057603d813907d60024026945b00aa011c2898133021a10c40438519016e17ac2f381bb02ba25ac49683a30eb505769a281ba8013057403d85d10a221384004415d8ba2057403d85b509f220da0a1cb0915362c5c585921902c101f60c7807d01c6308a09cc139010e01ec71a922f07de0fb410491ab0832107cafb85190232050a09cc07b288a4bf4116807b0a32082427c81e50a3604e40fb810d245e144c0d58087037616d40cc847913662d42116d1ab00f507de2db86811cdd07962f385508333066405bc0b71ba906660cc896b078e30540f28dd6833304340cc8b091be2024c0f28c0518560d3c3c441e581ca5ae41aa8fd28333066404981c503ca0d4c84b41e597f2361c4228d84838b0d9c3c4419983322b8c54982fd15d1066636490d0830325744534143820e068c0dd894f07ae414c7f28465031e0602097c4270856066203dc14301c206340428515028616e420f818d01c2021411680870b02050c0dd80e105f206340a3818b2a92079409781c502b6024c03d8fa0825f021c0dd814301c20be40c681470ba204bc13a8fa10126056a0f2c18b010e050c07083d68287050c14641bf84d20d3c0d740d78306035a04ece970f8e1e1c42385b3028e0d7c35388b3013a13c20c7c0e50491050e0c781bf03ca04340a181f6842b02140c641f7831a0a840c9827f021107960c7818d0ba24a04042418f831e06fe0c5829a831f063c3ff8100831f021c0dd818d031610dc1dc922f05be063c0d4834f23ed063e1dc916a831b000408d418b80020bda09fc25d063229fc7cd89c4825304c4213916b026210140d78215069e1f0c9424095831a062c133828b05e2079420081890b620c42043ce832bca021c2b98575266a07dc04a818b04ce063c38781e5023f54bc0144095810e15cc74195e5027e04a499a9545084207dc2ba954707d60fd40df8095049e0a1c080813101ee047c15f843a850f04a412f86b925820c72127ce83266a579404385732a8a0fac1fa81bf03ee04fcaf08129026203dc1878100812b04c4a1383d5022e02547b49649249907de04385732bca046a0dfc085023504fe0438573062503763f481f6810f06fc17f8287010e02c412780532a8e4cd409f86ad0ba213fc2b5812f0caa0b62043c0dd2a8e06fc043424f85fe0a1caa283f32a8e06fc0fc9521049d0bfe28980dc850f551caf29335037e3a0c2e8926d02ba0bfc308828685ff09dc02382fe850f3a0caa3954507ea0fac0df81f92c920c5cb4340b79bd2378460b80b715fd021e2da8086849f02c40ae40dd9d0604041899335049e0374051824f266a3c5c40d87ad2b6609cc06e824f9d065794189812905410376211840506263a0caf28131087e206c3d68287049e56cc06e42878846101421f881b0f5a1c3c10ac2150b620a1a189d5e505ed0c3e22182bf90361eb4152c30f054108562029363042a09440c48286836f0ba415282bf069206da188d5910ea90c3e9b1828c861b0f1c67643098b6a0e1a183c739005e1ccc67a4305a0963dbc0e9906085ff0f540fe423d8c6e0af205fc0bf297d065e60b94a91bc5049617f85cd0b6e08f40cb81251cd10c0e4d9898285fb101481342ad811a169205fc85f017d026e3e387c50ff2) (ReplayFast.packedGroup 6 0x10c471d819304260d7c15d417782ee0d841b283571aa505de0bb835f06ce331a0bbc2231a0505ce0a08055113505be0a3817282d305a485c812f218d05a609881332169058611d864b00221a443f387ed10aa4eea09cd30b0271057e200869882bb16dc0de94a10105056e094846282ab1a9c09486f282a741aca3690748137035c016809b107d0516077813d827a07d48a04143978a039464e4141828a4332077c153028e07d40a181410d164f040778171219a051427f90071fa6052c84b4153827a05040fa81430d16146c584812921990516862812b216d050e28c813c8283144c09e40ef827a059c0f7815f25e903a60a080ef158203a457140ef81de0d4c66a41419a0603bc584413d8002013c0f795248273126c245402d895a00b2099c4a3005904c6250802c825f127c016412b893a00b2094c66f0059023e34e808e816f051c05b40bf884e02fa093c1d1046104960c8812481d30d2c09e406d8b4601b2033c4d301d1004603380108243051c0b34029828e00a208ec56102dd016e02d91c6822b081c0b4410d8772338a081c5b725ea011c45b410183b6046a07ac10320c103c6172840f085e0ffa049c0930059026e2d7829c812b025404d40ef86c20d941a58d8c80f707e403d40eda67208f423f405b80b616d417b40e985a6339202fc02d00be430a073c7331609037e664927881b7036c1e483c5171d036e1868b5281af119c01640cf8dc2007a065c0010a4902d61e98f68813f46bc8d48741236102761b380e51be1026e54a818f181502560cd9330810b455c7e180e9131a459203dc3050375000e0d180030376411c03d83c3077a091a03dc20507720842001c0030452092c0c482848007000c06b81cc80d752f4a93806a805b056c28d807b182e02146ea815b1d121a743b68aff012a5304a538de91bc246ac6bb85b301ca00b4647409595fe01ec60b8d3f01c602146ea815b0eda229203dc0851baa056c74495390c62025403d8220812b056c0428dd528ba03640708c8f0eda2bfca6094a71bd21f4c6bb408595fe056c21b809b1a7e53046f48367084e02742218819239652fc6f28de1276a305c04a808500a7081c2e585b509da03bc15b88e70a1a142c029409d82b6109c57f809b1a7e53046f484371b56025460b800b1bc1026e57f835b21422bfc0ad84370ed237a40a9881b0f5a026c6d58095182e399c6f1409b813602160428c8e8137056c21387691bd2054c40c91cb297e379440d87ad010e2e440cb8aff06b6056c21b84891aee485c84880d907ae0554b3d409582ce056a042cde10b8e281c0ad8427086e146428d8de915fe0d9c0058c1702ce2e440428d3f2b4a100c35380e71032206c40f91d3239e472c3fa880b10261eac3c395b71cda037c1d284ef1dae055c23181ad0c3a0f9c02081d303ae1d040a0838f05c102160ad851b15fe109c28c8de91bc2002c60b85b5010a056c28d8aff086e059c5c885191bd20d9c2e587d51cae379440c80d509ea125c067408582b601ec28d8aff084e37a46f0800b182e107ca2d407b8a32056a02cc0590002013a02cc0012a5e0082027c07b054209bc08d801f0dc247340428109085e013c16b828d0dc2026414d840901ca232c04e87c10fe2086a027c0990536090413c40498b6e4bd410f953300e208da016c3530f4d007e04d822b031a064c0168049003e06340a38193005a026402480210d72107408a8059036e0a9c36382e501b246cc778804f2b1a4b040d0836b0842169c0808c2d06c2070202cc02d00b2045a045c087010101660168193031a026408a81470092008435c808b063601649e383d5229e4524273828c8117045435c841d23663bc404586c706320a2417395d907aa0a62045c115278e013c9ee81a707aa414c8a491510a6a09e202cc3d51fc9012604c8147022e022c01480b700b2041c024821b1fbe4ef4a2f826d1e6d022e10d808b028e045c1ab80b480b3094402c825a805b06340a3819301e20f3c1e88029019600b436c809f016a0a9c7788120805b064c0c680f101960f440a383cf005202d407883d1031a051c1e7802903261ae401681770636097c16682cf09f6145427f847f12fa0252016c18d028e064c00c841d05e603b407883d1086a032c1e7802901ea173c8d98ef1259a036c7b38515021a4264016924b2126128c0ad402da1323d9c149906d05b200b49c2909481b70f3c09340cb87a2051c1e7802901b6032c8d98ef102420472093c1f503d202c448c41218d72107436c86c705ca0b04157833a823b0f440a383cf00520ed40df812f02020d3c8b581a8821b0f440a383cf00520b2437e81010c1a0432065c6b907a2051c153831b059a0b3c27d851509fe032c181897c81b70f4406d40f1831a064ca7980f08093051c02440f1828e04c404c802901e204748488101069e043208ed091028e1b6436382a704be4b0419d900105862542086c099028e04a40d440f1828e041c0248fcc81db06340a380ed010e05ca076c4132409026e04d80ec81df17441ce823281db09bc03dc07b01e9036e0938100816f051408e40b5820e3f2c024c18f0092085a050c26b01c2073204dc1930136000408d8f0d05ee0a34084829b04f258043e7885101e214540ad409b8002026c08081d10236026414d83b92c1d026e11281d101360004080811b05c6)))) (q (q (ReplayFast.packedGroup 6 0x440a69073210a0becb4c84fd21a1004600e803d006a023c16482d30c5e0a4c7b18f652d861f648ef801109fa3dd201ec01d009a010401e84ff011e0b243178ffb1ffa0becb4c925a809b13fc314900a808300d400e84ff011e0b24169862f0c520a4c7a08f3f1e965b0c3ec889509fa05847a6403d803a13fc04782d32d42007c01f85eb202100d600e84ff011e18b401a830b006a007404782c90c5e18b431490bb20e2420c17d969909fa42f2019c0331006117201ac2d30c5a3daa00ec0350c5a00743d481a6806b0074169862d1f4e461c314862d003a463c00e862f0c5a442c2fd867d0c5218b4317808f003a00d4149803308ba1f648ef8a090be640bc2829190806b0b241698293225a3e3487b803308ba1f643f0927f0f2a44cc164912905a63e348958063052617ac0c986e5225e482c2829131202e1934a29848d03a21504533401d811e0b2431786290cfa19fc149803d025e00d4020801d21f244dcb6187e10f2a013489c913b0bd600fc28281d128a64062026c6e5032617ac89d401d808219fc01e812f011e18bc3148293003a01842f591a314121f9c924804c80c300f40308041006a0a4c05d878f007e07441e8816f012d02ee33e8193008200f433f812f011e18bc314862b0526492405d919f221e00fc0e481f320ad02eeb6186e522210076020803d006a19fc097808f0c5e0a4c282801d0fce1fac9248795017617ac07496c3018a404a074c041007a00d433f812f011e18a41499033018b00fc0e89452817700f433f812f011e18bc3148293009b4454b6191a0803b141433f803d025e023c00e804d0bc24692026c64f10d640da00ec041007a19fc097808f0bf60a4c2f5920b009a0074327886b1ff207b401f404da06a05340c640418cfe00f4097808f05920b4c31786290bf60a4c0629135221a5b0c3ec91df1412465c28290311d36193c905919a807b023c16482d30c5e18a42fd8293007a3e0c7c78fab02da5b0a01fc67f0b0100f601e82c905a619fc020803f1f2207cc2c082d3059217ac7ca4041807a0b4c317867f0fb201047c281f3026e1602020c08f05a618a433f8615052601042f796c304b24f941798fb706fa3ce40f98581009a146c05d403f8526069201ec08f05920b4c31786290c5619fc14980e9007e00f40bb8faf1f263efc22e96c125661f647a791df10ca14147e040e99eae3d547a98f5900de010422e96c10fb23cec8ef88650a0a3d6a01ec2c905a618bc1498535032e03a40e881a9034a3e447be81ed007a058c7af41a985a618bc33e867f05261f640e48f85017214942f385eb1cf106968ef9318832f023c16482d30c5e18a42fd82931f063e3c7d581c902db1f648ef889502c23eb42828f451d36193c9058fb082c31b9434883270c961b3a074c67f0cfa02e429280e905a618bc7c281378bd63e22074c67d0cfe02e4292808f05920b4c3178629052607243ec91df24fe03a40628f9105f601bc4328fb9032d03a616482d30cfe17ac2be85411f2a01bc0b6408f85a618b433e867f011e13fc0748161026e1dbc1e8858082c319fc31682d3011e13fc07485eb026d03a6074915c811f18bc83682c905a618b4314862b0cfa19fc30a8293034a0f440d381610376146c2f385eb2dda023c8ac8f9d025e3b040c8915e811f023c0498f66834f19f433f80ca834b19f410a81a50bd642820d2c62f20da0b24169862d0c5218ac33f8615052605868b4911f22ca3e648ab8035025e4574810816109fa459a0cbcf471f223e14b498fa8810b02147f34191a82215f2062c0c51f6d05de889812f1f0d05c62f5814082d30f74ae6414f9ef6430c09790ca818b04bc8ca40a38252438200ac109002a10bc0c58042802b033c14b818b00423a6438f80c501460ae415887d50782171c21681a504e6256caa481850dbe1f44a7d81ab0e5a166400a9584818b53b474c841f040e0ff4172818b085e03c40cb8715018a076473f8026826f456c8b0812f1f3d03a67cc812f22ad02de1f5933c8123024c7bd400fa45e0ba40a38190800703a4289814f02e205a4176814700064a847b480e90376024410283670a2a064a001c14705ee02dc0b482ed0006003c0a3841b01fe55c409b4171829e05a417680e9200205347b484d1214d05a60b4851301d1053e0a3816905ee0f4a074c0e907b603a40dd809302e2053c7b4417181d2036a0a8cced25ba36a20a7c147018e03a60b8816902a2007c0d4814f0a3205dc07481a702820b944dc899905020cec19c83210369053e0b8814e835b035c7d241a789fe069a0a7c01f029d06a628c817701d20b9420e828e82e305a42da815102d204840a3817109fe4b0402885cb003e050467285ec82e305a40a88121028e05c400f96a0834f489427e833a83430684017415182d2015c0a88168834347f4869419b805e429c3a290cc82d3033c0c9835f00b2086a00fc16900b2007c0c9819986be086a00fc6e1003e05a62b9816f02a30e6c0a3852301921ce4a7483d1005e10bc0a8409982d23dac7b8812b1ed900a604c8028832f10743a7958c832303a4a608cc082df05bc0a382f70052013a0b7c57302dd063e1e7814483031ce444c802f069e06e20bdc399034d03de07b8147010e05ec040414f9ede053c7e9417b81ee15040b740e9828e1e5c07440f7a3560164917814701ee) (q (ReplayFast.packedGroup 6 0x21c27f804d086a24f40838119011250f40424057816e02c40fd8809041a157c06284f5015500b605b83d1019239040fd806524a5008e02b808701620314059859f0b2602dc05c811f0416023c2ae85310b4202dc05c811f016202a401181e303de02f427e849509fe030c02682eb067a0b0c385802c8187358421a83a704ca0bbc0bd40b3815202c406284f50166008c02d8836816702dc06284f5041a02ae09190d680f3004402580bd016e0502008c00f0096004405e80b70d06195c8c2804b017a0044341865702fa194c05b80d103c60b2c16982d10526457489a9179221a41548cb919b095e478413d404b8166012c05b807300ee02ac03c8140816702dc0a280c3008e07ec05981370ac6066c0a6c657028f003c0204137816604dc09dc00f0d1504de0a280b3016e05ca061c0b900b2030a025c04b017204dc0a290a48097133405b80b9026e012c8c984c723c61d1c8cc4137809601dc25a80c280f315ac32a8078805b5a34356802d0db5049e062804102fa0a42092c4052b8d00de01b82c481a301040be883a805b041c06891c4802b00b400a4007800e0052091d6b5002900fe01f8014806700cc00a412182e2005208dc15d0029045e8a080148207040c00a40ed81da0052035c06b0029014e02980148093012400a4115a356005202bc05700290436a5080148217048c00a40fb81f60052084c1210029040622d801481ff122400a40fd9052005207cc613002903ce15e801481e33cc400a40e9a8ea0052073d53900290386a74801481b73a2400a40cfa8ba0052066d4990029032e96d8014818b172400a40bb8bc6005205bc573002902d62b88014815b172c00a40a18aee005204bc5cd002902563b68014811f17b400a407f8bd60052032c5e90029018e2f3801480c3179400a405d8b6e005202dc5b50029003600685a480b3144c00a404fa98e0052026c4fd1d65010e3d4801480831a2c0088682807b3dbc862812f216d00560c680cf028e04043b78015009d00d622281008043556c90b95250b72104400a875b028e081c0648ea9006a05740104035819e0402010c5cb0bda144ca28819110fe15f48b7816b0add00560a38015007a1db40c58021022900563b680e1028e005401a803d828e00542dc84111e3d00d6a92818b0042121200ac1470eda1dac0708035002a064c1918e990d920d4c84e818b25aa57e201ac76d03161dac2dc8147006a0da402c84110c0239bc0218065085e4b6201ac0350d761db4020869d0ed6064c0c580e1041e00f40508271009a0ca422586c90b06162406c86ef0682228c6498175015901363b6818b0b72038410382b9258e03c427b8501055900f63b6876b032600d40dd86bb00821a740a391cd007a0a4c3ea86710a464264379868b02162282020c76d0ed6064c1b28353007b1db42088109085e04ec96387a505ca07641bc8117124e0a0c01140358eda1dac0c981990eda062c0a381bb006a1db40c5876b2122111c021403587820a6a016c41d299a1d743618711125d00ae04380168053004434540178e72039c017400f8a32033a003c76d02cd001629a802c8007046c3b6879080030384000800300d617342db802b024a4bd410f80f901e60914002400380020384014853702350006000818b0a360004091819d032a105ca2d81bb006a003c2f88243002e00f4070800700fe01040018165200242041928abb053e3da2020c0e101b64242007c0010246067420b945b0b6e0384103805d007e04144f180d30e8500060dd80e10002003c1e981272121000600081bb01c20f7402090908003485c07080010172046c02d8ac1009a017400b8abb06a25304584405d99824b24798404d81c202e490b80ff0099016e06c80e105560ad402d80ff02d1016e15a82ab07a6089cae2906e8003485c0dd805d000203f4970922f01c216dc02d83d31ed2054c086815080bb06ec070811b007a02d4b10815080b7056411b9391033e087a026d22f198101060708126807f16dc2e680cc807b00f403984732ad24bd201ec5cd272208d403883eb2ae100d607083da806702c407d4011806600440648033006a0be4314862b274500d633f867d00660044317862d0c5245dc8c091531e06442414996c30fb2225401a82cb1f4604bc8bd917f09fa13d474291832d161b940c94035a24e05848c184fd0a0a00d2019c67d0cfe00fc314862b0cfa00f40d3851b00b6197415e83090eda041c02680950066010402e4033809a18b433e867f0a360254083803300bb04647f3403387de0fac019404185960102026c67d0c5618bc28d83ef07d618b433f805d009a0464019c7d70065017633e862b0c5e0b2c0208119009b41b41c2916880830fbc1f583390a0a02da01ec011214d00d68bd912722125b0481640339ede20a409790c4803b04bc8ce40118c520b4c047803d002200740a68f72803b004401e801d011e0b2431484fd00660cac19291448067007427f82c909fa0cec01a867f006602e406b8ae8806706bc28d8ae6802300f401a801d011e0b24169862f052600440198f631eca5b0c8f0804080670044317867d0cfe00cc83e803f8bd6032a019c03d011e053402e803500220a4cb6180330fb207448ef803d003a023c16482930082423c2f5803e808317dc2fd8e9b0c9e1f8c0174011807a007404782c90c5e) (ReplayFast.packedGroup 6 0x2e404a8b01161200740d595b722021f3c3d68e9715a20404570403381722a5a015c0b901362c02008c0b91606023405c8033086e022c05680b9084e00cc00d94bf00562c0c05f81ab046609dc008402b801e02e40198b091192208c21380a3080a00ac0508aef1c8a077c4788ae115a22afc07d80a504be0bd2019c0a30172003c0568b09160200ec568841d00b600cc015801b011e016401691fe8067003c05c8b0900660d445704033817200cc2028201086e01e458082b30882206440d87ad220a014405c800f2396473c584823f006d014605c8aac8067003c05c8437023e2c245468a9306a21b2402c8129097900ae00780b901b22c24580802b00a2109c05182b311fe0d8c1a883b50172006c5568ae1157e00cc03740518146003c05c8425086e047c083802b1de246cc06c801b16122c042d982b311fe46241b183b50f82473c8e58abf010e1a74adb94e30356020402c8050805702e406c8b0100561094051809f11fd028e05c8437023e2a5a015c0b901b210dc08f8b01084e028447f802b1519028605c809f87762bba046c0b9011a2c0425480590137035c07e408d837602e42138ecd152d010e05c800f008500dea8b803680470234011405f8242017a037c0eb01e1018e0319410803f01bc00f4099800e0e72035c06b11cd025e00395fc802300440fc4045804e375a014c0290089012e00d804a80d7009c0354089804e0422003c0b9000e046a043c415027d014e3cd805280fb0ee40af4079885a02e42138aae80c302e403e80871601017605c8b01020e24d46a040518dc200740688129005a4362025c01103f9011e05c8b031bb237dc6f582551835011605c8830808702d40284005878e110c40f881d10821eec3c1809302520784002874c80831ccc6f6401f8ca204e200ec04b003e02e4020801d20ca0744063804500860b1c0e880c70526017c27e80771336438484790a120fa43ac1308fdc808b074400f80b900820074022804711c2017a022c04520c9007e05c801d20ca007c02581d1018e0b4c022404b803a00440dd401f803a007c0dd801d0172007c06382d305a2011c470962300c2003c02080c92166430c865908f2022428483e969325120d7c4b54045a1660754828404380520b340634041a782007600e801b008a003c021804121c1010e00e8063003619a402580431ca20642025c13301f9011693781bb02f2419200ec01d009646a40228fbb026201e48ce40459d8e027a00ec05d0906007402291e51efd011602e800f0172025c044804502fa46c204bc00f01a102260408065804e06ea02ec00f00ca4672022c54320d1004e00980450205014600d804900fe014402e82072822002402b804280eb06140c48b2880cf006c2be4039ab7a4d1a014c1e90021009600d9096803f078c008401b8142006c007806524c6007c03f814e8037028400f8025005200e405b807f00c6003c03a801b005e028c12b40399c723afc0998eb88053028405b8640804b01fc00f80a1004a3dea00fc1eb003d006e330801b2a05009687081312195005e02d863a8023016400b848300224bec00f807724e200bc866800f0252095a00bc00f002e05f405c801f004e15ac07a8080802f005c00f817f0241007e03f801780b2007c00b802521ad005e033801706e204d200fc067271e003c05c8027010205f400f80f4802f02e404b8027001e005c033808100c600e427e80f5005201640444039802e00e404b8063004e03bc0fd80592a3a54ac03b9566812f025c066402989a619540148686812f003c00b806701421a2c04b85571e2a4a5c050805e812f003c00b80a10d16009c07780671e0a0c1c1549651003f009c00f80808073009c007801701de019c0408097046a4e2478283f307d6026404780cb03e21a2cb2480dd0552338c676803919e502669c48071002e009c07780670102018c0fd951d09761ce407a4017802e019e05b8011021a120c3114017802e009c04080bd11321ce407a8e8509fa13fc7e14017804e020405e801725f6052200bc0bd002e0096033805e802f009c040800f02fa00940c08016804f009c04a80c88083010432b814e804f045c05d807f00c6003c05083d10d1604f41e680e701b603842fc95490c62029c1fb802724e613d4021408d814e0262044d3c10281008e01190cc810702e4041405180ba02e49378051009e258c10e92c92b9d01260248047132a588c9c4404d809a400a043c46115310216849909902564252012c025005d007e00b802f003e009202acfcf1fa204ac7ea4025804a4172028c05100aa0d0203dc07f1ef501e69ab926f00f501d605684f50b49019e26593c080cb195c020406180ea4e5a02bc65300810136802812b2011012e7dd91a90266462a021d0cb008604ac0988fa680873ef4097918c803b462c00e8fba805b01fc007802d1366010c02590cd02663dba025c04b09ea018475e81230e9e01dc3308088809726cc0a0402d8082195c4d9802c807b22ec93c402d80fe00b4033803c805b01fc3a78629241e0682011cf6f02624312008c011009602f4058847a803304a404d40118022012c05e80a9016e02e403c8023005a015c330856303f6003c27a82c7009a031484b8119003202aa02bc0c5016e02e4011802d023e02a427e80b100ae063c16382cd223a02342d08531001e))) (q (ReplayFast.packedGroup 5 0x8e04981e0801b003407490cc802b005402c820f011a008c013802b0063023c0508d40805702447ee4023841e0234011802b00c23f72015c023084a00ac10780c500b900ae107808d013a3f72011c0230056014404f806a805734f403380828047083c01180610122011469e840b01621f1c3c381550105008e2168203080a01540928047239e472c11f881b103e012c6a08f072b6e545473687ad0f561e1c05080dd0152029c0b186c10d8a1cbc04580e3006212da00ac0590056039c76380590056009c0dd8093012a083c11280151ef6009c112803d0039005606d80af0d76040407380950066008c03180148067009c09d81472a920f2c12e8793007201a2011c0270046039405b804c8057107402c805b0056006c066802d01e600cc022808f1fa608e407e80d71bb100ae0198059041e375c047802b012306ec049807f1fa603947b7408580fe412a02ac7c1103202f4060804a8067015404283b5012202f401987c08123012c06088190067473c01995b6810b015421280c3009601440124055884a10dc10781bb1d9a003a014c0290191013602a80850122013200ac49500b6494c00a4047884e0312001d2310005003e0078046800b001400140b9801e4a2201cc0b90071012605c804881bf02e406f403d817200f2074c00f024d015e0078056815b050c0014015815a0052010c0210005039605c861e807f02e401f40e382b6000a070c0f7000503760c38002813b003c04e800281a302e4b1140938126000a034c00f00d1033e0078295000502be0578002819702e4291408181720202005c00b0005031e05684b0818b4ed400140c3a2d6000a060d1d1000502feb508002817b4d8c00140bb81723c7a05bc0b92a1502d605c89e2816702e473740b19196000a055c0ad019502a60878002814f044c00140a581720302051c0b9018d02860718002813f0d6c00140918296000a047c0e50005023605c81068117055c001408981720412043c00f13ed020e0078dde80f3003c7094073801e3262038c00f194901be0078db480db02b42d2406b801e3522033c35f000501461b380028097003c6f8403b92c2026a01bc0ad00e201cc1194035800602e4044801324f1003605c800d010100ce0d5804a805702e400181bb1fba016430f8090802f00b403f90ce8023000c05c80890376020c0338093001a324c0248f6e801b000c05c8093044a06c47b7803d20c1000e02c8011022a005c05c800f015a004407c841301ce025402d8027040e03a406780032ab600d40c894512a920034033806b00da15ba008c0b900222bf200bc095006601646498017005500ce0198059001e) (q (ReplayFast.packedGroup 4 0xc64940058026003c001c003000a021a004c00d000607440048c93002a068c5e08075010a414200ac00d002a0024649801900de001602880590009006600680150012324c213807d00b2024a00ac00d0012324c63f8185193a01c490b80d900b2024c00c400980b60744004841f009e485caad8099012e57fc0449389018e142402980810e72253c1eb812d02224292004c00900260f1c0e8960e8027000c60a400983a201fc4b4400380b2024c01381d10006002404980a3041e039401982d10026083c016802b063600c2004c00300b200cc02c8015029a015c0044015801a000c02c8093041e07446498183004e00340728039208a3f1402880ac8027007406f8f7a8007004c03c80150f721eb4001804a802b004c03c8183017201640114013878e109c061804a801b016400980070376004c010800c8027089400d81d1002601643ea80cb03960072009c0590036004c00a8093006a00cc04a80291ef500ce0948032806b04a401a80338066438201ac14d24c600f404d803500a2308a01ecc2501aa0144ad14035800a026c6114033825201fc866401b802606ec02c80178252006c86690d700ae005c86886e5212d004e00a8086801b024c0e88027002600d405280d1003a01dc20f80ed00be19a402b8ccb00fe0032013c07b1edd) (ReplayFast.packedGroup 3 0x3004a0002001c00101c2000a000c0010375000e00280590002000c0068071002e2d0a002c0010376109c006800717860014005800d19210016006807280070194000c0590002024c01340018002000c02d80950155000e0068003000202540398001005200ca001c11500030014001800100861ce40a48080800300142548003001200040858195124600dc276873900b200bc0498011035a0102000c0050006485c004841903a200fc05a820700b602cc069806d0abe04740218541017603fc0678001052602fc8ae804909a6007c93282c72109000e02c800d000600240028c93193a106401d4003801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38167 : (runProg 6 (evenMask 217) (s38167,get4 s38167 0) p38167).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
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
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  intro h16 h27 h44 h60 h63 h64 h80 h88 h91 h102 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s38167 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R (R Z7071 u16 16) u80 80),(R u1 Z3 1)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4470 u27 27) u91 91),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1501 29),Z5109,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2511 113),Z5711,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z129 65),Z3774,(R (R Z7412 u16 16) u80 80),(R u65 Z129 65)⟩,⟨(R Z962 u27 27),(R (R Z4739 u27 27) u91 91),(R Z962 u27 27),(R Z962 u27 27)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5237,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2673,Z6126,Z2673,Z2673⟩⟩,⟨⟨Z294,Z4035,(R (R Z7505 u44 44) u88 88),Z294⟩,⟨Z1116,(R (R (R Z4840 u27 27) u91 91) u102 102),Z1116,Z1116⟩,⟨(R u104 (R u103 Z2011 103) 104),Z5368,(R u104 (R u103 Z2011 103) 104),(R u104 (R u103 Z2011 103) 104)⟩,⟨Z2877,Z6518,Z2877,Z2877⟩⟩,⟨⟨Z471,Z4232,(R Z7726 u64 64),Z471⟩,⟨Z1316,(R (R Z4979 u27 27) u91 91),Z1316,Z1316⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z5528 u27 27) u91 91),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3328,Z6795,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3618,(R (R Z7111 u44 44) u88 88),(R u65 Z28 65)⟩,⟨(R Z721 u80 80),(R (R Z4492 u27 27) u91 91),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1553,(R (R Z5134 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u49 Z2529 49),Z5779,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z167,Z3826,(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),Z167⟩,⟨Z996,Z4763,Z996,Z996⟩,⟨Z1828,Z5262,Z1828,Z1828⟩,⟨Z2744,Z6210,Z2744,Z2744⟩⟩,⟨⟨(R Z324 u39 39),(R Z4085 u102 102),(R Z7572 u88 88),(R Z324 u39 39)⟩,⟨(R Z1147 u88 88),(R Z4872 u102 102),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u104 Z2075 104),Z5421,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u60 Z2950 60),(R Z6630 u44 44),(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4278 u102 102),(R Z7790 u64 64),(R Z507 u106 106)⟩,⟨Z1348,Z5006,Z1348,Z1348⟩,⟨(R u109 Z2324 109),(R Z5568 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3384,(R Z6832 u44 44),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3656,(R (R Z7188 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4529,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5174 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2577 49),Z5986,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z189,Z3882,(R (R Z7451 u16 16) u80 80),Z189⟩,⟨Z1017,Z4788,Z1017,Z1017⟩,⟨Z1854,Z5313,Z1854,Z1854⟩,⟨(R u63 Z2789 63),(R (R Z6330 u16 16) u80 80),(R u63 Z2789 63),(R u63 Z2789 63)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4142 u27 27) u91 91),(R (R Z7617 u44 44) u64 64),(R u103 Z345 103)⟩,⟨Z1202,(R (R Z4925 u27 27) u91 91),Z1202,Z1202⟩,⟨Z2189,(R (R (R Z5445 u27 27) u91 91) u102 102),Z2189,Z2189⟩,⟨(R u60 Z3054 60),Z6735,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z547,(R Z4334 u102 102),Z547,Z547⟩,⟨(R u60 Z1429 60),Z5060,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2386 45),(R Z5610 u106 106),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,Z6878,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R (R (R Z7300 u16 16) u44 44) u80 80),(R u1 Z91 1)⟩,⟨Z922,(R Z4600 u102 102),Z922,Z922⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5211,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2615 113),Z6058,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z260,Z3995,(R (R (R Z7478 u16 16) u64 64) u80 80),Z260⟩,⟨(R u29 Z1044 29),(R (R Z4814 u27 27) u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5336,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2840,Z6410,Z2840,Z2840⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4176,(R (R Z7659 u64 64) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1218,Z4953,Z1218,Z1218⟩,⟨Z2231,(R Z5489 u106 106),Z2231,Z2231⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6770,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4383,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u29 Z1470 29),Z5084,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R Z5663 u27 27) u91 91) u102 102),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2461 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3495,(R Z6952 u44 44),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3555,(R (R Z7076 u16 16) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4474 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1506 29),Z5117,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2515 113),(R Z5719 u102 102),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z146,Z3800,(R (R Z7419 u16 16) u80 80),Z146⟩,⟨(R Z983 u91 91),(R Z4744 u106 106),(R Z983 u91 91),(R Z983 u91 91)⟩,⟨(R Z1788 u39 39),Z5242,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2678 u124 124),Z6146,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z298 u102 102),Z4054,(R Z7521 u64 64),(R Z298 u102 102)⟩,⟨Z1121,(R (R Z4845 u27 27) u91 91),Z1121,Z1121⟩,⟨(R u103 Z2016 103),Z5377,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2888 u88 88),Z6546,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨Z478,Z4239,(R Z7748 u44 44),Z478⟩,⟨Z1327,Z4985,Z1327,Z1327⟩,⟨(R u45 Z2302 45),Z5536,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3337,(R Z6805 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R (R Z7117 u64 64) u88 88),(R u65 Z32 65)⟩,⟨(R Z746 u16 16),(R (R Z4496 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1567 29),Z5143,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),(R Z5802 u102 102),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z175,Z3831,(R (R Z7438 u16 16) u80 80),Z175⟩,⟨Z1000,Z4770,Z1000,Z1000⟩,⟨(R Z1841 u40 40),Z5271,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2753,(R Z6246 u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u103 Z330 103),Z4100,Z7588,(R u103 Z330 103)⟩,⟨Z1157,Z4904,Z1157,Z1157⟩,⟨(R u45 Z2084 45),Z5426,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u126 Z2990 126),Z6662,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R Z511 u106 106),Z4314,(R (R Z7822 u44 44) u64 64),(R Z511 u106 106)⟩,⟨Z1354,Z5017,Z1354,Z1354⟩,⟨(R u45 Z2330 45),(R (R Z5587 u27 27) u91 91),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3393,(R Z6849 u44 44),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3674,(R (R Z7193 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4538,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5193,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2587 49),Z6006,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z193,Z3886,(R (R Z7459 u16 16) u80 80),Z193⟩,⟨Z1024,Z4794,Z1024,Z1024⟩,⟨Z1858,Z5317,Z1858,Z1858⟩,⟨(R u63 Z2796 63),(R Z6354 u88 88),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z354,Z4148,(R Z7633 u88 88),Z354⟩,⟨Z1206,Z4931,Z1206,Z1206⟩,⟨(R Z2212 u44 44),(R (R Z5450 u27 27) u91 91),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6742,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z560,Z4350,Z560,Z560⟩,⟨(R u60 Z1433 60),(R Z5064 u102 102),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2409 109),(R Z5619 u102 102),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3456,(R (R Z6933 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R (R Z7382 u44 44) u64 64),(R u1 Z101 1)⟩,⟨Z927,(R Z4651 u106 106),Z927,Z927⟩,⟨Z1724,Z5218,Z1724,Z1724⟩,⟨Z2628,Z6078,Z2628,Z2628⟩⟩,⟨⟨Z264,(R (R Z4004 u27 27) u91 91),(R (R Z7484 u16 16) u80 80),Z264⟩,⟨(R u93 Z1077 93),(R Z4819 u106 106),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1944,Z5347,Z1944,Z1944⟩,⟨Z2853,Z6430,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4207 u27 27) u91 91),(R (R Z7670 u44 44) u88 88),(R u65 Z440 65)⟩,⟨Z1222,Z4960,Z1222,Z1222⟩,⟨Z2238,(R (R Z5509 u27 27) u91 91),Z2238,Z2238⟩,⟨(R u126 Z3304 126),(R (R Z6782 u16 16) u80 80),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z599,Z4397,Z599,Z599⟩,⟨(R (R u29 Z1483 29) u61 61),Z5091,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u104 Z2475 104),(R (R Z5668 u27 27) u91 91),(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3501,(R Z6976 u88 88),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3589,(R (R (R Z7081 u16 16) u64 64) u80 80),(R u65 Z20 65)⟩,⟨(R Z692 u16 16),(R (R (R Z4478 u27 27) u91 91) u102 102),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1529 93),Z5122,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2519 113),(R Z5733 u106 106),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z158,Z3816,(R (R (R Z7423 u16 16) u80 80) u88 88),Z158⟩,⟨(R Z988 u91 91),Z4753,(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1799,(R (R (R Z5249 u27 27) u91 91) u102 102),Z1799,Z1799⟩,⟨(R u49 Z2682 49),Z6170,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z303,Z4065,Z7535,Z303⟩,⟨Z1139,Z4854,Z1139,Z1139⟩,⟨(R u103 Z2029 103),(R Z5397 u106 106),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u113 Z2921 113),Z6562,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z486,Z4257,(R Z7765 u64 64),Z486⟩,⟨Z1333,(R (R Z4992 u27 27) u91 91),Z1333,Z1333⟩,⟨(R u109 Z2313 109),Z5546,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3353,(R Z6811 u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3642,(R Z7138 u44 44),(R u1 Z37 1)⟩,⟨(R Z771 u80 80),(R (R Z4500 u27 27) u91 91),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1582 93),Z5152,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2553 113),Z5853,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z181,Z3860,(R (R Z7442 u16 16) u80 80),Z181⟩,⟨Z1004,Z4774,Z1004,Z1004⟩,⟨Z1846,(R Z5279 u102 102),Z1846,Z1846⟩,⟨Z2764,(R (R Z6294 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z334,Z4124,Z7595,Z334⟩,⟨Z1186,Z4911,Z1186,Z1186⟩,⟨(R u109 Z2122 109),Z5433,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 (R u60 Z3004 60) 63),Z6690,(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z519,Z4318,(R (R Z7832 u44 44) u64 64),Z519⟩,⟨Z1358,(R Z5025 u102 102),Z1358,Z1358⟩,⟨(R u45 Z2336 45),(R (R Z5592 u27 27) u91 91),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3417,Z6854,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z68 65)⟩,⟨Z901,(R Z4563 u106 106),Z901,Z901⟩,⟨(R (R Z1657 u80 80) u88 88),Z5198,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u49 Z2591 49),(R Z6026 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3979,(R (R (R Z7470 u16 16) u44 44) u80 80),(R u65 Z226 65)⟩,⟨Z1031,(R (R Z4801 u27 27) u91 91),Z1031,Z1031⟩,⟨(R u104 Z1862 104),Z5323,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u103 Z2816 103),(R Z6374 u44 44),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R Z4155 u102 102),(R Z7640 u88 88),(R (R Z375 u16 16) u40 40)⟩,⟨Z1210,Z4939,Z1210,Z1210⟩,⟨Z2219,Z5459,Z2219,Z2219⟩,⟨(R u126 Z3196 126),(R (R Z6749 u16 16) u80 80),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z565,(R (R Z4373 u27 27) u91 91),Z565,Z565⟩,⟨Z1456,Z5073,Z1456,Z1456⟩,⟨(R u109 Z2421 109),(R Z5634 u106 106),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3463,(R (R Z6937 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R (R Z7401 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z932,Z4679,Z932,Z932⟩,⟨Z1730,Z5225,Z1730,Z1730⟩,⟨(R u60 Z2646 60),Z6094,(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z270,Z4012,(R (R (R Z7488 u16 16) u64 64) u80 80),Z270⟩,⟨Z1091,Z4827,Z1091,Z1091⟩,⟨(R Z1948 u40 40),(R (R (R Z5354 u27 27) u91 91) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z6458 u88 88),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4219 u102 102),(R (R Z7677 u64 64) u88 88),(R u65 Z452 65)⟩,⟨Z1254,(R (R Z4967 u27 27) u91 91),Z1254,Z1254⟩,⟨Z2273,Z5515,Z2273,Z2273⟩,⟨Z3317,(R (R Z6787 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z606,Z4405,Z606,Z606⟩,⟨(R u93 Z1487 93),Z5097,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z5676 u27 27) u91 91) u102 102),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3521,(R (R Z7021 u44 44) u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3614,Z7098,(R u65 Z24 65)⟩,⟨Z696,(R (R (R Z4488 u27 27) u91 91) u106 106),Z696,Z696⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R (R Z5129 u27 27) u91 91) u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2524 49),(R Z5755 u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z163,Z3821,(R (R (R Z7428 u16 16) u80 80) u88 88),Z163⟩,⟨Z992,Z4757,Z992,Z992⟩,⟨Z1815,(R (R Z5254 u27 27) u91 91),Z1815,Z1815⟩,⟨(R u113 Z2714 113),Z6190,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z314,(R (R Z4075 u27 27) u91 91),(R (R Z7551 u44 44) u64 64),Z314⟩,⟨(R Z1143 u88 88),Z4863,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u104 (R u103 Z2064 103) 104),Z5408,(R u104 (R u103 Z2064 103) 104),(R u104 (R u103 Z2064 103) 104)⟩,⟨(R u113 Z2934 113),Z6582,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z497,(R (R Z4266 u27 27) u91 91),(R Z7779 u44 44),Z497⟩,⟨Z1341,(R (R Z4998 u27 27) u91 91),Z1341,Z1341⟩,⟨(R u109 Z2318 109),(R Z5554 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3372,(R (R Z6822 u44 44) u88 88),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R Z7154 u44 44),(R u1 Z41 1)⟩,⟨Z776,(R Z4518 u102 102),Z776,Z776⟩,⟨Z1611,(R Z5160 u102 102),Z1611,Z1611⟩,⟨(R u113 Z2557 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z185,Z3868,(R (R Z7447 u16 16) u80 80),Z185⟩,⟨Z1008,Z4784,Z1008,Z1008⟩,⟨(R u104 Z1850 104),(R Z5293 u106 106),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u126 Z2775 126),(R (R Z6310 u16 16) u80 80),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u103 Z341 103),Z4132,Z7601,(R u103 Z341 103)⟩,⟨(R Z1196 u88 88),Z4916,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2158 u44 44),Z5438,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R (R Z3048 u91 91) u124 124) u127 127),Z6726,(R (R (R Z3048 u91 91) u124 124) u127 127),(R (R (R Z3048 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z539,(R (R Z4324 u27 27) u91 91),Z539,Z539⟩,⟨Z1425,Z5043,Z1425,Z1425⟩,⟨(R u126 (R u109 Z2365 109) 126),(R Z5599 u102 102),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3433,(R Z6865 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z87,Z3715,(R Z7264 u64 64),Z87⟩,⟨Z907,Z4576,Z907,Z907⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5204,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2605 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z247,Z3988,(R (R Z7474 u16 16) u80 80),Z247⟩,⟨(R Z1038 u88 88),(R Z4806 u106 106),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1871,(R Z5331 u102 102),Z1871,Z1871⟩,⟨(R u103 Z2823 103),Z6394,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z380,Z4167,(R Z7647 u88 88),Z380⟩,⟨Z1214,Z4946,Z1214,Z1214⟩,⟨Z2224,(R (R Z5474 u102 102) u106 106),Z2224,Z2224⟩,⟨(R u126 (R Z3206 u125 125) 126),Z6759,(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨Z579,Z4377,Z579,Z579⟩,⟨(R (R Z1463 u91 91) u124 124),Z5078,(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z5656 u27 27) u91 91) u106 106),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3488,(R (R Z6943 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,(R (R Z7408 u16 16) u80 80),(R u65 Z125 65)⟩,⟨(R Z957 u27 27),Z4733,(R Z957 u27 27),(R Z957 u27 27)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5230,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2661,(R (R Z6110 u16 16) u80 80),Z2661,Z2661⟩⟩,⟨⟨Z284,(R Z4023 u106 106),Z7492,Z284⟩,⟨Z1107,Z4833,Z1107,Z1107⟩,⟨(R u104 (R u103 Z2007 103) 104),(R (R Z5359 u27 27) u91 91),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R u104 Z2869 104),(R Z6478 u88 88),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z463,(R Z4228 u106 106),(R Z7698 u44 44),Z463⟩,⟨(R u93 Z1299 93),(R Z4972 u106 106),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z5523 u27 27) u91 91) u102 102),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3321,(R (R Z6791 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4424 u27 27) u91 91),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1493 93),Z5104,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2507 113),(R (R Z5693 u27 27) u91 91),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3531,Z7059,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3546,(R (R Z7072 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4471 u27 27) u91 91),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1502 29),Z5110,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2512 113),Z5712,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3793,(R (R Z7413 u16 16) u80 80),(R u65 Z130 65)⟩,⟨Z968,Z4740,Z968,Z968⟩,⟨Z1765,(R Z5238 u102 102),Z1765,Z1765⟩,⟨(R Z2675 u124 124),Z6130,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z295 u102 102),Z4036,(R Z7506 u88 88),(R Z295 u102 102)⟩,⟨Z1118,(R (R (R Z4842 u27 27) u91 91) u106 106),Z1118,Z1118⟩,⟨(R u104 (R u103 Z2012 103) 104),Z5369,(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨(R u104 Z2878 104),(R Z6530 u64 64),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z472,Z4234,(R Z7729 u64 64),Z472⟩,⟨Z1321,Z4980,Z1321,Z1321⟩,⟨(R u45 Z2297 45),Z5532,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3333,Z6797,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3619,(R Z7112 u88 88),(R u65 Z29 65)⟩,⟨Z722,(R (R Z4493 u27 27) u91 91),Z722,Z722⟩,⟨(R u29 Z1555 29),(R Z5139 u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2530 49),(R (R Z5796 u102 102) u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z172,Z3827,(R (R Z7434 u16 16) u80 80),Z172⟩,⟨Z997,Z4764,Z997,Z997⟩,⟨Z1834,Z5263,Z1834,Z1834⟩,⟨Z2746,Z6214,Z2746,Z2746⟩⟩,⟨⟨(R Z325 u39 39),(R Z4087 u102 102),(R (R Z7577 u64 64) u88 88),(R Z325 u39 39)⟩,⟨Z1148,(R Z4884 u106 106),Z1148,Z1148⟩,⟨(R u104 Z2076 104),(R Z5422 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u60 Z2961 60),(R Z6638 u44 44),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R Z508 u106 106),Z4298,(R Z7793 u64 64),(R Z508 u106 106)⟩,⟨Z1349,Z5007,Z1349,Z1349⟩,⟨(R u109 Z2326 109),Z5572,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3385,(R Z6838 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z61,Z3658,(R (R Z7189 u16 16) u80 80),Z61⟩,⟨(R u113 (R u65 Z866 65) 113),Z4532,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5178,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2578 49),Z5990,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z190,Z3883,(R (R (R Z7452 u16 16) u64 64) u80 80),Z190⟩,⟨Z1018,Z4789,Z1018,Z1018⟩,⟨(R u104 Z1855 104),Z5314,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2791,(R (R Z6334 u16 16) u80 80),Z2791,Z2791⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4143 u27 27) u91 91),(R Z7622 u64 64),(R u103 Z346 103)⟩,⟨Z1203,Z4926,Z1203,Z1203⟩,⟨Z2209,(R (R (R Z5447 u27 27) u91 91) u106 106),Z2209,Z2209⟩,⟨(R u60 Z3056 60),(R Z6736 u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z551,(R Z4336 u102 102),Z551,Z551⟩,⟨Z1430,(R (R Z5061 u27 27) u91 91),Z1430,Z1430⟩,⟨(R u63 (R u45 Z2394 45) 63),Z5612,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,⟨Z3452,(R (R Z6886 u16 16) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R (R Z7305 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z923,(R Z4602 u102 102),Z923,Z923⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5213 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2616 113),Z6062,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z261,Z3996,(R (R Z7480 u16 16) u80 80),Z261⟩,⟨Z1065,Z4815,Z1065,Z1065⟩,⟨Z1930,(R (R Z5340 u27 27) u91 91),Z1930,Z1930⟩,⟨Z2841,Z6414,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z408 1),Z4198,(R (R Z7667 u44 44) u88 88),(R u1 Z408 1)⟩,⟨Z1219,(R (R Z4954 u27 27) u91 91),Z1219,Z1219⟩,⟨Z2235,(R Z5490 u106 106),Z2235,Z2235⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6779 u16 16) u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z593,Z4384,Z593,Z593⟩,⟨(R u29 Z1473 29),Z5088,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u104 Z2466 104),(R (R (R Z5665 u27 27) u91 91) u106 106),(R u104 Z2466 104),(R u104 Z2466 104)⟩,⟨Z3496,(R Z6959 u88 88),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3564,(R (R Z7077 u16 16) u80 80),(R u1 Z14 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4475 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1508 29),(R Z5118 u102 102),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2516 113),(R Z5720 u102 102),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z152,Z3810,(R (R Z7420 u16 16) u80 80),Z152⟩,⟨(R Z984 u91 91),Z4747,(R Z984 u91 91),(R Z984 u91 91)⟩,⟨Z1789,Z5243,Z1789,Z1789⟩,⟨(R Z2679 u124 124),Z6150,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z299 u102 102),Z4056,(R Z7530 u64 64),(R Z299 u102 102)⟩,⟨Z1127,Z4849,Z1127,Z1127⟩,⟨(R u103 Z2019 103),(R (R Z5383 u102 102) u106 106),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2893,Z6550,Z2893,Z2893⟩⟩,⟨⟨Z479,Z4240,(R (R Z7753 u44 44) u64 64),Z479⟩,⟨Z1328,Z4986,Z1328,Z1328⟩,⟨(R u45 Z2303 45),Z5537,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,(R Z6806 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3635,(R Z7121 u44 44),(R u65 Z34 65)⟩,⟨(R Z747 u16 16),(R (R Z4497 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5144,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2550 113),(R Z5803 u102 102),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z176,Z3832,(R (R Z7439 u16 16) u80 80),Z176⟩,⟨Z1001,Z4771,Z1001,Z1001⟩,⟨(R (R Z1843 u40 40) u44 44),Z5272,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2756 u62 62),Z6254,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z331,Z4107,(R Z7590 u44 44),Z331⟩,⟨Z1158,Z4906,Z1158,Z1158⟩,⟨(R u45 Z2089 45),Z5427,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6666,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z512,Z4315,(R (R Z7826 u44 44) u64 64),Z512⟩,⟨Z1355,(R (R Z5022 u102 102) u106 106),Z1355,Z1355⟩,⟨(R u45 Z2331 45),(R (R Z5588 u27 27) u91 91),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3395,Z6851,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3675,(R (R (R Z7195 u16 16) u44 44) u80 80),(R u65 Z65 65)⟩,⟨Z883,Z4539,Z883,Z883⟩,⟨(R Z1654 u88 88),Z5194,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2588 49),Z6010,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z194,Z3922,(R (R (R Z7460 u16 16) u64 64) u80 80),Z194⟩,⟨Z1025,Z4795,Z1025,Z1025⟩,⟨Z1859,(R Z5318 u102 102),Z1859,Z1859⟩,⟨(R u63 Z2802 63),Z6358,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z356,Z4151,(R (R Z7636 u44 44) u88 88),Z356⟩,⟨Z1207,Z4932,Z1207,Z1207⟩,⟨Z2215,(R Z5455 u102 102),Z2215,Z2215⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6743,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z561 u91 91),Z4354,(R Z561 u91 91),(R Z561 u91 91)⟩,⟨Z1450,(R Z5066 u106 106),Z1450,Z1450⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5620 u102 102),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3458,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3756,(R (R Z7398 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z928,(R Z4654 u106 106),Z928,Z928⟩,⟨Z1725,Z5222,Z1725,Z1725⟩,⟨(R u60 Z2633 60),Z6082,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z265,Z4005,(R (R (R Z7485 u16 16) u64 64) u80 80),Z265⟩,⟨(R u93 Z1082 93),Z4821,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1945 u40 40),Z5348,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R Z2861 u40 40) u64 64),Z6434,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4208 u27 27) u91 91),(R (R Z7671 u44 44) u88 88),(R u65 Z441 65)⟩,⟨Z1223,Z4961,Z1223,Z1223⟩,⟨Z2239,Z5510,Z2239,Z2239⟩,⟨(R u126 Z3305 126),(R (R Z6783 u16 16) u80 80),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z600,Z4400,Z600,Z600⟩,⟨(R u93 Z1484 93),Z5092,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u104 Z2478 104),(R (R (R (R Z5673 u27 27) u91 91) u102 102) u106 106),(R u104 Z2478 104),(R u104 Z2478 104)⟩,⟨Z3505,(R Z6980 u88 88),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,Z7086,(R u65 Z21 65)⟩,⟨(R Z693 u16 16),(R (R (R Z4479 u27 27) u91 91) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5123,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2521 113),(R Z5734 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z159,Z3817,(R (R (R Z7424 u16 16) u80 80) u88 88),Z159⟩,⟨Z989,Z4754,Z989,Z989⟩,⟨Z1800,(R (R (R Z5251 u27 27) u91 91) u106 106),Z1800,Z1800⟩,⟨(R u49 Z2694 49),Z6178,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z305,Z4066,Z7536,Z305⟩,⟨Z1140,Z4855,Z1140,Z1140⟩,⟨(R u104 (R u103 Z2061 103) 104),(R Z5398 u106 106),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨(R u113 Z2927 113),(R Z6566 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z488,Z4258,(R Z7776 u44 44),Z488⟩,⟨Z1335,(R (R (R Z4993 u27 27) u91 91) u102 102),Z1335,Z1335⟩,⟨(R u109 Z2314 109),Z5547,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3355,Z6815,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3644,Z7140,(R u1 Z38 1)⟩,⟨(R Z772 u80 80),Z4514,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),Z5153,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2554 113),Z5954,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z182,Z3861,(R (R (R Z7443 u16 16) u64 64) u80 80),Z182⟩,⟨Z1005,(R Z4775 u102 102),Z1005,Z1005⟩,⟨Z1847,(R Z5280 u102 102),Z1847,Z1847⟩,⟨(R u126 Z2769 126),(R (R Z6298 u16 16) u80 80),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u103 Z335 103),Z4126,(R Z7596 u64 64),(R u103 Z335 103)⟩,⟨Z1191,(R Z4912 u102 102),Z1191,Z1191⟩,⟨(R Z2133 u106 106),(R Z5434 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R Z6698 u64 64),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z525,Z4319,Z525,Z525⟩,⟨Z1359,(R Z5036 u106 106),Z1359,Z1359⟩,⟨(R u45 Z2338 45),(R (R Z5593 u27 27) u91 91),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3424,(R Z6855 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R Z7227 u88 88),(R u65 Z69 65)⟩,⟨Z904,(R Z4564 u106 106),Z904,Z904⟩,⟨(R (R Z1658 u80 80) u88 88),(R Z5199 u102 102),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2602 113),Z6030,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3980,(R (R (R Z7471 u16 16) u44 44) u80 80),(R u65 Z227 65)⟩,⟨Z1035,Z4802,Z1035,Z1035⟩,⟨(R u104 Z1863 104),(R (R Z5328 u27 27) u91 91),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2817,Z6378,Z2817,Z2817⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R Z4156 u102 102),(R (R Z7642 u64 64) u88 88),(R (R Z377 u16 16) u40 40)⟩,⟨Z1211,(R (R Z4940 u27 27) u91 91),Z1211,Z1211⟩,⟨Z2220,Z5460,Z2220,Z2220⟩,⟨(R u126 Z3198 126),Z6750,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z567,(R (R Z4374 u27 27) u91 91),Z567,Z567⟩,⟨(R Z1460 u91 91),Z5074,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z5639,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3464,(R (R (R Z6939 u16 16) u44 44) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,(R (R (R Z7404 u16 16) u44 44) u80 80),(R u65 Z116 65)⟩,⟨Z933,Z4680,Z933,Z933⟩,⟨Z1735,(R Z5226 u102 102),Z1735,Z1735⟩,⟨Z2647,(R Z6098 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z275,(R Z4013 u102 102),(R Z7489 u88 88),Z275⟩,⟨Z1095,Z4828,Z1095,Z1095⟩,⟨(R Z1950 u40 40),(R (R (R Z5356 u27 27) u91 91) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z6466 u44 44) u88 88),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z455,(R Z4220 u102 102),(R (R Z7684 u64 64) u88 88),Z455⟩,⟨(R Z1278 u27 27),Z4968,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2275,Z5516,Z2275,Z2275⟩,⟨Z3318,(R (R Z6788 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z607,Z4406,Z607,Z607⟩,⟨(R u93 Z1489 93),Z5098,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2498 49),(R (R (R Z5687 u27 27) u91 91) u106 106),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3527,(R Z7033 u64 64),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3615,(R Z7100 u44 44),(R u65 Z25 65)⟩,⟨(R Z718 u80 80),(R (R Z4489 u27 27) u91 91),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1534 93),(R (R (R Z5131 u27 27) u91 91) u106 106),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2525 49),(R Z5756 u102 102),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z164,Z3823,(R (R (R Z7429 u16 16) u80 80) u88 88),Z164⟩,⟨Z993,Z4758,Z993,Z993⟩,⟨Z1818,Z5258,Z1818,Z1818⟩,⟨(R Z2731 u125 125),Z6194,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z317,Z4078,(R Z7556 u64 64),Z317⟩,⟨(R Z1144 u88 88),Z4864,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u104 (R u103 Z2065 103) 104),Z5418,(R u104 (R u103 Z2065 103) 104),(R u104 (R u103 Z2065 103) 104)⟩,⟨(R u113 Z2939 113),Z6586,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z499,(R (R Z4268 u27 27) u91 91),(R Z7780 u44 44),Z499⟩,⟨Z1342,Z5002,Z1342,Z1342⟩,⟨(R u109 Z2319 109),(R Z5555 u102 102),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3373,(R Z6823 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R (R Z7157 u44 44) u64 64),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4525 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1627 u16 16),(R Z5161 u102 102),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2558 113),Z5974,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z186,Z3875,(R (R Z7448 u16 16) u80 80),Z186⟩,⟨Z1009,Z4785,Z1009,Z1009⟩,⟨(R u104 Z1851 104),(R Z5294 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u126 Z2778 126),(R (R Z6314 u16 16) u80 80),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u103 Z342 103),Z4134,(R Z7604 u64 64),(R u103 Z342 103)⟩,⟨(R Z1197 u88 88),Z4917,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2159 u44 44),Z5439,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R (R Z3049 u91 91) u124 124),Z6731,(R (R Z3049 u91 91) u124 124),(R (R Z3049 u91 91) u124 124)⟩⟩,⟨⟨Z542,Z4326,Z542,Z542⟩,⟨(R u60 Z1426 60),Z5047,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2382,Z5602,Z2382,Z2382⟩,⟨Z3434,(R (R Z6868 u44 44) u64 64),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3716,(R (R Z7277 u44 44) u64 64),Z88⟩,⟨Z908,(R (R Z4595 u102 102) u106 106),Z908,Z908⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5208,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2612 113),Z6046,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z255,Z3990,(R (R Z7475 u16 16) u80 80),Z255⟩,⟨(R Z1040 u88 88),Z4808,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1879 45),(R Z5333 u106 106),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R u103 Z2829 103),(R Z6398 u64 64),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u104 Z383 104),Z4170,(R (R Z7651 u64 64) u88 88),(R u104 Z383 104)⟩,⟨Z1215,Z4947,Z1215,Z1215⟩,⟨Z2225,(R Z5475 u102 102),Z2225,Z2225⟩,⟨(R u126 (R Z3207 u125 125) 126),Z6760,(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4378,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5079 u102 102),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z5657 u27 27) u91 91),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3489,(R (R Z6944 u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3765,(R (R Z7409 u16 16) u80 80),(R u65 Z126 65)⟩,⟨(R Z958 u27 27),Z4736,(R Z958 u27 27),(R Z958 u27 27)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5231,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2664,Z6114,Z2664,Z2664⟩⟩,⟨⟨Z285,(R Z4024 u106 106),Z7495,Z285⟩,⟨Z1108,Z4834,Z1108,Z1108⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5363,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨Z2871,Z6494,Z2871,Z2871⟩⟩,⟨⟨Z465,Z4229,(R Z7704 u64 64),Z465⟩,⟨(R Z1304 u91 91),Z4973,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R (R Z5525 u27 27) u91 91) u106 106),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3323,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z614 u80 80),Z4428,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1494 93),Z5105,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2508 113),(R (R Z5694 u27 27) u91 91),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3533,(R (R Z7068 u16 16) u80 80),Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3547,(R (R Z7073 u16 16) u80 80),(R u1 Z7 1)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4472 u27 27) u91 91),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1503 29),Z5111,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2513 113),Z5713,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z139,Z3794,(R (R (R Z7416 u16 16) u44 44) u80 80),Z139⟩,⟨Z969,Z4741,Z969,Z969⟩,⟨(R Z1786 u39 39),(R Z5240 u106 106),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R Z2676 u124 124),Z6134,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z296 u102 102),Z4050,(R (R Z7511 u64 64) u88 88),(R Z296 u102 102)⟩,⟨Z1119,(R (R Z4843 u27 27) u91 91),Z1119,Z1119⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5373 u102 102),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨(R u104 Z2880 104),Z6534,(R u104 Z2880 104),(R u104 Z2880 104)⟩⟩,⟨⟨Z475,Z4237,(R Z7734 u44 44),Z475⟩,⟨Z1322,Z4981,Z1322,Z1322⟩,⟨(R u45 Z2298 45),(R Z5533 u102 102),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3334,(R Z6799 u44 44),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7115 u88 88),(R u65 Z30 65)⟩,⟨Z724,(R (R Z4494 u27 27) u91 91),Z724,Z724⟩,⟨(R u29 Z1556 29),(R Z5141 u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2531 49),(R (R Z5797 u102 102) u106 106),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z173,Z3829,(R (R Z7435 u16 16) u80 80),Z173⟩,⟨Z998,Z4768,Z998,Z998⟩,⟨(R (R Z1839 u40 40) u44 44),Z5264,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2747,Z6218,Z2747,Z2747⟩⟩,⟨⟨Z328,(R Z4088 u102 102),Z7582,Z328⟩,⟨Z1154,(R Z4885 u106 106),Z1154,Z1154⟩,⟨(R u104 (R Z2082 u102 102) 104),(R Z5424 u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u60 Z2962 60),Z6654,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z509 u106 106),Z4300,(R Z7796 u64 64),(R Z509 u106 106)⟩,⟨Z1350,Z5008,Z1350,Z1350⟩,⟨(R (R u109 Z2328 109) u125 125),Z5573,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3390,(R Z6841 u44 44),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3671,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5179,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2579 49),Z5994,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z191,Z3884,(R (R (R Z7454 u16 16) u44 44) u80 80),Z191⟩,⟨Z1019,(R Z4790 u102 102),Z1019,Z1019⟩,⟨(R u104 Z1856 104),(R (R Z5315 u27 27) u91 91),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u63 Z2792 63),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u63 Z2792 63),(R u63 Z2792 63)⟩⟩,⟨⟨Z347,(R (R Z4144 u27 27) u91 91),Z7623,Z347⟩,⟨Z1204,Z4927,Z1204,Z1204⟩,⟨(R Z2210 u44 44),(R (R Z5448 u27 27) u91 91),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u60 Z3061 60),Z6739,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z556,(R Z4344 u106 106),Z556,Z556⟩,⟨(R u60 Z1431 60),Z5062,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2395 45),Z5613,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3454,(R (R Z6902 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3737,(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z99 1)⟩,⟨Z924,(R Z4604 u102 102),Z924,Z924⟩,⟨Z1712,(R Z5215 u106 106),Z1712,Z1712⟩,⟨(R u113 Z2617 113),Z6066,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z262,(R (R Z4002 u27 27) u91 91),(R (R Z7481 u16 16) u80 80),Z262⟩,⟨(R u93 Z1070 93),Z4816,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1931,Z5341,Z1931,Z1931⟩,⟨Z2844,(R Z6422 u44 44),Z2844,Z2844⟩⟩,⟨⟨(R u1 Z420 1),Z4200,(R (R Z7668 u44 44) u88 88),(R u1 Z420 1)⟩,⟨Z1220,Z4955,Z1220,Z1220⟩,⟨Z2236,Z5495,Z2236,Z2236⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z6780 u16 16) u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z594,(R Z4386 u102 102),Z594,Z594⟩,⟨(R u29 Z1474 29),Z5089,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u104 Z2469 104),(R (R Z5666 u27 27) u91 91),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3498,(R Z6971 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R (R Z7078 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4476 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1527 93),(R Z5120 u106 106),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2517 113),(R Z5721 u102 102),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z154,Z3811,(R (R Z7421 u16 16) u80 80),Z154⟩,⟨Z985,Z4751,Z985,Z985⟩,⟨(R Z1791 u39 39),(R (R Z5247 u27 27) u91 91),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2680 u124 124),Z6154,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z300,Z4062,(R Z7532 u44 44),Z300⟩,⟨Z1128,(R Z4850 u102 102),Z1128,Z1128⟩,⟨(R u103 Z2021 103),(R Z5385 u102 102),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2895 49),Z6554,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z480,Z4254,(R Z7758 u64 64),Z480⟩,⟨Z1329,Z4987,Z1329,Z1329⟩,⟨(R u45 Z2306 45),Z5538,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3351,Z6808,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R Z7127 u64 64),Z35⟩,⟨(R Z748 u16 16),(R (R Z4498 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5148 u102 102),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2551 113),(R Z5807 u102 102),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z178,Z3854,(R (R Z7440 u16 16) u80 80),Z178⟩,⟨Z1002,(R (R Z4772 u27 27) u91 91),Z1002,Z1002⟩,⟨(R (R Z1844 u40 40) u44 44),Z5273,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2757,Z6258,Z2757,Z2757⟩⟩,⟨⟨Z332,Z4108,Z7592,Z332⟩,⟨Z1167,Z4907,Z1167,Z1167⟩,⟨(R u45 Z2090 45),(R (R Z5431 u27 27) u91 91),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨Z2999,Z6674,Z2999,Z2999⟩⟩,⟨⟨Z513,Z4316,(R (R Z7829 u44 44) u64 64),Z513⟩,⟨Z1356,(R Z5023 u102 102),Z1356,Z1356⟩,⟨(R u45 Z2333 45),(R (R (R Z5589 u27 27) u91 91) u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3397,Z6852,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3677,(R (R Z7198 u16 16) u80 80),(R u65 Z66 65)⟩,⟨Z894,(R Z4555 u102 102),Z894,Z894⟩,⟨(R Z1655 u80 80),(R (R Z5196 u27 27) u91 91),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2589 49),Z6014,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3975,(R (R (R Z7468 u16 16) u44 44) u80 80),(R u1 Z195 1)⟩,⟨Z1029,Z4799,Z1029,Z1029⟩,⟨Z1860,Z5321,Z1860,Z1860⟩,⟨(R u63 Z2805 63),Z6362,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z359,Z4152,(R Z7637 u88 88),Z359⟩,⟨Z1208,Z4933,Z1208,Z1208⟩,⟨Z2217,(R Z5457 u106 106),Z2217,Z2217⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),Z6744,(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨(R Z562 u91 91),Z4355,(R Z562 u91 91),(R Z562 u91 91)⟩,⟨Z1451,Z5068,Z1451,Z1451⟩,⟨(R u109 Z2412 109),(R Z5621 u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3460,(R (R Z6935 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3758,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u1 Z103 1)⟩,⟨Z930,(R Z4657 u106 106),Z930,Z930⟩,⟨Z1727,(R (R Z5223 u27 27) u91 91),Z1727,Z1727⟩,⟨(R u60 Z2639 60),Z6086,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z267,Z4006,(R (R Z7486 u16 16) u80 80),Z267⟩,⟨(R u93 Z1083 93),Z4822,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1946 u40 40),(R (R Z5352 u27 27) u91 91),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R Z2862 u64 64),(R Z6450 u88 88),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4212,(R (R (R Z7672 u44 44) u64 64) u88 88),(R u65 Z446 65)⟩,⟨Z1224,Z4962,Z1224,Z1224⟩,⟨Z2240,(R Z5512 u102 102),Z2240,Z2240⟩,⟨(R u126 Z3306 126),(R (R Z6784 u16 16) u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z601,Z4401,Z601,Z601⟩,⟨(R u93 Z1485 93),(R Z5093 u102 102),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2484 u80 80),(R (R (R Z5674 u27 27) u91 91) u102 102),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3506,(R Z7000 u64 64),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7095 u88 88),(R u65 Z22 65)⟩,⟨(R Z694 u16 16),(R (R (R Z4486 u27 27) u91 91) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5127 u27 27) u91 91),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,Z5739,Z2522,Z2522⟩⟩,⟨⟨Z160,Z3818,(R (R (R Z7425 u16 16) u80 80) u88 88),Z160⟩,⟨Z990,Z4755,Z990,Z990⟩,⟨(R u103 Z1808 103),(R (R Z5252 u27 27) u91 91),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2708 113),Z6182,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z306,Z4068,(R Z7538 u64 64),Z306⟩,⟨Z1141,(R Z4859 u102 102),Z1141,Z1141⟩,⟨(R u104 (R u103 Z2062 103) 104),(R Z5399 u106 106),(R u104 (R u103 Z2062 103) 104),(R u104 (R u103 Z2062 103) 104)⟩,⟨(R u113 Z2928 113),(R Z6574 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z491,Z4260,(R Z7777 u44 44),Z491⟩,⟨Z1336,(R (R Z4996 u27 27) u91 91),Z1336,Z1336⟩,⟨(R u109 Z2315 109),(R (R Z5552 u102 102) u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3357,(R Z6817 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,Z7143,(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z4515,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5158 u102 102) u106 106),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u113 Z2555 113),Z5958,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z183,Z3864,(R (R Z7444 u16 16) u80 80),Z183⟩,⟨Z1006,(R Z4777 u106 106),Z1006,Z1006⟩,⟨Z1848,(R Z5281 u102 102),Z1848,Z1848⟩,⟨(R u126 Z2771 126),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u103 Z336 103),Z4128,(R Z7598 u44 44),(R u103 Z336 103)⟩,⟨Z1193,(R Z4914 u106 106),Z1193,Z1193⟩,⟨Z2156,(R Z5436 u106 106),Z2156,Z2156⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z6716 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z534,(R (R Z4321 u27 27) u91 91),Z534,Z534⟩,⟨Z1413,(R Z5037 u106 106),Z1413,Z1413⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5594 u27 27) u91 91),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3427,(R Z6863 u44 44),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3712,(R Z7258 u44 44),(R u65 Z70 65)⟩,⟨Z905,Z4567,Z905,Z905⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5201 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2603 113),Z6034,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3983,(R (R (R Z7472 u16 16) u44 44) u80 80),(R u65 Z232 65)⟩,⟨(R Z1036 u88 88),Z4803,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1864,Z5329,Z1864,Z1864⟩,⟨(R u103 Z2819 103),Z6382,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R Z4162 u106 106),(R Z7643 u88 88),(R (R Z378 u16 16) u40 40)⟩,⟨Z1212,Z4941,Z1212,Z1212⟩,⟨Z2222,(R Z5464 u102 102),Z2222,Z2222⟩,⟨(R u126 Z3199 126),Z6751,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z568,(R (R Z4375 u27 27) u91 91),Z568,Z568⟩,⟨(R (R Z1461 u91 91) u124 124),(R (R Z5076 u27 27) u91 91),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2435,(R (R Z5653 u27 27) u91 91),Z2435,Z2435⟩,⟨Z3465,(R (R Z6940 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,(R (R Z7405 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z934,Z4694,Z934,Z934⟩,⟨Z1736,(R Z5228 u106 106),Z1736,Z1736⟩,⟨(R u60 Z2648 60),Z6102,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z276,(R Z4015 u102 102),Z7490,Z276⟩,⟨Z1098,(R Z4829 u102 102),Z1098,Z1098⟩,⟨(R u104 (R u103 Z2004 103) 104),(R (R Z5357 u27 27) u91 91),(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨Z2867,(R Z6470 u88 88),Z2867,Z2867⟩⟩,⟨⟨Z459,(R Z4226 u106 106),(R (R Z7687 u64 64) u88 88),Z459⟩,⟨(R u93 Z1286 93),Z4969,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2277,(R (R Z5521 u27 27) u91 91),Z2277,Z2277⟩,⟨Z3319,(R (R Z6789 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z611,Z4408,Z611,Z611⟩,⟨(R u93 Z1490 93),Z5102,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z5688 u27 27) u91 91) u106 106),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3528,(R Z7036 u64 64),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3616,Z7101,(R u65 Z26 65)⟩,⟨(R Z719 u80 80),(R (R Z4490 u27 27) u91 91),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5132 u27 27) u91 91),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2526 49),(R Z5757 u102 102),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z165,Z3824,(R (R (R Z7430 u16 16) u80 80) u88 88),Z165⟩,⟨Z994,(R Z4759 u102 102),Z994,Z994⟩,⟨Z1821,(R Z5259 u102 102),Z1821,Z1821⟩,⟨Z2734,Z6198,Z2734,Z2734⟩⟩,⟨⟨Z321,Z4080,(R Z7567 u88 88),Z321⟩,⟨(R Z1145 u88 88),(R (R Z4869 u102 102) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u104 (R u103 Z2066 103) 104),(R (R Z5419 u27 27) u91 91),(R u104 (R u103 Z2066 103) 104),(R u104 (R u103 Z2066 103) 104)⟩,⟨(R Z2942 u125 125),Z6590,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z502,Z4274,(R (R Z7781 u44 44) u64 64),Z502⟩,⟨Z1343,(R Z5003 u102 102),Z1343,Z1343⟩,⟨(R u109 Z2321 109),(R Z5566 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3375,(R Z6824 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3652,Z7168,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4526 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1628 u64 64),(R Z5172 u106 106),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2575,Z5978,Z2575,Z2575⟩⟩,⟨⟨Z187,Z3880,(R (R Z7449 u16 16) u80 80),Z187⟩,⟨Z1014,Z4786,Z1014,Z1014⟩,⟨Z1852,Z5298,Z1852,Z1852⟩,⟨(R Z2783 u102 102),(R (R (R Z6322 u16 16) u44 44) u80 80),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z343,Z4135,(R Z7612 u44 44),Z343⟩,⟨(R Z1198 u88 88),Z4922,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2160 u44 44),(R (R Z5443 u27 27) u91 91),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R Z6733 u16 16) u80 80),(R (R (R Z3050 u91 91) u124 124) u127 127),(R (R (R Z3050 u91 91) u124 124) u127 127)⟩⟩,⟨⟨Z543,Z4332,Z543,Z543⟩,⟨Z1427,Z5058,Z1427,Z1427⟩,⟨(R u45 Z2383 45),Z5603,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3436,(R Z6873 u64 64),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3719,(R (R (R Z7295 u16 16) u80 80) u88 88),(R u1 Z89 1)⟩,⟨Z920,(R (R Z4596 u102 102) u106 106),Z920,Z920⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5209,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2613 113),Z6050,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z256,Z3992,(R (R Z7476 u16 16) u80 80),Z256⟩,⟨(R Z1041 u88 88),Z4809,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1880 45),Z5334,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u103 Z2832 103),(R Z6402 u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u104 Z386 104),Z4174,(R (R Z7653 u44 44) u88 88),(R u104 Z386 104)⟩,⟨Z1216,Z4948,Z1216,Z1216⟩,⟨Z2229,(R Z5476 u102 102),Z2229,Z2229⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z6763 u64 64),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4380,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1465 u124 124),Z5082,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R Z5658 u27 27) u91 91),(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨Z3491,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3767,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z127 65)⟩,⟨Z959,Z4737,Z959,Z959⟩,⟨(R Z1761 u102 102),(R (R Z5235 u27 27) u91 91),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2667,Z6118,Z2667,Z2667⟩⟩,⟨⟨Z287,Z4028,(R Z7500 u64 64),Z287⟩,⟨Z1111,(R (R Z4838 u27 27) u91 91),Z1111,Z1111⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5366 u106 106),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨(R u104 Z2872 104),Z6498,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z466,Z4230,(R Z7712 u44 44),Z466⟩,⟨Z1307,Z4974,Z1307,Z1307⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z5526 u27 27) u91 91),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3325,Z6793,Z3325,Z3325⟩⟩,⟨⟨(R Z616 u80 80),Z4453,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1496 93),(R Z5106 u102 102),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R (R Z5698 u27 27) u91 91),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3534,(R (R Z7069 u16 16) u80 80),Z3534,Z3534⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3550,(R (R (R Z7075 u16 16) u44 44) u80 80),(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4473 u27 27) u91 91),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1505 29),(R (R Z5115 u27 27) u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R (R Z5718 u102 102) u106 106),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z141,Z3799,(R (R Z7417 u16 16) u80 80),Z141⟩,⟨Z972,(R Z4742 u102 102),Z972,Z972⟩,⟨(R Z1787 u39 39),Z5241,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2677,(R Z6142 u44 44),Z2677,Z2677⟩⟩,⟨⟨(R Z297 u102 102),Z4051,Z7516,(R Z297 u102 102)⟩,⟨Z1120,(R (R Z4844 u27 27) u91 91),Z1120,Z1120⟩,⟨(R u103 Z2015 103),(R Z5375 u106 106),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u104 Z2883 104),(R Z6542 u44 44),(R u104 Z2883 104),(R u104 Z2883 104)⟩⟩,⟨⟨Z477,Z4238,(R Z7740 u64 64),Z477⟩,⟨Z1323,(R Z4982 u102 102),Z1323,Z1323⟩,⟨(R u45 Z2299 45),(R Z5535 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3335,Z6803,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3632,(R Z7116 u88 88),(R u65 Z31 65)⟩,⟨Z741,(R (R Z4495 u27 27) u91 91),Z741,Z741⟩,⟨(R u63 (R u29 Z1557 29) 63),Z5142,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2532 49),(R (R Z5798 u102 102) u106 106),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z174,Z3830,(R (R (R Z7437 u16 16) u44 44) u80 80),Z174⟩,⟨Z999,Z4769,Z999,Z999⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5268 u102 102),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨Z2750,Z6238,Z2750,Z2750⟩⟩,⟨⟨Z329,(R Z4095 u106 106),(R Z7587 u64 64),Z329⟩,⟨Z1155,Z4894,Z1155,Z1155⟩,⟨Z2083,Z5425,Z2083,Z2083⟩,⟨(R u126 Z2979 126),Z6658,(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R Z510 u106 106),Z4313,(R Z7820 u44 44),(R Z510 u106 106)⟩,⟨Z1353,(R Z5014 u106 106),Z1353,Z1353⟩,⟨Z2329,Z5577,Z2329,Z2329⟩,⟨Z3392,(R Z6847 u64 64),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3672,(R (R Z7191 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4536,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1639,Z5183,Z1639,Z1639⟩,⟨(R u49 Z2586 49),(R Z6002 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z192,Z3885,(R (R Z7455 u16 16) u80 80),Z192⟩,⟨Z1023,(R Z4792 u106 106),Z1023,Z1023⟩,⟨(R u104 Z1857 104),Z5316,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2794,Z6350,Z2794,Z2794⟩⟩,⟨⟨Z353,Z4146,(R Z7629 u64 64),Z353⟩,⟨Z1205,(R Z4928 u102 102),Z1205,Z1205⟩,⟨(R Z2211 u44 44),(R (R Z5449 u27 27) u91 91),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u60 Z3067 60),(R Z6741 u44 44),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z559 u91 91),Z4349,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u60 Z1432 60),Z5063,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z5618 u102 102) u106 106),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,⟨Z3455,(R (R Z6932 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3738,Z7323,(R u1 Z100 1)⟩,⟨Z926,(R Z4606 u102 102),Z926,Z926⟩,⟨Z1723,Z5217,Z1723,Z1723⟩,⟨Z2626,(R Z6074 u44 44),Z2626,Z2626⟩⟩,⟨⟨Z263,(R (R Z4003 u27 27) u91 91),(R (R (R Z7482 u16 16) u64 64) u80 80),Z263⟩,⟨(R u93 Z1076 93),(R Z4817 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1943,Z5342,Z1943,Z1943⟩,⟨Z2847,Z6426,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4206 u27 27) u91 91),(R (R Z7669 u44 44) u88 88),(R u65 Z434 65)⟩,⟨Z1221,(R Z4957 u102 102),Z1221,Z1221⟩,⟨Z2237,Z5499,Z2237,Z2237⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z6781 u16 16) u80 80) u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z595,(R Z4388 u102 102),Z595,Z595⟩,⟨(R u29 Z1477 29),(R (R Z5090 u27 27) u91 91),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u104 Z2472 104),(R (R Z5667 u27 27) u91 91),(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3500,(R (R Z6975 u44 44) u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,(R (R Z7080 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z671,(R (R (R Z4477 u27 27) u91 91) u102 102),Z671,Z671⟩,⟨(R u93 Z1528 93),Z5121,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2518 113),(R Z5732 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z156,Z3813,(R (R (R Z7422 u16 16) u64 64) u80 80),Z156⟩,⟨(R Z986 u91 91),Z4752,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u103 Z1796 103),(R (R Z5248 u27 27) u91 91),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2681,Z6158,Z2681,Z2681⟩⟩,⟨⟨Z302,Z4064,Z7534,Z302⟩,⟨Z1131,(R Z4852 u106 106),Z1131,Z1131⟩,⟨(R u103 Z2022 103),(R Z5386 u102 102),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u49 Z2907 49),Z6558,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z483,Z4256,(R Z7762 u64 64),Z483⟩,⟨Z1330,(R (R Z4991 u27 27) u91 91),Z1330,Z1330⟩,⟨(R (R u45 Z2312 45) u61 61),Z5545,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,Z6809,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3641,(R Z7136 u64 64),(R u1 Z36 1)⟩,⟨Z767,(R (R Z4499 u27 27) u91 91),Z767,Z767⟩,⟨(R u93 Z1581 93),(R Z5150 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2552 113),(R Z5839 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z179,Z3859,(R (R Z7441 u16 16) u80 80),Z179⟩,⟨Z1003,Z4773,Z1003,Z1003⟩,⟨(R u104 Z1845 104),(R (R Z5278 u102 102) u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u126 Z2762 126),Z6270,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u103 Z333 103),Z4122,Z7593,(R u103 Z333 103)⟩,⟨Z1172,(R (R Z4909 u27 27) u91 91),Z1172,Z1172⟩,⟨(R u109 Z2121 109),Z5432,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6678,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z517,Z4317,(R (R Z7831 u44 44) u64 64),Z517⟩,⟨Z1357,(R Z5024 u102 102),Z1357,Z1357⟩,⟨(R u45 Z2334 45),(R (R (R Z5591 u27 27) u91 91) u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3399,Z6853,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R (R Z7200 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z900,(R Z4556 u102 102),Z900,Z900⟩,⟨(R (R Z1656 u80 80) u88 88),Z5197,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),Z6018,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3976,(R (R (R Z7469 u16 16) u44 44) u80 80),(R u65 Z221 65)⟩,⟨Z1030,Z4800,Z1030,Z1030⟩,⟨(R u104 Z1861 104),Z5322,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R Z2810 u39 39),Z6366,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z365,(R Z4154 u102 102),(R Z7638 u88 88),Z365⟩,⟨Z1209,Z4938,Z1209,Z1209⟩,⟨Z2218,Z5458,Z2218,Z2218⟩,⟨(R u126 Z3195 126),Z6745,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z563 u91 91),Z4356,(R Z563 u91 91),(R Z563 u91 91)⟩,⟨Z1453,Z5069,Z1453,Z1453⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5633 u106 106),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3462,(R (R Z6936 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R (R Z7400 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z931,(R Z4659 u106 106),Z931,Z931⟩,⟨Z1729,Z5224,Z1729,Z1729⟩,⟨(R u60 Z2645 60),Z6090,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z268,Z4011,(R (R (R Z7487 u16 16) u64 64) u80 80),Z268⟩,⟨(R u93 Z1088 93),(R (R Z4826 u27 27) u91 91),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1947 u40 40),(R (R Z5353 u27 27) u91 91),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z6454 u88 88),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4216,(R Z7674 u88 88),(R u65 Z447 65)⟩,⟨Z1226,Z4966,Z1226,Z1226⟩,⟨Z2241,(R Z5514 u106 106),Z2241,Z2241⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z6786 u16 16) u44 44) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨Z605,Z4402,Z605,Z605⟩,⟨(R u93 Z1486 93),Z5096,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2490 49),(R (R (R Z5675 u27 27) u91 91) u102 102),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3512,(R Z7017 u44 44),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,Z7097,(R u65 Z23 65)⟩,⟨(R Z695 u16 16),(R (R (R Z4487 u27 27) u91 91) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1532 93),(R (R Z5128 u27 27) u91 91),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2523 49),Z5743,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z162,Z3820,(R (R (R (R Z7427 u16 16) u44 44) u80 80) u88 88),Z162⟩,⟨Z991,(R (R Z4756 u27 27) u91 91),Z991,Z991⟩,⟨(R u103 Z1809 103),(R (R Z5253 u27 27) u91 91),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2713 113),(R Z6186 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z308,(R (R Z4074 u27 27) u91 91),(R Z7547 u44 44),Z308⟩,⟨(R Z1142 u88 88),(R Z4861 u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u104 (R u103 Z2063 103) 104),Z5404,(R u104 (R u103 Z2063 103) 104),(R u104 (R u103 Z2063 103) 104)⟩,⟨(R u113 Z2933 113),Z6578,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z496,(R (R Z4265 u27 27) u91 91),(R Z7778 u44 44),Z496⟩,⟨Z1337,(R (R Z4997 u27 27) u91 91),Z1337,Z1337⟩,⟨(R u109 Z2317 109),(R Z5553 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R Z6818 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,(R Z7144 u64 64),(R u1 Z40 1)⟩,⟨(R Z774 u80 80),Z4516,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1606,(R Z5159 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2556 113),Z5962,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z184,Z3866,(R (R (R Z7446 u16 16) u44 44) u80 80),Z184⟩,⟨Z1007,Z4780,Z1007,Z1007⟩,⟨(R u104 Z1849 104),(R Z5292 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2773,(R (R Z6306 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z340,Z4130,Z7600,Z340⟩,⟨(R Z1195 u88 88),Z4915,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2157 u44 44),Z5437,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R (R (R Z3047 u91 91) u124 124) u127 127),(R Z6719 u88 88),(R (R (R Z3047 u91 91) u124 124) u127 127),(R (R (R Z3047 u91 91) u124 124) u127 127)⟩⟩,⟨⟨(R Z536 u27 27),(R (R Z4322 u27 27) u91 91),(R Z536 u27 27),(R Z536 u27 27)⟩,⟨Z1424,(R Z5038 u106 106),Z1424,Z1424⟩,⟨(R u109 Z2359 109),Z5598,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3432,(R Z6864 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3713,Z7260,(R u65 Z71 65)⟩,⟨Z906,Z4575,Z906,Z906⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5203,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2604 113),Z6038,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z244,Z3984,(R (R (R (R Z7473 u16 16) u44 44) u64 64) u80 80),Z244⟩,⟨(R Z1037 u88 88),(R Z4804 u102 102),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1868,Z5330,Z1868,Z1868⟩,⟨Z2820,Z6386,Z2820,Z2820⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R Z4163 u106 106),(R (R Z7645 u44 44) u88 88),(R (R Z379 u16 16) u40 40)⟩,⟨Z1213,Z4942,Z1213,Z1213⟩,⟨Z2223,Z5469,Z2223,Z2223⟩,⟨(R u126 (R Z3205 u125 125) 126),Z6755,(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z573,(R (R Z4376 u27 27) u91 91),Z573,Z573⟩,⟨(R (R Z1462 u91 91) u124 124),Z5077,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z5654 u27 27) u91 91) u102 102),(R (R (R Z2456 u40 40) u44 44) u64 64),(R (R (R Z2456 u40 40) u44 44) u64 64)⟩,⟨Z3467,(R (R Z6941 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R (R Z7406 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z936,Z4696,Z936,Z936⟩,⟨Z1737,Z5229,Z1737,Z1737⟩,⟨Z2651,Z6106,Z2651,Z2651⟩⟩,⟨⟨Z281,(R Z4016 u102 102),Z7491,Z281⟩,⟨Z1099,(R Z4831 u106 106),Z1099,Z1099⟩,⟨(R u104 (R u103 Z2006 103) 104),(R (R Z5358 u27 27) u91 91),(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨Z2868,(R Z6474 u88 88),Z2868,Z2868⟩⟩,⟨⟨Z460,(R Z4227 u106 106),(R Z7696 u64 64),Z460⟩,⟨(R u93 Z1287 93),(R Z4970 u102 102),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2286,(R (R Z5522 u27 27) u91 91),Z2286,Z2286⟩,⟨Z3320,(R (R Z6790 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4422 u27 27) u91 91),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1491 93),(R (R Z5103 u27 27) u91 91),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z5689 u27 27) u91 91) u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3530,(R (R Z7038 u16 16) u80 80),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3617,(R Z7106 u64 64),(R u65 Z27 65)⟩,⟨(R Z720 u80 80),(R (R Z4491 u27 27) u91 91),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5133 u27 27) u91 91),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u49 Z2528 49),(R Z5769 u106 106),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z166,Z3825,(R (R (R Z7432 u16 16) u80 80) u88 88),Z166⟩,⟨Z995,(R Z4761 u106 106),Z995,Z995⟩,⟨Z1822,(R Z5261 u106 106),Z1822,Z1822⟩,⟨Z2737,(R Z6206 u44 44),Z2737,Z2737⟩⟩,⟨⟨(R Z323 u39 39),Z4084,(R (R Z7571 u44 44) u88 88),(R Z323 u39 39)⟩,⟨Z1146,(R Z4871 u102 102),Z1146,Z1146⟩,⟨(R u104 Z2074 104),Z5420,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2946,Z6594,Z2946,Z2946⟩⟩,⟨⟨Z506,Z4276,Z7788,Z506⟩,⟨Z1347,(R Z5005 u106 106),Z1347,Z1347⟩,⟨(R u109 Z2322 109),(R Z5567 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3382,(R (R Z6828 u64 64) u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R Z7169 u64 64),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4527 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5173 u106 106),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2576 49),(R Z5982 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z188,Z3881,(R (R Z7450 u16 16) u80 80),Z188⟩,⟨Z1015,(R (R Z4787 u27 27) u91 91),Z1015,Z1015⟩,⟨Z1853,Z5299,Z1853,Z1853⟩,⟨Z2787,(R (R Z6326 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u103 Z344 103),Z4136,(R Z7614 u44 44),(R u103 Z344 103)⟩,⟨(R Z1199 u88 88),Z4923,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2162 u44 44),(R (R Z5444 u27 27) u91 91),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R (R Z3051 u91 91) u127 127),Z6734,(R (R Z3051 u91 91) u127 127),(R (R Z3051 u91 91) u127 127)⟩⟩,⟨⟨Z545,(R Z4333 u102 102),Z545,Z545⟩,⟨(R u60 Z1428 60),Z5059,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z5604,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,⟨Z3437,Z6875,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3722,(R (R Z7296 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z921,(R Z4599 u102 102),Z921,Z921⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5210 u27 27) u91 91),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6054 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z259,Z3994,(R (R Z7477 u16 16) u80 80),Z259⟩,⟨Z1042,Z4813,Z1042,Z1042⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5335,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z2835 u127 127),Z6406,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4175,(R Z7655 u88 88),(R u104 Z392 104)⟩,⟨Z1217,Z4952,Z1217,Z1217⟩,⟨Z2230,(R Z5477 u102 102),Z2230,Z2230⟩,⟨(R u126 (R Z3209 u125 125) 126),Z6766,(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4381,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u29 Z1468 29),Z5083,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R Z5659 u27 27) u91 91),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u44 44) u64 64)⟩,⟨Z3493,(R Z6947 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z128 65)⟩,⟨(R Z960 u27 27),Z4738,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1762 u106 106),Z5236,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2670,(R Z6122 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z290,Z4034,(R Z7501 u88 88),Z290⟩,⟨Z1114,(R (R Z4839 u27 27) u91 91),Z1114,Z1114⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5367,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R u104 Z2874 104),Z6510,(R u104 Z2874 104),(R u104 Z2874 104)⟩⟩,⟨⟨Z469,Z4231,(R (R Z7717 u44 44) u64 64),Z469⟩,⟨Z1315,Z4975,Z1315,Z1315⟩,⟨(R Z2293 u124 124),(R (R Z5527 u27 27) u91 91),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3327,(R Z6794 u88 88),Z3327,Z3327⟩⟩,⟨⟨(R Z617 u80 80),Z4455,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5108 u106 106),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2510 113),(R Z5710 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3538,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3538,Z3538⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38167 ok38167)
