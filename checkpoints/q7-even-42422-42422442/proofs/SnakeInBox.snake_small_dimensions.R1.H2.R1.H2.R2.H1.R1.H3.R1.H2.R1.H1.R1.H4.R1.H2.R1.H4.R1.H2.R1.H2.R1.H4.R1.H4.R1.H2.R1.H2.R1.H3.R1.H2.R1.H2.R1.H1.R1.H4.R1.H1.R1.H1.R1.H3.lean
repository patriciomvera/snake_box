import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s31533 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3228009) (lf 114358739402766) (lf 57349)) (node (lf 130303739076749) (lf 95660598951952) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 109962706092076) (lf 121509793800333) (lf 121509793800333)) (node (lf 9372026984762366017710) (lf 1130534357481406472) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 40134926016521) (lf 138551552344080) (lf 8560181045397803286550) (lf 40134926016521)) (node (lf 3691307031) (lf 1135019264605519888) (lf 3691307031) (lf 3691307031)) (node (lf 8120967255) (lf 8855401021365870575662) (lf 8120967255) (lf 8120967255)) (node (lf 140204444672243) (lf 11007123492) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 7748434236364146507923) (lf 1080958479508570156) (lf 9002902928456405270596) (lf 7748434236364146507923)) (node (lf 499757) (lf 9371765731446508404766) (lf 499757) (lf 499757)) (node (lf 1990891) (lf 9150485880549023481910) (lf 1990891) (lf 1990891)) (node (lf 1148555360443678910) (lf 6124949611188743929864) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 88255274414894044227608610) (lf 1135017070347386952) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 963880284776317062) (lf 918834384642424872) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 136904835899593) (lf 9372062992111659581512) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457327) (lf 6051207673089068548108) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3391859) (lf 7305649324896429572116) (lf 7158066364012550996100)) (node (lf 12819226767) (lf 900814488306286608) (lf 12819226767) (lf 12819226767)) (node (lf 62127843385361) (lf 138550008840236) (lf 62127843385361) (lf 62127843385361)) (node (lf 132507192074449) (lf 1130534357749841932) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11476787339) (lf 963877533244899358) (lf 7231871364596804927524) (lf 11476787339)) (node (lf 1107989974220161174) (lf 783713199668396062) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827019) (lf 9297978767246163886132) (lf 1827019) (lf 1827019)) (node (lf 9372063017957968363734) (lf 936856485035114564) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 12282159251) (lf 1008913530592428078) (lf 8560226107782356140102) (lf 12282159251)) (node (lf 4228309023) (lf 9371864810638310735902) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 8855446061760190873654) (lf 7852564517) (lf 7852564517)) (node (lf 3178761) (lf 82472499068936) (lf 3178761) (lf 3178761))) (node (node (lf 88859811120685952352403462) (lf 15033172035) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047028805) (lf 1080973869248479272) (lf 7047028805) (lf 7047028805)) (node (lf 15772246187) (lf 9372062994310682837068) (lf 15772246187) (lf 15772246187)) (node (lf 3473729) (lf 7674593209172499939340) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 8781532965983954173972) (lf 10000375941)) (node (lf 3691421747) (lf 900818886352863248) (lf 3691421747) (lf 3691421747)) (node (lf 712787) (lf 8264952088618760306734) (lf 712787) (lf 712787)) (node (lf 16577880275) (lf 1130537656418992142) (lf 16577880275) (lf 16577880275))) (node (node (lf 112159649513604) (lf 100066497314856) (lf 108862657576996) (lf 112159649513604)) (node (lf 1405189058732654632) (lf 7527046288075924013086) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 8523604055) (lf 112162266251316) (lf 8523604055) (lf 8523604055)) (node (lf 136905708437736) (lf 1071965573368102982) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10067542152) (lf 1080962874132160564) (lf 127557308317776) (lf 10067542152)) (node (lf 1581121) (lf 9150666011339979096094) (lf 1581121) (lf 1581121)) (node (lf 7047274535) (lf 117660629778496) (lf 7047274535) (lf 7047274535)) (node (lf 3277079) (lf 107761266884616) (lf 3277079) (lf 3277079))) (node (node (lf 2751766537) (lf 1080981571400237142) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035209) (lf 1117010363385823272) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127639757) (lf 139654889193596) (lf 139104127639757) (lf 139104127639757)) (node (lf 3293515) (lf 9003056020057410568204) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764917767) (lf 112163272884240) (lf 8707601875600417259542) (lf 4764917767)) (node (lf 93091568025196665124454420) (lf 900825483422728208) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426780905495) (lf 8855337970971087274030) (lf 65426780905495) (lf 65426780905495)) (node (lf 1135043461982863588) (lf 16845537300) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 95668115988614) (lf 139648916504616) (lf 8560181054193896308774) (lf 95668115988614)) (node (lf 2056383) (lf 7527082316872943042590) (lf 2056383) (lf 2056383)) (node (lf 876645) (lf 9371954894725486215220) (lf 876645) (lf 876645)) (node (lf 1711436586065690684) (lf 1130537662727225452) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8191210140077751713934) (lf 1144014371850010678) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 1008901980485435432) (lf 125907840344261) (lf 125907840344261)) (node (lf 15503777959) (lf 9150503904843137646664) (lf 15503777959) (lf 15503777959)) (node (lf 3195173) (lf 134149546344456) (lf 3195173) (lf 3195173))) (node (node (lf 59926403964965) (lf 1144050655733727352) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551710733) (lf 9371729710346070769708) (lf 59928551710733) (lf 59928551710733)) (node (lf 9298240007368015970476) (lf 1130480481410842632) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3391835) (lf 9002749776382260445198) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 134149948997646) (lf 1138821)) (node (lf 61026049777679) (lf 109955994943504) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707800064226900869260) (lf 9371846803936382615596) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712696983726) (lf 16845438984) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9740205152082650513412) (lf 878296495940796446) (lf 8560226081394077073430) (lf 9740205152082650513412)) (node (lf 65424633258007) (lf 16107044880) (lf 65424633258007) (lf 65424633258007)) (node (lf 991305) (lf 8855446057362144362542) (lf 991305) (lf 991305)) (node (lf 140204444672215) (lf 1130511269750145062) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 12147925139) (lf 1135014320024813612) (lf 8707800059272789360708) (lf 12147925139)) (node (lf 12953559213) (lf 9298023791147809767454) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 7896125297933001785398) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 76974940848136) (lf 3162371) (lf 3162371))) (node (node (lf 99517413499013) (lf 963882476215304227) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 1080963973643681832) (lf 1646665) (lf 1646665)) (node (lf 1080992019110461640) (lf 131955086458956) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424567) (lf 8559964867118130970636) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3342711) (lf 9076536755975767752724) (lf 2483101701)) (node (lf 131403384938639) (lf 1116987273641295888) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396716465226405969936) (lf 9371909854331165917228) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177961) (lf 9396248588) (lf 16175177961) (lf 16175177961))) (node (node (lf 1155085) (lf 1080971123556745246) (lf 9002758795676143108132) (lf 1155085)) (node (lf 4362526773) (lf 900806791724859422) (lf 4362526773) (lf 4362526773)) (node (lf 2056403) (lf 8265006135112823734324) (lf 2056403) (lf 2056403)) (node (lf 2039929) (lf 1130533261996294212) (lf 2039929) (lf 2039929))) (node (node (lf 14429708439) (lf 819754099167117364) (lf 114362497499206) (lf 14429708439)) (node (lf 8523341855) (lf 136350046027806) (lf 8523341855) (lf 8523341855)) (node (lf 15638241477) (lf 9298239977124063477814) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 9002749773083725561864) (lf 3293449) (lf 3293449))) (node (node (lf 127005875298439) (lf 16107724912) (lf 127005875298439) (lf 127005875298439)) (node (lf 5436416009) (lf 1008918473160097832) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478797) (lf 136353804124246) (lf 68726792478797) (lf 68726792478797)) (node (lf 3178821) (lf 7305793435686459179020) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 107212987154448) (lf 9002947938064399990804) (lf 13221666949)) (node (lf 16308936883) (lf 1080962874132037648) (lf 16308936883) (lf 16308936883)) (node (lf 958547) (lf 7896026214343152943150) (lf 958547) (lf 958547)) (node (lf 8389566579) (lf 738675560972320788) (lf 8389566579) (lf 8389566579))) (node (node (lf 112161729912964) (lf 112161125400616) (lf 9076843009546522525732) (lf 112161729912964)) (node (lf 1007677) (lf 8855211861385427648542) (lf 1007677) (lf 1007677)) (node (lf 17114603743) (lf 123157382692916) (lf 17114603743) (lf 17114603743)) (node (lf 16712106216) (lf 13288562758) (lf 16712106216) (lf 16712106216))) (node (node (lf 156134677839884) (lf 864791194952532022) (lf 135253889826896) (lf 156134677839884)) (node (lf 565315) (lf 9372062969021915398174) (lf 565315) (lf 565315)) (node (lf 7986798663) (lf 138551351017536) (lf 7986798663) (lf 7986798663)) (node (lf 3391773) (lf 108860778528776) (lf 3391773) (lf 3391773))) (node (node (lf 1400875) (lf 1144031964036055126) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 1117015860944044072) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507057823949) (lf 9371954913417183887446) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539277) (lf 134149814779916) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11208302727) (lf 1597456) (lf 90170020102166) (lf 11208302727)) (node (lf 103915996881045) (lf 1135012667535654928) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 112161863598126) (lf 135804653068487) (lf 135804653068487)) (node (lf 1135043461982748852) (lf 1130511268676403222) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 44531361898505) (lf 810742495423397932) (lf 114360350015526) (lf 44531361898505)) (node (lf 1400987) (lf 8855247890182446678046) (lf 1400987) (lf 1400987)) (node (lf 843811) (lf 7379562420672666271798) (lf 843811) (lf 843811)) (node (lf 1139548161054703804) (lf 1130537662861443182) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15033958558) (lf 12885450816) (lf 15033958558) (lf 15033958558)) (node (lf 8412634141899923931268) (lf 819754091852234792) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129453998121) (lf 131954818023496) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211559) (lf 6124958620587021942796) (lf 3211559) (lf 3211559))) (node (node (lf 11068532857727317475340) (lf 774706000279355408) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 9150395803058917769260) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826572574827) (lf 1130484879457419272) (lf 69826572574827) (lf 69826572574827)) (node (lf 3375457) (lf 7674593210272011567118) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 7231799298206673846292) (lf 1138823)) (node (lf 11142328850567594852366) (lf 131948911853584) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1712209) (lf 8855355984270085161004) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 738675560435449868) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1138699) (lf 819744752982736926) (lf 9003056025554968707094) (lf 1138699)) (node (lf 135801968418983) (lf 1080987063388209168) (lf 135801968418983) (lf 135801968418983)) (node (lf 680011) (lf 9298239972726016966702) (lf 680011) (lf 680011)) (node (lf 136905775308983) (lf 1130531060959739942) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47830836371475) (lf 819750800632234030) (lf 8707908145663846449220) (lf 47830836371475)) (node (lf 16980091053) (lf 7896107270340352737310) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 123157516910646) (lf 7315726437) (lf 7315726437)) (node (lf 3260675) (lf 8559928836122088685576) (lf 3260675) (lf 3260675))) (node (node (lf 1026919682631049378) (lf 1117004870861127756) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 5436416071) (lf 900825483422728232) (lf 5436416071) (lf 5436416071)) (node (lf 7449976939) (lf 8265105227498765598796) (lf 7449976939) (lf 7449976939)) (node (lf 3359035) (lf 7231862344203410636812) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 7674593213570546450452) (lf 4630618117)) (node (lf 16174817455) (lf 900815587817930768) (lf 16174817455) (lf 16174817455)) (node (lf 132506252353741) (lf 9371954890327439704108) (lf 132506252353741) (lf 132506252353741)) (node (lf 1990771) (lf 738668412469018638) (lf 1990771) (lf 1990771))) (node (node (lf 5167521805) (lf 1134993975838007326) (lf 8707745998485074772004) (lf 5167521805)) (node (lf 8120705079) (lf 1008893184392364062) (lf 8120705079) (lf 8120705079)) (node (lf 9224371956932425629850) (lf 9371810779537410097204) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8121147497) (lf 1130538759554515012) (lf 8121147497) (lf 8121147497))) (node (node (lf 118208171532435) (lf 918833290969448500) (lf 127556637229126) (lf 118208171532435)) (node (lf 17114341567) (lf 8855401012569777553438) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 109964048269376) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 8707610875103090622472) (lf 3293453) (lf 3293453))) (node (node (lf 1035927981061849222) (lf 16644595832) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 14362001448) (lf 128106595147973) (lf 128106595147973)) (node (lf 68727060930605) (lf 136354475212896) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342661) (lf 7674737324360576057356) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 107213926793232) (lf 127553281785876) (lf 1006706695)) (node (lf 1482805) (lf 864791188308672528) (lf 1482805) (lf 1482805)) (node (lf 565269) (lf 7379562416274619760686) (lf 565269) (lf 565269)) (node (lf 8389566517) (lf 891797948303196180) (lf 8389566517) (lf 8389566517))) (node (node (lf 25840603766799) (lf 1597480) (lf 129753378816036) (lf 25840603766799)) (node (lf 1564861) (lf 7527055295275178770462) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 139650057355316) (lf 17114587295) (lf 17114587295)) (node (lf 2072827) (lf 16846028880) (lf 2072827) (lf 2072827))) (node (node (lf 156134677839884) (lf 12214362166) (lf 135255500439656) (lf 156134677839884)) (node (lf 1614019) (lf 11543085096) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 8855446067257749012544) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 114358336749576) (lf 3522845) (lf 3522845))) (node (node (lf 11611234443) (lf 1135030262339436640) (lf 11611234443) (lf 11611234443)) (node (lf 7181279307) (lf 1135043453861691432) (lf 7181279307) (lf 7181279307)) (node (lf 132507057627309) (lf 9372062999808240975958) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424597) (lf 7305586271203111387150) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13355835527) (lf 131952334995472) (lf 7305793441184017317910) (lf 13355835527)) (node (lf 1098981675319574692) (lf 1080973869248479248) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 999917328870719638) (lf 9150503890549486485550) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69827109511223) (lf 10403102742) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1225023080250851336) (lf 900827139401121836) (lf 127554489745446) (lf 1225023080250851336)) (node (lf 1548349) (lf 7084369466302363254814) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 9150449851752004452406) (lf 1925349) (lf 1925349)) (node (lf 2089087) (lf 1130538762775740532) (lf 2089087) (lf 2089087))) (node (node (lf 417827) (lf 1080969474624847936) (lf 417827) (lf 417827)) (node (lf 12027664485213765386246) (lf 12080021544) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108807751456828358694338600) (lf 8855401035659521736776) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3309867) (lf 6051198665889813790732) (lf 3309867) (lf 3309867))) (node (node (lf 11611234445) (lf 864777994168942608) (lf 11611234445) (lf 11611234445)) (node (lf 114912724082885) (lf 8264961094718503436332) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203907735787) (lf 882790748243132424) (lf 140203907735787) (lf 140203907735787)) (node (lf 3514795) (lf 8560172033800502018062) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 9002686729286012026900) (lf 1204363)) (node (lf 16040452267) (lf 783720896249823248) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395921) (lf 117659287601196) (lf 53331750395921) (lf 53331750395921)) (node (lf 1657386792662138960) (lf 936833944040112140) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5033287691) (lf 10940039198) (lf 130851950936086) (lf 5033287691)) (node (lf 135802505322647) (lf 1144046255204073488) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810635) (lf 100067638165556) (lf 1810635) (lf 1810635)) (node (lf 140204310323415) (lf 11141341222) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10256777031044682629126) (lf 13087653934) (lf 129755526299716) (lf 10256777031044682629126)) (node (lf 4362592303) (lf 112160789856286) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 139650191573046) (lf 7852630117) (lf 7852630117)) (node (lf 3482023) (lf 81372987424776) (lf 3482023) (lf 3482023))) (node (node (lf 1368103) (lf 14362632278) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1135012667535654952) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 8855446073854818779212) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 9002749775282748817420) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 7305793440084505690132) (lf 9463472261)) (node (lf 131954281660588) (lf 1135002771930857488) (lf 131954281660588) (lf 131954281660588)) (node (lf 131956429430988) (lf 9372062976718496792620) (lf 131956429430988) (lf 131956429430988)) (node (lf 111830139851395719213236274) (lf 1130531059349127182) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 81000834017446539126980612) (lf 107213926793256) (lf 8707755005684329529380) (lf 81000834017446539126980612)) (node (lf 8120606761) (lf 1144001175226744862) (lf 8120606761) (lf 8120606761)) (node (lf 1826911) (lf 8855337974269622157364) (lf 1826911) (lf 1826911)) (node (lf 991349) (lf 1130517868967493702) (lf 991349) (lf 991349))) (node (node (lf 1237141) (lf 963869287243235380) (lf 134153707094086) (lf 1237141)) (node (lf 12819226783) (lf 8855446048566051340318) (lf 12819226783) (lf 12819226783)) (node (lf 1892455) (lf 9298059838636526469184) (lf 1892455) (lf 1892455)) (node (lf 3457297) (lf 7674728314962298044424) (lf 3457297) (lf 3457297))) (node (node (lf 57727112241189) (lf 17046986878) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147913) (lf 16912449576) (lf 128106595147913) (lf 128106595147913)) (node (lf 110016382146554406048989228) (lf 138554572243056) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3260743) (lf 9076689873965052117004) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1543626759) (lf 98960543219728) (lf 6125057705276382412822) (lf 1543626759)) (node (lf 64324987412501) (lf 963870381587218448) (lf 64324987412501) (lf 64324987412501)) (node (lf 7986667591) (lf 7527172397661583638574) (lf 7986667591) (lf 7986667591)) (node (lf 139104933028069) (lf 1071941933398343700) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 783713206178758790) (lf 131952334995496) (lf 8707745999584586399782) (lf 783713206178758790)) (node (lf 2056381) (lf 8855220868584682405918) (lf 2056381) (lf 2056381)) (node (lf 15101321425) (lf 9371909858729212428340) (lf 15101321425) (lf 15101321425)) (node (lf 2072701) (lf 1130538761970434152) (lf 2072701) (lf 2072701))) (node (node (lf 1288081174635470870) (lf 1008913531129298998) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1613893) (lf 900815587817930792) (lf 1613893) (lf 1613893)) (node (lf 16040911047) (lf 9372081002112122585152) (lf 16040911047) (lf 16040911047)) (node (lf 3473695) (lf 127552476479496) (lf 3473695) (lf 3473695))) (node (node (lf 15771984011) (lf 1135039055815114819) (lf 15771984011) (lf 15771984011)) (node (lf 15772246155) (lf 7895990184446622285868) (lf 15772246155) (lf 15772246155)) (node (lf 139104127393965) (lf 9372063005305799114848) (lf 139104127393965) (lf 139104127393965)) (node (lf 3277145) (lf 7231862345302922264590) (lf 3277145) (lf 3277145)))) (node (node (node (lf 7305658333200028598407) (lf 136347495456784) (lf 8781532967083465801750) (lf 7305658333200028598407)) (node (lf 1098981675319459988) (lf 13690830864) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9076798001593970114710) (lf 136351119769646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69826975162455) (lf 891802896575283236) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 14161191059) (lf 11543273516) (lf 135251071254566) (lf 14161191059)) (node (lf 8389140541) (lf 8264961087021922041886) (lf 8389140541) (lf 8389140541)) (node (lf 1925351) (lf 109963377180726) (lf 1925351) (lf 1925351)) (node (lf 14093884496544365527102) (lf 16846340214) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1466531) (lf 13423370312) (lf 1466531) (lf 1466531)) (node (lf 127008023060679) (lf 1135006070465789992) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789404873) (lf 9371954905720602493000) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506477) (lf 8707529812508821061644) (lf 3506477) (lf 3506477))) (node (node (lf 15906218149) (lf 1080950779503951888) (lf 15906218149) (lf 15906218149)) (node (lf 130306155323589) (lf 7896071249239915102252) (lf 130306155323589) (lf 130306155323589)) (node (lf 140203907735727) (lf 936833943771676680) (lf 140203907735727) (lf 140203907735727)) (node (lf 3228003) (lf 8560181040999756775438) (lf 3228003) (lf 3228003)))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 9003056021156922195982) (lf 155653)) (node (lf 8707709974640019669132) (lf 98959536488464) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130305886822541) (lf 7896107278036934131756) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080995317913796782) (lf 1130537656016338952) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9740061023700435124228) (lf 139648916504592) (lf 8707754997987748134934) (lf 9740061023700435124228)) (node (lf 7986405415) (lf 1144026463994478608) (lf 7986405415) (lf 7986405415)) (node (lf 8120885321) (lf 9150548926545760272430) (lf 8120885321) (lf 8120885321)) (node (lf 136905775538391) (lf 11006861348) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1220629) (lf 1080971124496269356) (lf 9076689904751377694788) (lf 1220629)) (node (lf 8389107757) (lf 7379562407478526738462) (lf 8389107757) (lf 8389107757)) (node (lf 1925315) (lf 9298059833138968330294) (lf 1925315) (lf 1925315)) (node (lf 1148555360443547838) (lf 7674476113383164837896) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 88255274378863047984037892) (lf 13691543628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 12214255656) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 136905372803273) (lf 9372081006510169096264) (lf 136905372803273) (lf 136905372803273)) (node (lf 3506479) (lf 7231799293808627335180) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3162487) (lf 8560027921910960783380) (lf 1089541)) (node (lf 16040583343) (lf 918828887084204048) (lf 16040583343) (lf 16040583343)) (node (lf 62128917192721) (lf 139649520484396) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175194345) (lf 1130537656284774412) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624270987) (lf 1008895937332641822) (lf 7305658340891777351716) (lf 13624270987)) (node (lf 1107986125593821334) (lf 810734797835272222) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2056415) (lf 7379562419573154644020) (lf 2056415) (lf 2056415)) (node (lf 9372063017957968363702) (lf 1130517868833275972) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 14429642899) (lf 1080971124630487086) (lf 8707800060372300988486) (lf 14429642899)) (node (lf 8523341879) (lf 117658348077086) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 9150593966940080570422) (lf 6778560549) (lf 6778560549)) (node (lf 3211529) (lf 6125057697579801018376) (lf 3211529) (lf 3211529))) (node (node (lf 100617059360903) (lf 15033983072) (lf 100617059360903) (lf 100617059360903)) (node (lf 4899512329) (lf 1135017065582231592) (lf 4899512329) (lf 4899512329)) (node (lf 9224444023324234301610) (lf 9372081008709192351820) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506497) (lf 8560036924712169029644) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 8560181044298291658772) (lf 11074117765)) (node (lf 92487031301390908245950482) (lf 918833285130780688) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16309215443) (lf 7084369475098456277038) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 10403037198) (lf 16577880243) (lf 16577880243))) (node (node (lf 918828891447050372) (lf 105564055535656) (lf 114360215797796) (lf 918828891447050372)) (node (lf 516157) (lf 94568603549726) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 9150503893848021368884) (lf 6376054815) (lf 6376054815)) (node (lf 16712122612) (lf 1130534361642156102) (lf 16712122612) (lf 16712122612))) (node (node (lf 1302683) (lf 1116991674574110772) (lf 129756331606096) (lf 1302683)) (node (lf 175926223028284) (lf 9298239963929923944478) (lf 175926223028284) (lf 175926223028284)) (node (lf 7986864231) (lf 123158187999296) (lf 7986864231) (lf 7986864231)) (node (lf 3293463) (lf 7674737322161552801800) (lf 3293463) (lf 3293463))) (node (node (lf 7046766629) (lf 1117010366271782998) (lf 7046766629) (lf 7046766629)) (node (lf 1044949476249747652) (lf 1135024762163740712) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127639725) (lf 8855446079352376918102) (lf 139104127639725) (lf 139104127639725)) (node (lf 3342667) (lf 9076842996352382992396) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4765048839) (lf 286736) (lf 8781388851895389683734) (lf 4765048839)) (node (lf 99517816152213) (lf 918839882200645648) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804116164807) (lf 9150485876150976970798) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863540) (lf 738675561106538518) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 783713206178758790) (lf 783720896249823267) (lf 9002902911963730853926) (lf 783713206178758790)) (node (lf 1466539) (lf 98966650126366) (lf 1466539) (lf 1466539)) (node (lf 942181) (lf 9298276004821570879540) (lf 942181) (lf 942181)) (node (lf 139104664527069) (lf 15838961772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1581215) (lf 918839888039215168) (lf 1581215) (lf 1581215)) (node (lf 112713432342661) (lf 1116988373152940072) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 9371864833728054919240) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 135249057988616) (lf 3260709) (lf 3260709))) (node (node (lf 59926403964941) (lf 1144052854756982908) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928820162629) (lf 7379508371979579588652) (lf 59928820162629) (lf 59928820162629)) (node (lf 9298226494919463764140) (lf 698136016694919176) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3490139) (lf 9076536752677232869390) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 135249460641806) (lf 1204357)) (node (lf 11142112669538808283150) (lf 112155286634512) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898132620) (lf 112161729380396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 698136016963354636) (lf 1974385) (lf 1974385))) (node (node (lf 13490004103) (lf 783715955963707422) (lf 9076734915458884042774) (lf 13490004103)) (node (lf 65424633159703) (lf 16643981328) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549304248956272712) (lf 9150593962542034059310) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 140204444672183) (lf 891803996086911014) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12147925125) (lf 1144008874291871788) (lf 9002947964452679057476) (lf 12147925125)) (node (lf 16980123837) (lf 9371810767442782191646) (lf 16980123837) (lf 16980123837)) (node (lf 1597603) (lf 8265060179407863906358) (lf 1597603) (lf 1597603)) (node (lf 3195139) (lf 6051171642093026263048) (lf 3195139) (lf 3195139))) (node (node (lf 125906229502117) (lf 1008918479804039244) (lf 125906229502117) (lf 125906229502117)) (node (lf 4899528773) (lf 1116992771199516712) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129425608) (lf 136353133035596) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3178809) (lf 9076473701182937939980) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 90169885884436) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 1135001672419213328) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901350691461164236816) (lf 8855446056262632734764) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16175177937) (lf 16845471756) (lf 16175177937) (lf 16175177937))) (node (node (lf 1140957195) (lf 1116979577059827742) (lf 91270471270436) (lf 1140957195)) (node (lf 3691421737) (lf 918821190502776862) (lf 3691421737) (lf 3691421737)) (node (lf 1728667) (lf 8855301945472603127860) (lf 1728667) (lf 1728667)) (node (lf 66528440393833) (lf 1071964473856475204) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12282159239) (lf 864790095440904244) (lf 8707908146763358076998) (lf 12282159239)) (node (lf 12953575607) (lf 138549069316126) (lf 12953575607) (lf 12953575607)) (node (lf 15638241445) (lf 9298276005921082507318) (lf 15638241445) (lf 15638241445)) (node (lf 3326217) (lf 90169080578056) (lf 3326217) (lf 3326217))) (node (node (lf 819750800901554310) (lf 16643981347) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 1080976068271767592) (lf 57729796874249) (lf 57729796874249)) (node (lf 68726792478765) (lf 138552827412566) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195205) (lf 7674728317161321299980) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 10939072528) (lf 114359142055956) (lf 13221798021)) (node (lf 12282388627) (lf 1116991671687872528) (lf 12282388627) (lf 12282388627)) (node (lf 679957) (lf 8264961095818015064110) (lf 679957) (lf 679957)) (node (lf 8389599349) (lf 747682760227078164) (lf 8389599349) (lf 8389599349))) (node (node (lf 1171471) (lf 112163272884264) (lf 127554355527716) (lf 1171471)) (node (lf 516139) (lf 9150359766565317345310) (lf 516139) (lf 516139)) (node (lf 15101321375) (lf 131953475846196) (lf 15101321375) (lf 15101321375)) (node (lf 1024123) (lf 16845946950) (lf 1024123) (lf 1024123))) (node (node (lf 19059081228) (lf 900819991971561526) (lf 9003074085033454960744) (lf 19059081228)) (node (lf 581699) (lf 9372080983420424912926) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 139650862661696) (lf 7986798631) (lf 7986798631)) (node (lf 3440925) (lf 8560226073697495678984) (lf 3440925) (lf 3440925))) (node (node (lf 3154485291) (lf 1144031966183538774) (lf 3154485291) (lf 3154485291)) (node (lf 1044949476249747592) (lf 1135030259721961512) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 132507057823917) (lf 9150666042126304673878) (lf 132507057823917) (lf 132507057823917)) (node (lf 3178833) (lf 5534689832924518449166) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 117660831105040) (lf 7231871356900223533078) (lf 13355786375)) (node (lf 134702859460757) (lf 1144019866924613648) (lf 134702859460757) (lf 134702859460757)) (node (lf 122609976533143) (lf 7896125293534955274286) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 1130531059885998102) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 819749701120606252) (lf 8707908129171172032550) (lf 44531361882121)) (node (lf 2056363) (lf 9150395795362336374814) (lf 2056363) (lf 2056363)) (node (lf 942147) (lf 105565330604086) (lf 942147) (lf 942147)) (node (lf 1139548161054572732) (lf 1108016360619688046) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 303139) (lf 13087801408) (lf 303139) (lf 303139)) (node (lf 1026930679425286276) (lf 864790088797028392) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820872) (lf 136352864600136) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260711) (lf 7305550241306580729868) (lf 3260711) (lf 3260711))) (node (node (lf 11068532865973856059404) (lf 783713199668314128) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 12248998395249496195084) (lf 9371756731943835041836) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 69826572574823) (lf 738675560167014408) (lf 69826572574823) (lf 69826572574823)) (node (lf 3408225) (lf 8560036925811680657422) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204359) (lf 3244399) (lf 7305586274501646270484) (lf 1204359)) (node (lf 11142328850567594819598) (lf 136347495235600) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 53331750395977) (lf 9150503889449974857772) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 882790748511567884) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1006739467) (lf 819741998096760862) (lf 9076843001849941131286) (lf 1006739467)) (node (lf 135801968418967) (lf 1135030259721961488) (lf 135801968418967) (lf 135801968418967)) (node (lf 1558312547588390986) (lf 9372026949020989390894) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 140204310421719) (lf 1130533259983028262) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30238650327047) (lf 864786796906020910) (lf 9003056050843736145988) (lf 30238650327047)) (node (lf 1135012671898681516) (lf 8855337962174994251806) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7852597349) (lf 131953610063926) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 9076437670186895654920) (lf 3293443) (lf 3293443))) (node (node (lf 1026915284114751620) (lf 1135019269370642508) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 12885426216) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742795) (lf 8855401037858544992332) (lf 7315742795) (lf 7315742795)) (node (lf 3391803) (lf 7305649320498383061004) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 8560036929110215540756) (lf 2483200005)) (node (lf 16174817453) (lf 918829986595848208) (lf 16174817453) (lf 16174817453)) (node (lf 132506252353737) (lf 9150666019036560490540) (lf 132506252353737) (lf 132506252353737)) (node (lf 7986913395) (lf 882790748645785614) (lf 7986913395) (lf 7986913395))) (node (node (lf 42334217707533) (lf 1144003926154002462) (lf 8781532974780047196196) (lf 42334217707533)) (node (lf 8120623145) (lf 1080950779504033822) (lf 8120623145) (lf 8120623145)) (node (lf 15101305037) (lf 7527172400960118521908) (lf 15101305037) (lf 15101305037)) (node (lf 991351) (lf 13154607172) (lf 991351) (lf 991351))) (node (node (lf 118209782145171) (lf 918833285130903604) (lf 129755660517446) (lf 118209782145171)) (node (lf 12819292335) (lf 9150548917749667250206) (lf 12819292335) (lf 12819292335)) (node (lf 16443547845) (lf 8265042170506912530496) (lf 16443547845) (lf 16443547845)) (node (lf 3244303) (lf 9002758780282980319240) (lf 3244303) (lf 3244303))) (node (node (lf 8486322024707295297670) (lf 16912769148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 15033172008) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 138553498501216) (lf 62129722466349) (lf 62129722466349)) (node (lf 3162439) (lf 8560181039900245147660) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 95668450738192) (lf 9003074038853966594068) (lf 1543577607)) (node (lf 3557187621) (lf 900819985864507408) (lf 3557187621) (lf 3557187621)) (node (lf 958485) (lf 105564793733166) (lf 958485) (lf 958485)) (node (lf 139104933028083) (lf 1044920335634071572) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9961448974183116652550) (lf 117660831105064) (lf 134151425392676) (lf 9961448974183116652550)) (node (lf 1548467) (lf 95668115193886) (lf 1548467) (lf 1548467)) (node (lf 1843297) (lf 8265105214304626065460) (lf 1843297) (lf 1843297)) (node (lf 2089211) (lf 1130533264412213352) (lf 2089211) (lf 2089211))) (node (node (lf 1302559) (lf 963870386754863158) (lf 134156257230956) (lf 1302559)) (node (lf 1630403) (lf 1008900880973791272) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 9298239982621621616704) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 8707908112678497615880) (lf 3359007) (lf 3359007))) (node (node (lf 15772000427) (lf 1144037461594194016) (lf 15772000427) (lf 15772000427)) (node (lf 12175328511995280900106) (lf 1144050653250650152) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 139104127590605) (lf 9150666047623862812768) (lf 139104127590605) (lf 139104127590605)) (node (lf 3539285) (lf 9076473702282449567758) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11208417415) (lf 131948912074768) (lf 7674728322658879438870) (lf 11208417415)) (node (lf 1098981675319574676) (lf 1117002666804314128) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553951382) (lf 117659421818926) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528440148023) (lf 16845553686) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1225023080250834952) (lf 918828892922937388) (lf 129753513033766) (lf 1225023080250834952)) (node (lf 4362575925) (lf 7527091324072197799966) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 9298023804341949300790) (lf 1990885) (lf 1990885)) (node (lf 14093884496544902529118) (lf 16375832692) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1351843) (lf 1144019869408149568) (lf 1351843) (lf 1351843)) (node (lf 12027736542807803314182) (lf 1008905279020367912) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 108807751488355205487591464) (lf 9298122893429356281928) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3326251) (lf 6124985642184786214924) (lf 3326251) (lf 3326251))) (node (node (lf 15906218155) (lf 900806791724777488) (lf 15906218155) (lf 15906218155)) (node (lf 114912724082829) (lf 7379562415175108132908) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507192090799) (lf 1130511267736879112) (lf 132507192090799) (lf 132507192090799)) (node (lf 3539297) (lf 8781532962685419290638) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 82473304375316) (lf 1335435)) (node (lf 12819226791) (lf 810742494416699408) (lf 12819226791) (lf 12819226791)) (node (lf 62127843418129) (lf 123156845821996) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792527921232) (lf 1130531059214909452) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 9597722763) (lf 10603749406) (lf 9076897045045469675542) (lf 9597722763)) (node (lf 135801968320663) (lf 1135043453861691408) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 7896026217641687826484) (lf 2056413) (lf 2056413)) (node (lf 140204310323383) (lf 16845684774) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10256777044238822162438) (lf 1008901980485435427) (lf 130855037943876) (lf 10256777044238822162438)) (node (lf 4362592287) (lf 7896125284738862252062) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 8265105215404137693238) (lf 7315693637) (lf 7315693637)) (node (lf 3514795) (lf 7231799291609604079624) (lf 3514795) (lf 3514795))) (node (node (lf 30239724216359) (lf 14362001475) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436416069) (lf 918844280247222312) (lf 5436416069) (lf 5436416069)) (node (lf 15906726091) (lf 9150593979034708475980) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 9076536751577721241612) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 7674728321559367811092) (lf 10000343173)) (node (lf 16107700398) (lf 1144009971319816208) (lf 16107700398) (lf 16107700398)) (node (lf 131956429430984) (lf 9372080991117006307372) (lf 131956429430984) (lf 131956429430984)) (node (lf 16577896691) (lf 1130533258372415502) (lf 16577896691) (lf 16577896691))) (node (node (lf 112711552835723) (lf 95668450738216) (lf 8781541981979301953572) (lf 112711552835723)) (node (lf 8120705065) (lf 6420241643651337650206) (lf 8120705065) (lf 8120705065)) (node (lf 6510338135) (lf 9150485879449511854132) (lf 6510338135) (lf 6510338135)) (node (lf 991337) (lf 1044943975603830854) (lf 991337) (lf 991337))) (node (node (lf 10134659209) (lf 963877534721294388) (lf 135253218738246) (lf 10134659209)) (node (lf 17114325167) (lf 9150593953745941037086) (lf 17114325167) (lf 17114325167)) (node (lf 7449944167) (lf 9371846814931498893376) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 8560172030501967134728) (lf 3522833) (lf 3522833))) (node (node (lf 2751782921) (lf 17046683715) (lf 2751782921) (lf 2751782921)) (node (lf 128107132035269) (lf 17046683688) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104396091627) (lf 139654083887216) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293511) (lf 8560226075896518934540) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2617368583) (lf 100066497314832) (lf 7231862349700968775702) (lf 2617368583)) (node (lf 3557072917) (lf 1116992771199516688) (lf 3557072917) (lf 3557072917)) (node (lf 5839052823) (lf 109962840309806) (lf 5839052823) (lf 5839052823)) (node (lf 139104933028021) (lf 1130534358286712852) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 86871016292486) (lf 136350381572136) (lf 8781532975879558823974) (lf 86871016292486)) (node (lf 1564851) (lf 9297942726354516951070) (lf 1564851) (lf 1564851)) (node (lf 15101305041) (lf 8855446060660679245876) (lf 15101305041) (lf 15101305041)) (node (lf 1711436586065756268) (lf 15570526312) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1288081174635470862) (lf 1080963977066709046) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 5167980613) (lf 918829986595848232) (lf 5167980613) (lf 5167980613)) (node (lf 16040911015) (lf 112163608428616) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 9003074032256896827400) (lf 3490079) (lf 3490079))) (node (node (lf 8633859947400709554314) (lf 1144046257687216240) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 8264925065921484406828) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9298240007368016167116) (lf 9372081019704308629600) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3293529) (lf 7305649321597894688782) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1122313) (lf 136352529055760) (lf 9076680872263355498518) (lf 1122313)) (node (lf 1499191) (lf 1008918473160097808) (lf 1499191) (lf 1499191)) (node (lf 794711) (lf 138550143057966) (lf 794711) (lf 794711)) (node (lf 69826975031351) (lf 1130512369127571492) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 12013723795) (lf 13087637548) (lf 7674737355146901635140) (lf 12013723795)) (node (lf 4094074925) (lf 8855256897381701435422) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 7896107283534492270646) (lf 1990887) (lf 1990887)) (node (lf 115457101795695841518534718) (lf 5239505895649074839560) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1351717) (lf 963880277192015907) (lf 1351717) (lf 1351717)) (node (lf 118210990497927) (lf 1144013269854748712) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 9298239987019668127816) (lf 136904835915977) (lf 136904835915977)) (node (lf 3522861) (lf 8781316788803793485836) (lf 3522861) (lf 3522861))) (node (node (lf 12684992653) (lf 1116979577059786768) (lf 12684992653) (lf 12684992653)) (node (lf 114912724033677) (lf 8265006130714777223212) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485231) (lf 1044920334828765192) (lf 140203773485231) (lf 140203773485231)) (node (lf 3309923) (lf 9076689875064563744782) (lf 3309923) (lf 3309923)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309929) (lf 127552879132686) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 100059182333968) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 8265042159511796252716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1144046262788374702) (lf 1130538755527983112) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9740205138888510980100) (lf 89620801191966) (lf 9002902903167637831702) (lf 9740205138888510980100)) (node (lf 7986405399) (lf 14362001424) (lf 7986405399) (lf 7986405399)) (node (lf 794697) (lf 9298122879135705120814) (lf 794697) (lf 794697)) (node (lf 136905775538359) (lf 16845668388) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 172051) (lf 1116987276527599660) (lf 108864805060676) (lf 172051)) (node (lf 1024061) (lf 105563719991326) (lf 1024061) (lf 1024061)) (node (lf 1925283) (lf 9371846809433940754486) (lf 1925283) (lf 1925283)) (node (lf 1148555359906676926) (lf 8559919828922833928200) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88255274414891845003001860) (lf 13690830915) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 963870381587218472) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063176) (lf 117661435084876) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277107) (lf 7305586270103599759372) (lf 3277107) (lf 3277107)))) (node (node (node (lf 872488965) (lf 3252619) (lf 8707601874500905631764) (lf 872488965)) (node (lf 16040452239) (lf 11543085072) (lf 16040452239) (lf 16040452239)) (node (lf 12396716473473078755400) (lf 8265105209906579554348) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16175194321) (lf 1130538755796418572) (lf 16175194321) (lf 16175194321))) (node (node (lf 13624500363) (lf 1008913529518686238) (lf 8560036937906308562980) (lf 13624500363)) (node (lf 1107989974220062870) (lf 819741997224230942) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826971) (lf 7527136372163099492404) (lf 1826971) (lf 1826971)) (node (lf 9150697582724241866934) (lf 1044942876092203076) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10671546503) (lf 1135014320159031342) (lf 9002947965552190685254) (lf 10671546503)) (node (lf 4228243487) (lf 123155906297886) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 9298167919530025418806) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 8560027915313891016712) (lf 3227913) (lf 3227913))) (node (node (lf 127005875364007) (lf 16107044899) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259970569) (lf 1144024264971190312) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 123159664394326) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 9076545758776975998988) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 89620801110032) (lf 108861583835156) (lf 13221601413)) (node (lf 12282405043) (lf 12080021520) (lf 12282405043) (lf 12282405043)) (node (lf 14430134419) (lf 7527091332868290822190) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056519836713138) (lf 16845488142) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 112161729912970) (lf 109962102112296) (lf 8707908128071660404772) (lf 112161729912970)) (node (lf 499763) (lf 7895981169550786134046) (lf 499763) (lf 499763)) (node (lf 8523603999) (lf 9371864822732938641460) (lf 8523603999) (lf 8523603999)) (node (lf 136905708437736) (lf 1130538759688732742) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1269907) (lf 1135006073083625524) (lf 130855843250256) (lf 1269907)) (node (lf 1581247) (lf 9372026940224896368670) (lf 1581247) (lf 1581247)) (node (lf 7449927751) (lf 131954281152576) (lf 7449927751) (lf 7449927751)) (node (lf 3326231) (lf 8560181037701221892104) (lf 3326231) (lf 3326231))) (node (node (lf 57727112224777) (lf 1117010368419266646) (lf 57727112224777) (lf 57727112224777)) (node (lf 936859236700815496) (lf 1144031961552699432) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307900154029) (lf 9150593984532266614870) (lf 130307900154029) (lf 130307900154029)) (node (lf 3391821) (lf 127552744914956) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9597689991) (lf 1335312) (lf 9002749780780306956310) (lf 9597689991)) (node (lf 134702322573477) (lf 12885426192) (lf 134702322573477) (lf 134702322573477)) (node (lf 118211661586583) (lf 9298059828740921819182) (lf 118211661586583) (lf 118211661586583)) (node (lf 1117027414004498612) (lf 747682760361295894) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 9346855575561) (lf 878297596391964716) (lf 108862791794726) (lf 9346855575561)) (node (lf 1466523) (lf 7896017198347805163550) (lf 1466523) (lf 1466523)) (node (lf 876647) (lf 9372062981116543303732) (lf 876647) (lf 876647)) (node (lf 139104664527037) (lf 15838699628) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1843359) (lf 12885426211) (lf 1843359) (lf 1843359)) (node (lf 1026932878649893058) (lf 1135002771930857512) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 66528037642313) (lf 117661166649416) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309861) (lf 5534662810227242549260) (lf 3309861) (lf 3309861))) (node (node (lf 59926403915789) (lf 1144052856904466556) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 7527082324569524437036) (lf 44535388872717) (lf 44535388872717)) (node (lf 9298240007367613317292) (lf 1130481580922486792) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3539291) (lf 90169483231246) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 6051207677487115059220) (lf 1335429)) (node (lf 11142328850567594852390) (lf 327696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707854107422429315212) (lf 7896125292435443646508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856946281) (lf 698139315498287116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13490004101) (lf 810737553727979550) (lf 114359276273686) (lf 13490004101)) (node (lf 93696104730988573316399126) (lf 16912449552) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 778315) (lf 9298167915131978907694) (lf 778315) (lf 778315)) (node (lf 136905775440087) (lf 1130512369261789222) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 98966046916740) (lf 1144021519279570988) (lf 9076734940747651481668) (lf 98966046916740)) (node (lf 12685058221) (lf 7527172388865490616350) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 9150503894947532996662) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3219847) (lf 6124958618387998687240) (lf 3219847) (lf 3219847))) (node (node (lf 125906229436549) (lf 1080976071694614604) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729259987013) (lf 1135007169977434152) (lf 57729259987013) (lf 57729259987013)) (node (lf 1117024664621465800) (lf 138552156323916) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3211577) (lf 82472767504396) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 7231871355800711905300) (lf 1409392645)) (node (lf 12953444525) (lf 1144008871808172048) (lf 12953444525) (lf 12953444525)) (node (lf 123709085556937) (lf 9150593961442522431532) (lf 123709085556937) (lf 123709085556937)) (node (lf 16175145169) (lf 698139315632504846) (lf 16175145169) (lf 16175145169))) (node (node (lf 1140957189) (lf 1116982328389730334) (lf 7305793448880598712356) (lf 1140957189)) (node (lf 8120623157) (lf 10603528222) (lf 8120623157) (lf 8120623157)) (node (lf 2056395) (lf 9150449850652492824628) (lf 2056395) (lf 2056395)) (node (lf 8121147509) (lf 1130534361507938372) (lf 8121147509) (lf 8121147509))) (node (node (lf 14429642887) (lf 900818892459933748) (lf 9003056051943247773766) (lf 14429642887)) (node (lf 12953575599) (lf 139648580960286) (lf 12953575599) (lf 12953575599)) (node (lf 16443613413) (lf 9372080996614564446262) (lf 16443613413) (lf 16443613413)) (node (lf 3178765) (lf 7674593206973476683784) (lf 3178765) (lf 3178765))) (node (node (lf 1035927981531652258) (lf 16644333688) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028745) (lf 1117004865827602472) (lf 7047028745) (lf 7047028745)) (node (lf 68727060930661) (lf 139652339056726) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227973) (lf 8560172032700990390284) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7231862348606289805445) (lf 13086556176) (lf 8707908119275567382548) (lf 7231862348606289805445)) (node (lf 16308953267) (lf 1135006070465789968) (lf 16308953267) (lf 16308953267)) (node (lf 7852417045) (lf 8855256906177794457646) (lf 7852417045) (lf 7852417045)) (node (lf 68727597867061) (lf 1130494775867523092) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 17043571204107) (lf 1335336) (lf 8781713118765142343716) (lf 17043571204107)) (node (lf 417835) (lf 9371720695450234617886) (lf 417835) (lf 417835)) (node (lf 17114587351) (lf 136351522422836) (lf 17114587351) (lf 17114587351)) (node (lf 1040507) (lf 1044949473161969744) (lf 1040507) (lf 1040507))) (node (node (lf 19059408916) (lf 918834390481076278) (lf 9076897090125446414440) (lf 19059408916)) (node (lf 614467) (lf 900814488306286632) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 8855401031261475225664) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 8707800026287440527368) (lf 3473693) (lf 3473693))) (node (node (lf 90068884478223274941366282) (lf 1080987066810892384) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249731208) (lf 1144037459110920232) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104396091597) (lf 9298239994716249522262) (lf 139104396091597) (lf 139104396091597)) (node (lf 3211601) (lf 6051198666989325418510) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134610055) (lf 123156241842192) (lf 8560036930209727168534) (lf 10134610055)) (node (lf 134702322458773) (lf 918844280247222288) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804116066455) (lf 8265060175009817395246) (lf 135804116066455) (lf 135804116066455)) (node (lf 69827109511283) (lf 1130534358420930582) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1224988445433233416) (lf 864785697394393132) (lf 9003056034351061729318) (lf 1224988445433233416)) (node (lf 2056347) (lf 9297969747952281223198) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 8265006136212335362102) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548160517701820) (lf 1130538762373087342) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 319523) (lf 963875884313002048) (lf 319523) (lf 319523)) (node (lf 1026932878448541828) (lf 900818886352863272) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751488355205487820840) (lf 138551887888456) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309863) (lf 8559928838321111941132) (lf 3309863) (lf 3309863))) (node (node (lf 11068532865973856010252) (lf 810734797835190288) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 12249124497688531386380) (lf 7084369473998944649260) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 69826572574767) (lf 747682759421771784) (lf 69826572574767) (lf 69826572574767)) (node (lf 3473761) (lf 91268994875406) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 7674521155976508391444) (lf 1335431)) (node (lf 11745452199) (lf 138546786926608) (lf 11745452199) (lf 11745452199)) (node (lf 44535388905489) (lf 9298077842039919706156) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488510992464) (lf 1130511268005314572) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2885787659) (lf 864780749256523806) (lf 127553416003606) (lf 2885787659)) (node (lf 105015642742935) (lf 1117024657037197328) (lf 105015642742935) (lf 105015642742935)) (node (lf 1827037) (lf 9372080992216517935150) (lf 1827037) (lf 1827037)) (node (lf 140204310421687) (lf 1071947981182058534) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 47830836371463) (lf 11678277678) (lf 127556503011396) (lf 47830836371463)) (node (lf 1564735) (lf 9298059819944828796958) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 136351656640566) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 78074452492296) (lf 3326211) (lf 3326211))) (node (node (lf 1026919682161262724) (lf 1144026466477916236) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028807) (lf 1008911876090232872) (lf 7047028807) (lf 7047028807)) (node (lf 7315742763) (lf 9150548943038434689100) (lf 7315742763) (lf 7315742763)) (node (lf 3473723) (lf 8707601870102859120652) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 8707610881700160389140) (lf 4630683653)) (node (lf 12886327468) (lf 11677319184) (lf 12886327468) (lf 12886327468)) (node (lf 123159329734856) (lf 9298239971626505338924) (lf 123159329734856) (lf 123159329734856)) (node (lf 7852679251) (lf 1130511268139532302) (lf 7852679251) (lf 7852679251))) (node (node (lf 3020005381) (lf 1144021518340046878) (lf 107763145932836) (lf 3020005381)) (node (lf 4362510377) (lf 1116979577059868702) (lf 4362510377) (lf 4362510377)) (node (lf 16980386013) (lf 109963242962996) (lf 16980386013) (lf 16980386013)) (node (lf 8121131113) (lf 13154345028) (lf 8121131113) (lf 8121131113))) (node (node (lf 118209782210711) (lf 12080930868) (lf 130855172161606) (lf 118209782210711)) (node (lf 12819292319) (lf 9298122870339612098590) (lf 12819292319) (lf 12819292319)) (node (lf 16443547813) (lf 8855337980866691924032) (lf 16443547813) (lf 16443547813)) (node (lf 3375377) (lf 91268592222216) (lf 3375377) (lf 3375377))) (node (node (lf 2751782949) (lf 16912449603) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035271) (lf 16107044904) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792429645) (lf 139653010145376) (lf 68726792429645) (lf 68726792429645)) (node (lf 3211591) (lf 8781541968785162420236) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 107214061027344) (lf 129752305074196) (lf 2617319431)) (node (lf 3557187605) (lf 918834384642424848) (lf 3557187605) (lf 3557187605)) (node (lf 1531287650483863572) (lf 9298023799943902789678) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 136905641320629) (lf 1130531059751780372) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 96217938911371) (lf 123156241842216) (lf 7674728331454972461094) (lf 96217938911371)) (node (lf 1548459) (lf 7895990176750040891422) (lf 1548459) (lf 1548459)) (node (lf 6510338129) (lf 8855401024664405458996) (lf 6510338129) (lf 6510338129)) (node (lf 2056435) (lf 1130534363923857512) (lf 2056435) (lf 2056435))) (node (node (lf 1288063580368977934) (lf 963877534855512118) (lf 135255768875116) (lf 1288063580368977934)) (node (lf 1663171) (lf 1116987273641295912) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 9298276011418640646208) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 9003056017858387312648) (lf 3408159) (lf 3408159))) (node (node (lf 11745452171) (lf 1144037463741677664) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 6715398563727063498796) (lf 15772262603) (lf 15772262603)) (node (lf 139104127590573) (lf 9372026976508780085344) (lf 139104127590573) (lf 139104127590573)) (node (lf 3178841) (lf 82472901722126) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13355901063) (lf 131954482479120) (lf 8560172038198548529174) (lf 13355901063)) (node (lf 1098977826827436180) (lf 1135017065582231568) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1108003719927611542) (lf 123156980039726) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 69826975260759) (lf 747687708499165220) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1543675923) (lf 918841537910636588) (lf 130853024677926) (lf 1543675923)) (node (lf 4362575917) (lf 100066161770526) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 9371810780636921724982) (lf 1876163) (lf 1876163)) (node (lf 14093884496544902529086) (lf 16846323828) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1368227) (lf 918844288233209928) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 1080962874132037672) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751488355205353373736) (lf 9371909869724328706120) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3391789) (lf 7674512144379207122956) (lf 3391789) (lf 3391789))) (node (node (lf 12684992677) (lf 918821190502694928) (lf 12684992677) (lf 12684992677)) (node (lf 130305886871749) (lf 7527136367765052981292) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203907735783) (lf 891797947497889800) (lf 140203907735783) (lf 140203907735783)) (node (lf 3162467) (lf 107761669537806) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 6125057704176870785044) (lf 1597579)) (node (lf 11745419407) (lf 819749693805658128) (lf 11745419407) (lf 11745419407)) (node (lf 62128917192777) (lf 131952938975276) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 1130533258238197772) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 13087522846) (lf 134150485868566) (lf 11476770955)) (node (lf 855784546461073558) (lf 1144050653250650128) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810587) (lf 8264961099116549947444) (lf 1810587) (lf 1810587)) (node (lf 140204310192311) (lf 891820488761327684) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10256777044239291965446) (lf 1008901984982138926) (lf 134153572876356) (lf 10256777044239291965446)) (node (lf 8523358271) (lf 8265060166213724373022) (lf 8523358271) (lf 8523358271)) (node (lf 7315693605) (lf 9150548930943806783542) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 8559964864919107715080) (lf 3547567) (lf 3547567))) (node (node (lf 88859811084653856798556166) (lf 14362894422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 13422362664) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943819) (lf 9371954907919625748556) (lf 16040943819) (lf 16040943819)) (node (lf 3375425) (lf 90169349013516) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 8560172037099036901396) (lf 11074084997)) (node (lf 16107700396) (lf 819754091852234768) (lf 16107700396) (lf 16107700396)) (node (lf 1080987069898653896) (lf 7379508373079091216430) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16443662547) (lf 1071941932995690510) (lf 16443662547) (lf 16443662547))) (node (node (lf 112711552835717) (lf 107214061027368) (lf 9002902910864219226148) (lf 112711552835717)) (node (lf 1405189058061565992) (lf 6641602572536254922782) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 8523620447) (lf 9298059832039456702516) (lf 8523620447) (lf 8523620447)) (node (lf 136905775554793) (lf 1130531063107223622) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1237129) (lf 1008905283517022260) (lf 8707908152260916215888) (lf 1237129)) (node (lf 17114325151) (lf 9298167906335885885470) (lf 17114325151) (lf 17114325151)) (node (lf 7986815079) (lf 112163071557696) (lf 7986815079) (lf 7986815079)) (node (lf 3162391) (lf 8707745983091911983112) (lf 3162391) (lf 3162391))) (node (node (lf 7046766631) (lf 17047249022) (lf 7046766631) (lf 7046766631)) (node (lf 114912455598217) (lf 1008923970718318632) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507057873101) (lf 138555109113976) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342663) (lf 9076734909961325903884) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4764852231) (lf 105564055535632) (lf 7305649325995941199894) (lf 4764852231)) (node (lf 7852171301) (lf 1135007169977434128) (lf 7852171301) (lf 7852171301)) (node (lf 7986667543) (lf 7896107279136445759534) (lf 7986667543) (lf 7986667543)) (node (lf 136905641205941) (lf 1130537656821645332) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 95667109314694) (lf 138549404860456) (lf 9002893904764476096550) (lf 95667109314694)) (node (lf 1564843) (lf 9371729702649489375262) (lf 1564843) (lf 1564843)) (node (lf 123709958095056) (lf 9150593965840568942644) (lf 123709958095056) (lf 123709958095056)) (node (lf 14020088513050675347516) (lf 16846225512) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10671546511) (lf 1116992774085738550) (lf 10671546511) (lf 10671546511)) (node (lf 6778626117) (lf 11677319208) (lf 6778626117) (lf 6778626117)) (node (lf 16577781959) (lf 8265060189303468556360) (lf 16577781959) (lf 16577781959)) (node (lf 3522847) (lf 129751499767816) (lf 3522847) (lf 3522847))) (node (node (lf 1417261) (lf 1135043456478969976) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 8855220876281263800364) (lf 1679437) (lf 1679437)) (node (lf 9298240007368016167084) (lf 9372081032898448162936) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3342681) (lf 8560027918612425900046) (lf 3342681) (lf 3342681)))) (node (node (node (lf 22541129293831) (lf 138549404860432) (lf 107762206408726) (lf 22541129293831)) (node (lf 3691405351) (lf 1080976068271767568) (lf 3691405351) (lf 3691405351)) (node (lf 712777) (lf 139649654702126) (lf 712777) (lf 712777)) (node (lf 113039213253971786519593046) (lf 1044925283906158628) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 14161207443) (lf 1008900885470511148) (lf 8560181070686570725444) (lf 14161207443)) (node (lf 499765) (lf 9150404802561591132190) (lf 499765) (lf 499765)) (node (lf 1892547) (lf 8265042165009354391606) (lf 1892547) (lf 1892547)) (node (lf 140204310388959) (lf 5460866824533992112136) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 29140078370853) (lf 963880284506996808) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007083520135) (lf 864791188308672552) (lf 127007083520135) (lf 127007083520135)) (node (lf 136905372803301) (lf 9372026963314640552008) (lf 136905372803301) (lf 136905372803301)) (node (lf 3359023) (lf 9076464693983683182604) (lf 3359023) (lf 3359023))) (node (node (lf 15906349229) (lf 1134993975837704208) (lf 15906349229) (lf 15906349229)) (node (lf 130306155323533) (lf 9298023798844391161900) (lf 130306155323533) (lf 130306155323533)) (node (lf 140203773452463) (lf 1130531058946473992) (lf 140203773452463) (lf 140203773452463)) (node (lf 3178857) (lf 8560226076996030562318) (lf 3178857) (lf 3178857)))))) (node (node (node (node (node (lf 1106053) (lf 3342697) (lf 129751902421006) (lf 1106053)) (node (lf 25841409253391) (lf 105557411561488) (lf 25841409253391) (lf 25841409253391)) (node (lf 8117504253868195217548) (lf 9298059827641410191404) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1144046262788341934) (lf 10402988040) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 79791760605864921497911300) (lf 107212987236382) (lf 108861718052886) (lf 79791760605864921497911300)) (node (lf 30239992635415) (lf 15033171984) (lf 30239992635415) (lf 30239992635415)) (node (lf 991329) (lf 9371909855430677545006) (lf 991329) (lf 991329)) (node (lf 140204444672231) (lf 882796796832153638) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 434197) (lf 1135001675037114412) (lf 8560226106682844512324) (lf 434197)) (node (lf 12953559221) (lf 9150449838557864919070) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 112162400469046) (lf 1990851) (lf 1990851)) (node (lf 9408965512754617893054) (lf 9076428662987640897544) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274414894044026257412) (lf 13691805772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1035945575395639430) (lf 1008906378532012072) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1117024664621465828) (lf 123158993305676) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3424565) (lf 7674521151578461880332) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3277175) (lf 9002749779680795328532) (lf 1409359877)) (node (lf 96218744414351) (lf 1008900880973791248) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396644407632368042000) (lf 8855401020266358947884) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132507057856721) (lf 10403020812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7453250302387237781643) (lf 1080953531370700830) (lf 8707610890496253411364) (lf 7453250302387237781643)) (node (lf 9076653868811560468630) (lf 864777994169024542) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728715) (lf 105565196386356) (lf 1728715) (lf 1728715)) (node (lf 9372058511608756486326) (lf 1130531062973005892) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 12282224791) (lf 1144009973803499566) (lf 9076734941847163109446) (lf 12282224791)) (node (lf 8523341871) (lf 131951999451166) (lf 8523341871) (lf 8523341871)) (node (lf 16443580645) (lf 9371954895824997842998) (lf 16443580645) (lf 16443580645)) (node (lf 3260681) (lf 8707601867903835865096) (lf 3260681) (lf 3260681))) (node (node (lf 127005338427527) (lf 16107462768) (lf 127005338427527) (lf 127005338427527)) (node (lf 7047094345) (lf 13690830888) (lf 7047094345) (lf 7047094345)) (node (lf 68727060930667) (lf 131955757547606) (lf 68727060930667) (lf 68727060930667)) (node (lf 3547567) (lf 91268860657676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 86865915133968) (lf 8707800032884510294036) (lf 11074183301)) (node (lf 12148170899) (lf 1008905279020367888) (lf 12148170899) (lf 12148170899)) (node (lf 1089988771729391762) (lf 100067235512366) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 698140415546802196) (lf 2007157) (lf 2007157))) (node (node (lf 918828891447050372) (lf 109964249595944) (lf 9003056033251550101540) (lf 918828891447050372)) (node (lf 499755) (lf 8264916051025648255006) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 117659824472116) (lf 15101321431) (lf 15101321431)) (node (lf 16712122600) (lf 13288824902) (lf 16712122600) (lf 16712122600))) (node (node (lf 1269899) (lf 1144013272338382900) (lf 134154378182736) (lf 1269899)) (node (lf 1581245) (lf 9298275992726942973982) (lf 1581245) (lf 1581245)) (node (lf 7449927719) (lf 136352327729216) (lf 7449927719) (lf 7449927719)) (node (lf 3375389) (lf 9076689871766028861448) (lf 3375389) (lf 3375389))) (node (node (lf 7046766601) (lf 1135024764781297750) (lf 7046766601) (lf 7046766601)) (node (lf 8560226109437932765320) (lf 1080987063388209192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104396091621) (lf 9298167937122211463254) (lf 139104396091621) (lf 139104396091621)) (node (lf 3457357) (lf 129751768203276) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10134560903) (lf 548880) (lf 9076536757075279380502) (lf 10134560903)) (node (lf 134702322573461) (lf 1116998268757737488) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164759) (lf 9371846805035894243374) (lf 135804116164759) (lf 135804116164759)) (node (lf 1135041812513980596) (lf 882790749182656534) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 44531361898509) (lf 810742501865848876) (lf 8560226090190170095654) (lf 44531361898509)) (node (lf 2056371) (lf 8264952079822667284510) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 9372080995515052818484) (lf 843843) (lf 843843)) (node (lf 1139548161054703836) (lf 16846258284) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843393) (lf 12886237248) (lf 1843393) (lf 1843393)) (node (lf 918844288368394372) (lf 1144009971319816232) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642281) (lf 123158724870216) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 6051171644292049518604) (lf 3162407) (lf 3162407))) (node (node (lf 11068316684945203691532) (lf 86864103194640) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 59928820162573) (lf 98967589650476) (lf 59928820162573) (lf 59928820162573)) (node (lf 1957999) (lf 698139315229851656) (lf 1957999) (lf 1957999)) (node (lf 3318163) (lf 7231871352502177021966) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 6124994653782087483412) (lf 1597573)) (node (lf 11142328842320922066958) (lf 123151745089552) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8707854109071898083468) (lf 8265060173910305767468) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129856946257) (lf 1130484879725854732) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 109960357789828) (lf 810734798842003486) (lf 8707908120375079010326) (lf 109960357789828)) (node (lf 100617327796375) (lf 17046683664) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007711) (lf 9371954891426951331886) (lf 1007711) (lf 1007711)) (node (lf 136905775440055) (lf 1044926383417786406) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1237015) (lf 810743594935025710) (lf 114362363281476) (lf 1237015)) (node (lf 16980091061) (lf 109961766567966) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 117659958689846) (lf 1876069) (lf 1876069)) (node (lf 3227907) (lf 7674485120582419595272) (lf 3227907) (lf 3227907))) (node (node (lf 810742502000967812) (lf 1080976073842098252) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 40136939708425) (lf 1144014369366392872) (lf 40136939708425) (lf 40136939708425)) (node (lf 1117024664621449416) (lf 139651667968076) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3277113) (lf 6125057699778824273932) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 7305658332095684329492) (lf 2483134469)) (node (lf 16174669997) (lf 819750793317302288) (lf 16174669997) (lf 16174669997)) (node (lf 132505178579145) (lf 9298167914032467279916) (lf 132505178579145) (lf 132505178579145)) (node (lf 1085498367919587536) (lf 738675560569667598) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3020038157) (lf 1134996726899245086) (lf 8560172045895129923620) (lf 3020038157)) (node (lf 4362526761) (lf 963857187447570462) (lf 4362526761) (lf 4362526761)) (node (lf 1663131) (lf 9298023803242437673012) (lf 1663131) (lf 1663131)) (node (lf 8121147497) (lf 1130537660042870852) (lf 8121147497) (lf 8121147497))) (node (node (lf 14429905047) (lf 900818886352986164) (lf 9076843028238220197958) (lf 14429905047)) (node (lf 12953575583) (lf 8265105202209998159902) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 7527172407557188288576) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 8560036922513145774088) (lf 3244301) (lf 3244301))) (node (node (lf 1035923583015338118) (lf 16643981379) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912455614661) (lf 1144026463994478632) (lf 114912455614661) (lf 114912455614661)) (node (lf 68727060930637) (lf 131956428636256) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293509) (lf 107761535320076) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 94568939094032) (lf 9003056024455457079316) (lf 1105927)) (node (lf 8929043885775664726162) (lf 1144013269854748688) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 958533) (lf 9371765740242601426990) (lf 958533) (lf 958533)) (node (lf 8121131061) (lf 1130511268542185492) (lf 8121131061) (lf 8121131061))) (node (node (lf 17043571204103) (lf 548904) (lf 9003074047650059616292) (lf 17043571204103)) (node (lf 11585104751533025017898) (lf 7379481342685233922078) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 14967038111) (lf 138550545711156) (lf 14967038111) (lf 14967038111)) (node (lf 1007731) (lf 13959651408) (lf 1007731) (lf 1007731))) (node (node (lf 19059408908) (lf 12215148598) (lf 134155988795496) (lf 19059408908)) (node (lf 680003) (lf 918828887084204072) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 9150548936441364922432) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 9076734907762302648328) (lf 3490077) (lf 3490077))) (node (node (lf 11745468587) (lf 1080987068958376032) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 1135039055815114792) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 9372026971011221946454) (lf 139104396091565) (lf 139104396091565)) (node (lf 3244369) (lf 6051207674188580175886) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 123158389325840) (lf 91269531746326) (lf 11208351879)) (node (lf 846776247694688404) (lf 13422362640) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1108007568553951430) (lf 8855355985369596788782) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69827109511255) (lf 1130537656955863062) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1225023080250851340) (lf 900814488306475052) (lf 9076843010646034153510) (lf 1225023080250851340)) (node (lf 9224227824150015983770) (lf 9371756724247253647390) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 8855301946572114755638) (lf 1892581) (lf 1892581)) (node (lf 9335178535360133824700) (lf 16846274670) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 352291) (lf 1008911880586788928) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 918833285130780712) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 139651399532616) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326247) (lf 78074720927756) (lf 3326247) (lf 3326247))) (node (node (lf 11611234469) (lf 819741997224149008) (lf 11611234469) (lf 11611234469)) (node (lf 12249124497688531337228) (lf 7896026213243641315372) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13503521126143666995246) (lf 1130494775062216712) (lf 13503521126143666995246) (lf 13503521126143666995246)) (node (lf 3490145) (lf 7305793436785970806798) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597575) (lf 3309935) (lf 8559964871516177481748) (lf 1597575)) (node (lf 11745452175) (lf 139646432772112) (lf 11745452175) (lf 11745452175)) (node (lf 62128917192781) (lf 9371864818334892130348) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792662171728) (lf 1130512367516958732) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5033271307) (lf 900806791725080606) (lf 129752439291926) (lf 5033271307)) (node (lf 135802505322663) (lf 1135039055815114768) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 7379517383576880857140) (lf 1810643) (lf 1810643)) (node (lf 135805995245751) (lf 1130534359494672422) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47832447049751) (lf 11677491246) (lf 9003074065242245660740) (lf 47832447049751)) (node (lf 4362592311) (lf 9371846796239801221150) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 138550679928886) (lf 7047258149) (lf 7047258149)) (node (lf 3416479) (lf 8707529810309797806088) (lf 3416479) (lf 3416479))) (node (node (lf 8412526040113556504708) (lf 14362001443) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528713) (lf 1080969471201902632) (lf 4899528713) (lf 4899528713)) (node (lf 7449960523) (lf 9371909871923351961676) (lf 7449960523) (lf 7449960523)) (node (lf 3506491) (lf 8781388846397831544844) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3506557) (lf 91269397528596) (lf 4630814725)) (node (lf 16107552940) (lf 1080959575597105168) (lf 16107552940) (lf 16107552940)) (node (lf 131955422757064) (lf 9372026947921477763116) (lf 131955422757064) (lf 131955422757064)) (node (lf 7718199347) (lf 936833944174329870) (lf 7718199347) (lf 7718199347))) (node (node (lf 5167751181) (lf 94568939094056) (lf 8560181053094384680996) (lf 5167751181)) (node (lf 8120705077) (lf 1134993975837786142) (lf 8120705077) (lf 8120705077)) (node (lf 16980353229) (lf 7896107282434980642868) (lf 16980353229) (lf 16980353229)) (node (lf 8121131113) (lf 16845930564) (lf 8121131113) (lf 8121131113))) (node (node (lf 7896026205551422750854) (lf 13087703092) (lf 9076897071433748742214) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 9371909846634584522782) (lf 17114325175) (lf 17114325175)) (node (lf 15369543845) (lf 9150485886046581620800) (lf 15369543845) (lf 15369543845)) (node (lf 3408145) (lf 7305793433487435923464) (lf 3408145) (lf 3408145))) (node (node (lf 22542605918217) (lf 16913031292) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 16643981352) (lf 114912455614601) (lf 114912455614601)) (node (lf 68726792233005) (lf 136355548954736) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227975) (lf 9002902897670079692812) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 98966985670672) (lf 134150351650836) (lf 4764803079)) (node (lf 7852171315) (lf 12214255632) (lf 7852171315) (lf 7852171315)) (node (lf 1761367) (lf 9371810776238875213870) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 1130533258775068692) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96217938911367) (lf 123158389325864) (lf 8560172046994641551398) (lf 96217938911367)) (node (lf 1548443) (lf 8264925058224903012382) (lf 1548443) (lf 1548443)) (node (lf 193520556818512) (lf 9298122882434240004148) (lf 193520556818512) (lf 193520556818512)) (node (lf 2056427) (lf 1130537662458789992) (lf 2056427) (lf 2056427))) (node (node (lf 1288081172555022350) (lf 1008906383028650038) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 1728707) (lf 1135001672419213352) (lf 1728707) (lf 1728707)) (node (lf 16577847527) (lf 9372062987713613070400) (lf 16577847527) (lf 16577847527)) (node (lf 3440927) (lf 9076842994153359736840) (lf 3440927) (lf 3440927))) (node (node (lf 15772016811) (lf 1117024659922944112) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 95669054717996) (lf 13758980235) (lf 13758980235)) (node (lf 130307497500845) (lf 9298276029010826690656) (lf 130307497500845) (lf 130307497500845)) (node (lf 3211609) (lf 6125057700878335901710) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13356032135) (lf 136350381572112) (lf 8707745990788493377558) (lf 13356032135)) (node (lf 9002857884217955877012) (lf 1144024264971190288) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553853078) (lf 131953073193006) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 69826975260727) (lf 882795697320525860) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12013707411) (lf 11544059948) (lf 134151559610406) (lf 12013707411)) (node (lf 532541) (lf 7896026205547059920926) (lf 532541) (lf 532541)) (node (lf 1876131) (lf 7527172402059630149686) (lf 1876131) (lf 1876131)) (node (lf 14093884496544902398014) (lf 16510050422) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1400995) (lf 13422362691) (lf 1400995) (lf 1400995)) (node (lf 12027736550504384708614) (lf 1116991671687872552) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803303) (lf 9298167929425630068808) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457325) (lf 8559955859918876213260) (lf 3457325) (lf 3457325))) (node (node (lf 11611185293) (lf 10603446288) (lf 11611185293) (lf 11611185293)) (node (lf 112713566560397) (lf 105564659515436) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507192058031) (lf 1130512367248523272) (lf 132507192058031) (lf 132507192058031)) (node (lf 3195235) (lf 7674737325460087685134) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1335443) (lf 3539313) (lf 7231862348601457147924) (lf 1335443)) (node (lf 16040452263) (lf 864785690750451728) (lf 16040452263) (lf 16040452263)) (node (lf 53331750363153) (lf 136350985551916) (lf 53331750363153) (lf 53331750363153)) (node (lf 16175194349) (lf 1071941932861472780) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624254603) (lf 963857187447791646) (lf 135249997512726) (lf 13624254603)) (node (lf 1107989974220161190) (lf 1144052852273938448) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827027) (lf 8855256909476329340980) (lf 1827027) (lf 1827027)) (node (lf 135805189939383) (lf 1130512371275055172) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10671546515) (lf 1008901980485607470) (lf 135253084520516) (lf 10671546515)) (node (lf 4228309039) (lf 9298077834343338311710) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 9371909859828724056118) (lf 7852564549) (lf 7852564549)) (node (lf 3383707) (lf 8707538817509052563464) (lf 3383707) (lf 3383707))) (node (node (lf 88859811120682653817520134) (lf 15033720928) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 963880277192015912) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943787) (lf 9372026965513663807564) (lf 16040943787) (lf 16040943787)) (node (lf 3408193) (lf 7231871351402665394188) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 8707745989688981749780) (lf 13221568645)) (node (lf 1466419) (lf 864790088797028368) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 98967723868206) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1130534357884059662) (lf 16443662515) (lf 16443662515))) (node (node (lf 94567463469188) (lf 98966985670696) (lf 9076689887159191650340) (lf 94567463469188)) (node (lf 1405189058732671016) (lf 7084324430306089467934) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 6510338079) (lf 9371846808334429126708) (lf 6510338079) (lf 6510338079)) (node (lf 136905708437736) (lf 1130533262130511942) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1220745) (lf 1008913530995081268) (lf 9003056057440805912656) (lf 1220745)) (node (lf 9371810785588483047582) (lf 9371954882630858309662) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7047274567) (lf 7896125303430559924288) (lf 7047274567) (lf 7047274567)) (node (lf 3211543) (lf 9076680864566774104072) (lf 3211543) (lf 3211543))) (node (node (lf 57727112241161) (lf 1008923977362178134) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1080981565829988392) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057873069) (lf 139654620758136) (lf 132507057873069) (lf 132507057873069)) (node (lf 3244363) (lf 114358605185036) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2617434119) (lf 109955995164688) (lf 8560027923010472411158) (lf 2617434119)) (node (lf 7852171285) (lf 1144014369366392848) (lf 7852171285) (lf 7852171285)) (node (lf 65426781003799) (lf 8265042160611307880494) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664461493) (lf 10403086356) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95668115988618) (lf 138551552344104) (lf 107763280150566) (lf 95668115988618)) (node (lf 1564827) (lf 7379508364282998194206) (lf 1564827) (lf 1564827)) (node (lf 843877) (lf 9298167918430513791028) (lf 843877) (lf 843877)) (node (lf 1711436586065756220) (lf 1130534364192292972) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 12819095695) (lf 1135007172595253302) (lf 12819095695) (lf 12819095695)) (node (lf 97926681079912863791333380) (lf 963865983540641832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781927) (lf 8855355999663247949896) (lf 16577781927) (lf 16577781927)) (node (lf 3178789) (lf 130851011411976) (lf 3178789) (lf 3178789))) (node (node (lf 24741897609229) (lf 1135043458626453624) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162635) (lf 9297942734051098345516) (lf 59928820162635) (lf 59928820162635)) (node (lf 8855504637150434525356) (lf 698134917183275016) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359067) (lf 8781388847497343172622) (lf 3359067) (lf 3359067)))) (node (node (node (lf 22541129293829) (lf 138546787147792) (lf 7674737329858134196246) (lf 22541129293829)) (node (lf 4228309015) (lf 1117004865827602448) (lf 4228309015) (lf 4228309015)) (node (lf 991319) (lf 8265105211006091182126) (lf 991319) (lf 991319)) (node (lf 113038991888536552793096246) (lf 1071946881670430756) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 14161436819) (lf 1008913530458210348) (lf 8707755023276515573828) (lf 14161436819)) (node (lf 8389107765) (lf 9297978755151535980574) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 8855337975369133785142) (lf 1892515) (lf 1892515)) (node (lf 1148555360443678942) (lf 5534653800828964536328) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88253503491431971867082756) (lf 1135017065582231619) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575462789314) (lf 900819985864507432) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 132506789388489) (lf 9298276015816687157320) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408175) (lf 81373255860236) (lf 3408175) (lf 3408175))) (node (node (lf 15906218125) (lf 1144001175226662928) (lf 15906218125) (lf 15906218125)) (node (lf 130306960629957) (lf 7527172396562072010796) (lf 130306960629957) (lf 130306960629957)) (node (lf 1144046262788374758) (lf 1130533257969762312) (lf 1144046262788374758) (lf 1144046262788374758)) (node (lf 3211625) (lf 9076734911060837531662) (lf 3211625) (lf 3211625)))))))
set_option maxRecDepth 524288 in
private def p31533 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1e22e867ea58b0a040cf52b986a2011495c524982da4922961c5910b714b0607a811aa57f057406d52bd843a47c295dc4fd09fe0082946d28d0f754abe29292aea573100c1b4440188020fdc258446388c612c295bc54506e54ad602080c0a5671a0428652b180ae1522957c6290b0d4ab6148829705dd20a61d885888fef1e6c41446e5905e1fdc27641f38bb6177c37281f2904720b441152ab8aa60ec4954c5290b1507c604d80dc813b010404e81f1017d4a9e00c80c6a54b14942c352a382da0154924c54b24914a862cc8602a53f18742a78602a3a718748e9529da3221d523d5c1d705dd1c8e39187aaa53705b42a5828b033d4a660b6854d033d4a5e3dd928d033915261a5854908b20dd294ac21f23e14a4e0248140900f201c3b7527b8a820a0435d927b246e4a22948c1fb03e20bba947d1b90f694a363f3876ca517128420252898a2215c223bc6a30bf6143223ac475093e11da8e8c07723a14a1e31d85330a19460e1a89182a50b010492848078f36201c2b6528386960dd408c92818e821ee2933d26700ae49fe40280890e531f9c39442a58aba01ac1c242a385460b6c152522182d6488293ec6610492179293dc16d24ed1cce4128732a4f305b40dd819d247a022293bc54100be067a1bfc35306fd49d60b680f50502067c08d92738ed61d0640a874084f301c41c1427584f20b4c13a52718d9a12f419486f724df45c40ac51b780ee46da936c129099e11ca334c49b092a0cdc38146638d1647fa2f2c66909e6198a2f0c5e509e21782935c2d905a21c12934c42d0966103a3bbc81d0eed1dee3d3877aa4cf14fc2b8526583960842931c3330539498635d9260a0071aec35c9002a4c31ae489f525f8846106c6c3525d8f36201a7e0c6bb0d723f02061c09b0185496e31d8664a4b305d40d9c55f0365495e06e81d10136080a92ac35109660db2929c8430f330b3c3d387988f1320ac3c4525181360302927c1470181493604d80daa49705dc0e88020a467015c91952498506067a923c0150a1949162a6837386960dca921c34b00c60dd2920c24505dd48fe0ba855b0a1948f63038720a4770b5c25852398c9e192c52647618ec21c8e4178722a46f181c3fe5235a4561f2a919c34b06e6021c3d9c7b3105a1c82918c42314191f4641587d0a3031b2c8c0522f8a1a1b5432084b0a45b153c2c3435f86920d7a915c82d0f6548a624e84af080d489e1418b7e830705ac0c146dd8d961b72911c6d5244548961a48515073a0d7a0f9c1f305dd488e31e84b0a443096c28b803303091e2e28a83a10ae11d9e15e8767105a1e2a90fc129099e0582064c4d1067a1c12062c0c50012032290ec41901dd486e36984cd0d3a1c0a8f4c31923d1486626b83430fde1fc43d146ed8da60cc426487030aae0c2c25a86ed0b32483290bc4c9242548562d79180a4271b4c1988704a423114c0a6520f896e1bb2906c6d10dd61bb431d852d0a191c3602483668e170014386870aa41716741ed438780ea0e1a904c6d30d021c0c24f8644a40f135c37c920590761fa21c3c35308da15741c3520386761c1a900c52906c947fe19b8700a3fb15848fdc175035d47e631683b50b1947de136810ca3eb134c0b451f38abe1b1a070c15d01c147c60ba8555035d038610e80e0a3df006406d51ed849a0bba0abc71f02ad47ae122829ea3d30be41a1478da3be1e320d8c17503611c1e36987068f1f20543c751e786a205cc0258020a3cb08c40b451e38a5e0ffc1b64811905a204271fc30702d138f671f8e3d0961478629b804b06d11ebe3f387ae835705d40d551df905e1d828eec3b523b7154c8ea51d9828e029a10dc21b042a0bba8ebc8030fb320543ec438186a60e028eac353070547461a991d0a39b006409b4753a39a1d4a38fc71f0ea51b6e36586daa3a716642ff51d18ac20e0a8e7c55f0361473641e87e8a39715748e4c353070d46c68d884d6a38f0d4c2b08386a38b05d42b081b2a38712cc21684068e5f2094397480b904a202a8e0c63b0cc146fe2598406a37b12d418791bb8da21bb28dcc82f0f5546de2b081b0a36b202c41287aca36746443f54775906a1dd238fc71f0fd2135a8d8c8330fd546be25b840c8e93169430d47178e2e1d240a647018da61c028d6c7ab105e1ffa8d5c143028e036a8d4c31d064e31428d3c5510b09163e27786a28b1b1634277858ea34b13ec28085fea34713bc27885fe90371c6c41b47198e32206a8c5c3012315468641d8830a33f0a9c8cec2e30455466e0bb817905dd46661eb84b0a32f1b4418885d90ddd1b7e36586dea32b1c6439c80eea3271e7c8c8c8350e91463e1aa83570961463605e8189040545fe8bf861aa31716c43705189848a461e0e7830d05dd4616419879ea30714cc1b547a58ebe181e41687668c0b181427c860681bf037c00880e08e3b1c743d24781903a1e023bec83d0ef9460630b86e122ff2064419c835106545f603280daa2f70c6c1a1917982b645de3ce9175907a1d4a8b9c15b22e321043adc7f10eb520ee41e883a8feb13b43fe882d0fe945be1a1916d907620f43ce516b897e2ca28b4c31922cf0bdc8b2c343015e1e8c0a7871b8e361d3a8b1c0af029e4586077915f8e9220d439b515da2ba304c0588a28a2bb02bc05b8a7ea2b70bdc0a65159863605628abc3d50809) (ReplayFast.packedGroup 6 0x9fe399870e812f025c13f844b9fb204fc2288fcc84ff430c04b827f027a112c965813f105e4c0c8568451204120be9788f808897430c04b827f027a112c99247fb80d220f22bac45b08ba42fa2b9c7c30f59112e861809704fe04f403582a5070a04fc151857300b215d43fd80e71f223e6c2258f8e8aeb4324852828b0ae91fee3fd90a1105b114480e47fb8502294a2b9d05f20b6419c82c851500b61fea225c5150ff509fe41a806b105a4a0a04bc13d0ae63f3c7b3882f2186025c7ee92cb26063f6a04bcfcf1c6200fc9988fdb0696018422d853f12f60dd43da87b90e821f647f084d5027e3f3407a802d25820464385827f012e056c225875d09253f8624586b51fc14cc67e7806b054a0e147f18fd7051611741518cfa8aeb117467d4573a17a20bc09e93252185137e2ba84df0ae54c966b2932525e24cbe22d8f80a64b3e4c978c0e714dd4b6e0de828108b649ca85ec06b070120be861882f217a4b2c1c88fdaa59701ac41650bda5e201ac417813d21864c94073813f217a4b6c2a886bd25954c961c88f92a5b74b6c1c890bf08ba2a12986c6a50d420cd4983c4d102c142f613a83911f26408485e80e704be291296dc39120b920be86192db00d620ba977c3d723b14b8673c8e7b0961467e199919ea5b7430c1c0882ea52f0f941af528d8a4a18742c45287a35a499a941c3a7073642ba93dd2b9217149e629f8372a4cf14542b75217a48a4a3494c521587ca48928c5c6c90c761b1a7f0c36b0a663f828b1c27b0d4d20f610f855b23f520d61cd8391215920be1d38391216d0e162b08384905b154c1c240a7828e029a0f9c52d03e520ae8c7930688ef155c23b482780c24a0a412c05524f120861cc9266903b1b2c90a48158602458a3fdc54126191fe62a292968fe3015497747ef80c64b6a3f3c1bd24f51f961a893248fc7153c41747e186a24a1a3efc06325c11bb63769216830305ac0c0418782d6061a0bfc16b02fd06160b58184834305b40d0437586960dd20cec16d03391bd636686f48df71b3437d46f78d9a1bda379c6cd0de51e9e365918a86ef0d2c1bb46e18d961b8237cc6cd0df11d763d3875c8ea31e9c3a8473b8f4e1cea3cbc7f10f2d1e6e3f887ee8e231e6c38847158f361c52395c79b0e551e163f387848e271f9c38947db8fce1f6a3ddc7e70f751d0e3f387428e631f9c39847c7903a1f1a39cc81d0e711e1e41587868c7320d431c4795906a1e523b8c8350ee11f1641a87c48f7f20f43df4243902a090a3e7c815104d1e4e41287928f8720943e74709905a1c2231cc8210c7113b63fd84ec8f831fe427644938fca124a3dfc7df09251e5e3f184928f2b1f8424943d38f860f4a3c9c7bf07a51e163e083d2859f1e5c16747738f2a0b3a3b8c793059d090e3c28242839b1dc40e647118ee60732002c71100091c3e38780048e131c2400247138e26001238ac71500094cb62ac837ea56f017495b529980c64a62152c35305494ac61cb92b084f30d4c13c524580c64912935c4c924d5487e0a1921ea4170d54905520f8da2483a910c1c324411c361a8870ca3c70d448f1520186a24802080c1450201191636a864483b705dc0ed46ff8da61bfa381c6d30e051c163698704835b05d40d643db86aa0f6a0cbc173032d06560b98194832305cc0c8419382e6064a1b3c35106cd0db61a8836c8b471b5c2d146eb8da21baa374c6d10dd11b9e36886e6870b0d4c1c2424f82f2093a223c357088d063e0b9818e82c3050c0b046ef8da21bba995c3050dbd0da61a8836886cb0d441b251cf80e6473a979c55d25e54af603792bca4370cdc90d40c98da603228e2c077238947861a891e0a32f12dc8cb532988a242b2993c05d00c63f5a992c3fb06d14c8e17182dd053d4c8608f8020a63f182c2ff530b8c761a9a0cfc54102da4c2c0cf426784ce0bba98ec561035f01a40ba821d035d49de306856aa4e7017c0b692c124e649da98dc06b23a94c6600c80bea62f15648ea52b98a5e4ae28c4c33323111d3e3a782cf0fe21e5a3b7c79b0edd4b160de92c4a62b0f5c2055313a46e15ba988c4cd2405029e1eb835102ea069410f8215043a143405384030b454c3e2ab85990a194c360de86b124924c2e91b8570a39f05d414d91ce8e8b1d1408d530980560222967c34b259d4c1e91184b101fa111a982c1ff04794c0e22d8d64a60305b4104819ca5ff01d48e452fd82da067a962c16d0a824b1297dc30f05dd4a5e0b692b704124a5a97cc557254106ce0398175053606ca97bc02701114bd603891c8a4bb01dc8e34469a4ba1caa231c46908c54bce1a9807508da0e1293ac05f24e9481e25e9206905f188c2c44809905e2022978c03f011d4bbe0dd82830ece4922409c82510251e4641e8791059d4bb610c82ee84ef0c3413b52eb8c761a8296cd2d9256d4b6e22d92daa5d314942cc861d0bbd0dc61a58370a467034491952e78a02180a96dc34b25b54b962788586a5c70c3c13752db8376153496d92e185024a621c1c3530aa60ee41c151b782ea46da3fbc67f0fee1dba96fc69105451d163a2879b0fb94b76348847486d70d441b552dba51a0dd296cc0d30e661eda96bc4f10c054b562a88586a5a7129c250846ea5a3149c2c552cf88b60dd2966c4f30d414b2e1df92a88e7b20b439e51cda39a0362964c0410219)) (q (ReplayFast.packedGroup 6 0x14dc9a8535d8c7e093a9adc537009640a29acc04506cd4d5e29b804b06d94d5607c844681c301cc0705353808e09b4866535180960daa9a7d22b0cfd46b68d6835ea69b0fc425841f1843a07c29a5c2090ee54afe03692be8fcb14a41dd87e4a69301248c147e5808a1f920c2c25d03094d1e3948082a68701d48ed52cf8a460d7a290c553259d06162908184a52f148c94b533f8c5a0eec2c4533d87aa168a997c5530b114c9612282a08f1b1e3415e53038a8e01540748209010e48f40ce52cf876a09e2962c02501ca014495b92878f660212929c7090e5a02e290bc35f235a15ba8e3c03504b60612867c05f05024bf2866c535032942fe1228333054142ee24a8472a17313bc8ea50ad82460402833c52b0325418e3c682c0a0bb116c1c88374a05306c48fd81952312064a810c53703291bd692986f49fc70f047efc62d0b113f6e01f83bd011d3f3e29b81929f9b07dc0c9438380d60e0a7cbc03d031d39ee03591da9cf301ac1dc808e904f00fc1df808e9023058c11e47f5844a03723dbc22503e11dce2a081bf0339103e02a81bf25ed10262048499081d112e22d90ac814f4a1c13f4097889601a40538097238e3f6a04bc0a70896025c1c487731fbe151409e8fcf00c2116c33f87b90e8201a409f8fcd258209ec14281b10abe3f8a3b9c0690712156c0d8827b027e04f47e68fcf00c2116c96087410f7219fc29f84511fba0efc7ec467f80c24b3a1b8c6530a19029e22580a700d215540d8827b012e0efc09f813d20424a541c4805d06e201741c492c50f721d04981845b258240aa1b8d05b203e0dc422d905a89c71ddc3b94371a42e0dc208ec24504dd029e2258069027e029c1b7883d2186025c1c483c3007e04f408e87f489c3157c8fd411d80ba4b143dc8741023a417c811845b258209ec14281b10abe432208ec0e71022209c35d80e7102214fc962922b0ffa1ee43e787410f6e204c99c856b09c2138c08e82050bde433420190ce823b01748fd81ab0abe09ec33f845b023a26ae0688c728cff419c856867e904f14fc962922b0ffa1edc409932f1f023e5c7b886bb01ea15ac41384e101a217ba408c41b0c26184486690631f2e100c22d8d848feb2a1422d90688c63075c28645758a5a1b22053c0a7089601a48e3933c814f430c2ba80e7089601a441e8097071204f48148e791cf642dc1e190bb20ba3e4c01f853b102242fc2af91fb03620ccc1489291018a02fc1b08403014e42e431886850a224ce42c889af13561fd2408c66b08ba1b1c6d44575889601a42ba91c7216d15d609e844b00d220f404b8389218640a41e190bb0aea00fc5458a0d0c22157c54491fb027e08c41028a6510220ad42148a4507ba09d432e836c8aeb41742ba8a84a58b017495b837108b6418a82cc4f90bb540a62258069238d204629d87cb0f86204440085ef09c215aa7f2c57520b920b68d1922c8c3b153c292861d0b0d112e7f28097258a0efc225882ca04f116c82c444ba58a112c02d809707124d0c92287b70f721f0c3a08097077e0e24861813f264a409c3058629090e4cfc21250278d52113c22890270d66149c96a9028a68b108c6d35343a042025a962d2c508954cfe1f190d0a67b1aec85b52c58d76432a41ac3e32449112e04b8835077e112c04b8835077e4b14416d0a1027e20b2962c835258a4cfc99e53418c4648b299fc13f08a240aa99ec097071249143dc874100b60efc992c13d027e4c9482d901f264f116c96052f18a4e154435e8586a58b025c41a90218772430241ad2f1012e0e248108fd71fba3f6c41a9327027a3f3c22d83750f7a1dbc962533b8fb21ee2999c54908b24cca99bd1a50d4d408604b92f1078600fc1c490c320424294851805d0a7e0dcc91587fd2672429c297813d20b24cdc0738f8f08060db299bd33721454b6e25a86e6a19f0db42978533204a114c8675021a5e2025c1c492db216e49143dc874100b604f409f905f2046116c81053398a22184c2b552dba5e2025c09e8835071206f4834828125b54cde22d8a84a6671ee43ec848aa5e342ac04b83b325e23f749998fd8a66b15648e453338a8206f43c584510ffa3f34303813b1f9e4cc602f92c4a5e3432c0de92f0a6531efc3a353258502416a978c09707660e2409e805b2196150497887fd0c0e04fc962905b2607114480652f18ae2145485a52db80b64bf43b687bb248a4302941c4b308094a0628a86bb033d485628986b70ae109fe018921481a709fc0695061807e38c62948368906b15042a690b6812f42f47188097007204f441a8fcf1fb6116c030813f1f9a3e6c7eb82810a9a4b049408374a0430a049604835827a38c485e9061027e025c01c8f9b106a4c0c09e9068906b4174851828120421f8c85d820919f2316c1998834a04340842949328a0c34184034809724f700e404750ad88b2419a830d0bd1c62025c09e813f20c23f3c7e68fdd1fae4b6c7ed5061a0c23594856845b214542b602c8281215a06f485b9023248a116c90bc7b90e824b02856c281242e42dc81087e724f64ca2830d05d201a417c82c86bb037a150492284512456416c3fe92b92512418280ec281242d38c685e8e309fc331cc08b8c46906b20d41154f9b80d2023a718d0c3072243024bdc5510d7a4baa41ac2e3053920be5228a8b056e2992399c24b0201) (ReplayFast.packedGroup 6 0x39fc02184070bc10ff67198e130a4a18a42aa85871c961af473393d303f2001ca0f40e39c2638cc76089551c8e0ff425780e3093a12942558e3d0712392c716943d1c3d38ce2aa883d043e005c03994510359387e0288e1f1dd603949434e2da7a6011c7328007252a39642288eaa9c27391c1c480e31c9639d49e980470086399400385e124520ed47098e511c6611447164e51a58a394273ace810382392a1fec1ff1c5e031402283fd0789399e0e08e7e9ccb012c9e94e5392aa0b5c1728deb04e607e49c04de79bce3b8a725c9551c0d156e30f855a9c9307fc1fe80c49bcf25546f38df19c92392c6fd4de792aa05ec9e980471ca637c42288de69ca7071c76d4ded9ca637ec0de8dec8bc307e42988629288217826f5ce631bd606d46f64e2f828e38ba2adc55b043e4a82731c1c1037639d2724c1c71c91394e0e381bb1d1d392e0e181c71bd539266fd81c11cf9391e3148555289d38be0ff80be840314c4100819292ab04f409f8e531c9212942558e2f077e0ee423889551ca2392c72384511ccd394672884511d39392e0a3814500d205d4010845b1339255625284ab08e20b7c172829d1cc63a1c14081b51c96116c04589549c9712bc252849d0956518c9704955828a051c4a98955004138be72482d7094a0b942558f9b011e019403584711cc638bc7258e8b08b6518c1378e7504b6331a717ce63094a12ac23882e505be0a740da852505d20b7c0a194630fc638bc1158fe11cfd398e73281b528c6398a724ce490c5214942aa808d0b11392601f803d00f639240da8e879c96114474354479cfa06d47474ea5838606f473a4e7780b24b02724ce4908a237c2729ce771ca6518c73e81b51d1e05d4034944708a23a9273bd463038639240de8e7502ea01a4a2384511ced3f861048fe115a5518e01e93d2a8c3155c30153d383f24f4aa2fc52b1fbd1e963d28182a8bb08ac11b545b828a051c0ba80770041516601c80c0a8af089406f51fd80e20f2a071c21d01c52d465d380b716a138de262815a9c3314440df856e81c7051c0a1806f01c5382e18286e09bc701dc8fe4ddf9bc6377c07280e71bf1377e6ef80e91c31378e6f18e0b01d638daa2ac14302d1514e3a888390dc151462cc82df05ca149430e923f0d0a0a82a27c5250b115136344846e8fdf0e5c3f7544b95ee0344624544989ee0082a17c52f007e0ef4a17529f8b324a7aa23c145028e0d4401f8020a88b29b405b8a20a887194c322543f825e0502709ce1308a23832a0fc2d705ca4e04a1f941ea8830b5c17285550b0e4e04a0f865b287f011c139543d80520094708543b8a9e17faa1cc47b10d550de38185fea86b015c1ba543386a20d4c1e454318b321c12a17c3f906d150b602b942b83820222a14c1bb01114aee0a2814725754a1e94392b0a84f11643d9408580ae03ac0425425944202c45ff5347a68e1d92a11c35f0e46021a6f8cdf1009600fc6f54df19be200f473b542180a64b02a0fc145028e064c0b984f500413a8675083e707c6384a750ce1907d23a82a0ec56100ee4d6aa0dc0b7029d29ce242848714e52a562438a948b9316f42e4850ca8330d5c1a98470a82f1b5c2ce84b0a82b10bc1b183cca82712f43668794a8230d441aa8404a81f171c2dd850ca81b195c32f850ca81713ec2778664a8130f341e285532391501e2e6840ca80b5004a01d1b309ad07b625384a108e507a60f682c703d1500618080af029d4ffe1cf839d1eb14ff68878f41075644529fdc59b07b54fe693e826ea7ef0bd49e550a79e4e43140df90a6a7eb140433341978a6a065a9f9c33b27e31a249f7c4cd0e054fb62fc93e8a7af1a749eb4d019a0232ec1588c969a030adc1548d00a7d713249f4c33b0e094f9e8b686f6a7cb12d48dd53e38abe06b29f0c44502014f7e18591baa7bb125c23953db80de06aa9ecc5ed27a94f5e09782a0a7ab0ca426286f8a7a714c40c9539d82064e729e4c301271a19443a8883927914f463208446a79f14c40c853cd8d161c0a3c1c75b0f054f2e0e581eaa79316dc36e53c78bf2198a9e2c65b0dd54f0e0d19262a783172c2df850ca77f0c749d2c4c127494ef6323932aa7770c7437b53b985fe194436f536189860ca4337936127214eae18893aaa76f17b437c53b58942102a9d9c52f06d546168c286e0a763129c20553af86224eb625a86eaa75712d49cd53a98a660da29d3c55b03591b9637287b4a74b19bc37b53a38a6206529d0c5670c354e7e38c8618a73b191c139539b8b9e46ea99bc557266d4e6619491730ded4e5e2ae837ea72b192c36f5393891a0fb29c8c64b26554e3e33d86f68f8f19c437b43eb8f8e0faa9c6c2fb016e4e2e0838150a6c3468437b51a3a3464d823e3c7c70e994e262ae931aa70f14d40c8418f808e063a9c2c10f0cd60a829c1c0b715914e062958190a6ff06440c784ef000e47ea9bec0750701487605980d102b648749bdc7390eb11ece02a83970a9a02243d98374a6f314ac9bbc03d03254b2e1dc92caa6eb061412e878ca6e7149c2949116a6e315340ce52fb8cca198412292faa39b01b48e6536f867a1c0a9afc41b26bd4db62648702a6d701c498b53698c4216229b3c5410d761e2a973c4fb25cd4d960218192a6c71e741a1417f84b605fa9b0c54f0b1120a62948828a6bf0d7c9479244a6a3))) (q (q (ReplayFast.packedGroup 6 0x4232a7dc0d1064a130ca34815aa9ef0344192947ea9d705a419b86d30286471c09382ef1042074403780dca4a3206c99551fd999236d492894eb29f647f40b453f7a7ee534e3bb874ca3fb534c8fe94ad05f20d0c3cf9191280253daa7ad50329ea2f22a81c2bb055e348aa80ce8f1b0d53fe7478d0aa3fb0cf40a186d3061a466ca6980c9248e17c42fa86230c3e18948fe82490c760bbc0f78270a3fb1a9490f830d2956062c8fe54d38b061b24a69830d0469534e9238689019217d419e94d30cba17c470991c90b0613440a186d3233652a43f08161027a0f22a7ec30d0b96062c10154a9819217d42f88e871c2652a2a7dc169048a471c19b812705421a6c41094f980de47eaa79c66104e546d68da85b8a9d753cca75925105f208bca7b94f928d60aec5c354f985f251ac69154f797e20ac461654f585622e1aa79cdb5139e3322a78d193068553be8ba9362a9db17e4a4d54eba4a236d42fc866329c153a60878140a9cf034459c52d789de4b5a928d2510475539603991faa9c7091498354e19a220abc5d9463186c2523a174c2e305aa0ba431854df81b608aaa6ec0d5004151a6a348754a9b7092432254d9a48e05a2a61c581298549466da92511991535e12494d584e209cc023819291ff0c5c1a148fd91fa23fc28649cfa52a05a24e6c9cd139e1432928d2510479534e124865524115346186833b0da6531474582e502e609c2a67c9a31d154946928949aa99b1b84a65d47910714c463449310a993523ca5d836ca643091c0105251a4a2073c186833b299213d427b85d70316080c11280bd017605a4268816126420496268812502c153262fd85fd06761b4ca2a94c793465312a61c65d0d8949462fd833b044a49442ed81f90a5a09d40b4949789a2530a928c9a3039e0c34a4b94c70316149c101925104e9531e2fd85fd06761b4ca2a94c4a92f089421c949702d153161869187233609242865497867613449238161070e525a928c16900820cec2689251298704e40b0428784160a1c0aa54c1a9821d1aa29c30328a65002a60d17502b552fe18185b70dc220dc38d941aa90f1a6ca4354bd85de07240f554bba91e001c01f91c9079552e60ea822aa96f0cec369869b0d2a18c68cd863105dd52d618d831715f152ce0219066a95b0c64a5654b180e20f22a57d401181d52b618b8c4aa957384c28694a9803a0372a53c24905dd52961a883530785528e068815aa943322c0688b3aa93f13cc27786a4a93b0bbc8cd81d30a195266a4c8c74a93703240b4549981a22c92a4bc13d079547f692b91fd00ca495aa4ac04506d9524e320850ca9230194410548f879a0f0c03591c8a91b01a40d552f9a48e4be406440a18142076aa45c4d1067a1c1aa44c5fd0a19521e34a850ca90b16dca14548383a64cf2a40c0a9272951fe261815aa8fb0c6c0ad547ba3223a3aa3cc71d068551de19a82eea8eb074c2d14fcd80863f32a39c11728e3130c0ac517f8b5e106c8bf946ca8df129c202546d8b5e1b82a35c31722c951a68c89400a8cf500461854658f4e517640d9400a8b71434a169451834a0a7aa27c2e304055106081814ca87b080c0e7823aa86f05ec0f4542d8d0a1a3c2865429816607aaa0fc77d0f3917de2f985f70a194876192921ca6bf10849af52078d9a481a044c38d011138662a08e18a80f0154a1453e5872e50b296cc05d25b1029e1ce80a69cb30e8472c53b7864e4eda731c53b1cc54f5e19b93d6a73312dca035367898a4e629a5c1bd26cd103e1d6840e82ff00cc0bf533f8a524cfa82ec06120b94a5e02a934a8d9f00bc94b46398d9e18e2121c171048507360b781cc8e2305bc3884793869a1e4a1e9c34d07a51e161a68784a73b0c04a0d5313898a4c4a970c32325c146c618791b0a72b0c140a741f180de07c2967c037259d4dc60319370a6e714949b948298aa620a2957c555255d399e2998e66a7270d4ca2d4fcf80963f3a9c7c30b27c941861df9060870b01dc1c2530f8662484c9878702a6df0ca48ba883b098a4c4c0ac866b021e11ca9adc41709ad4c4e19486f6a60f0c148c88833029a4e7499552e189824e3a962c4c9066e1c0a959c4b308621372953c4c522ea20ec0ac82850ded4a561228127238e208411480c8a50f17e4064528182b64dec0785277a40a1bda923c4d126dd471e0938335053946c632d86e89dd70be49ca4ec1866234c2755c6890d853a7605880ef0e6a1cdc8ba87c52726056a74ac5d9241d3a3e058814e9d171a1c9594e87867a134406487030bea4aca410c33d260d0ffe1fa83ff0961022601585150a7e02244108721245611fca1a4e7f82be0cec06f4e7d8052145c4104e7580824a9c964477380aa1dca733c04906d9398e28892769cb306f49404e5380d2157c9ad4e518b3215642ff4e4b894a0b7c382419da62606720cfc281033d38ce03681369c5f3b8c0208e2e9c5b04f423947f980c61fe270fc145028e22ec45e80209c27005c9234de78a46471a2f0c51506bd0ff68d886e08403010c10040e39dc6379c72580e31cc617841fe85e701c607e49e980070c520ba416f91ab28b9178607186290a4a25542a885871bd61af49e980471ca50ff631484a505be0ff42cc854f286d0ff60718e4b03763a52071ce4b095e12747238e131c660ff4071835300ee0ec41da945b0382) (ReplayFast.packedGroup 6 0x1b44a7a880f2a5a0c3ca7a824504e6197c32b86d129fd513e17b814ea86f09148c483330dae516a901c5bd26792cf62f3862e91ff1d1ca0040a1861a513c137409581422cf4a968095240630c417a830f0cb602bca1b879f11fe349c122827304e251040bd874d0eee079c165834291ff196c9018c31286e1e7c17a88fea86f02bc17a830f23221dd4a579441286d02560508b3d2a5a480c04a94eb2936203c693549b8cb6465c6ce949785ee526c7475203861e196c8d886eb092a12dc9f4920325f34ba436452038cb60c3c375849527d20cec38185fb0bfa46c42ea89a329a1376e150812702d1371e2c183ca991b17f49014b3d8142025497c8245167a196c18782730206323464782f706324d8a646c68b0cd21baa59ecddb191a0cdc9eb868b0632371c150829f024e066459e80d129ee1d648ba87810f3a082c1638342a5f352b4050952d25f2323ca8882f70cb6465ca928d9ca5f354b405091b1292e4be40b4543184ea09cc29882db2862177aa4bd52d0142196c18786eb093a46c404a94eb0b8e533c0b49247067a525c340919b2951533e8d885bb0b8e196c18786eb092a09d4139817305b6533c3814e87819217c4743552d812a36caa95c701099a1a92a94c41b1b21543e163820a891f19ac3834227a2ea0344143848f02b5028604a94eb014253d4122950f066636cc187880f044e30c46ea82f7015e5004a2a874d05de1ddc0e481eb0b4a16cc9078d9c844f091418781690666050c09391c705de089c410552785ee0c64a92d4f11d1d548e261917aaa3b322c59d94f71b8954568c7920ca85316cca144c2ba80230aaa57c4b7295d50de37782750b4a50daa87c0a10475540605891609a4b0d0c3cf91912a01028604a94eb1a4a091405094ed1bb60c3c0b481430436471aa85c2dd040553ae36986d11bb50286692824529d6542c368830f2a2a05a419b8143024e032417788210be20282a85d4eb012a349412282f72a1d53ae6928245061a53ac36885cf2a161ba2a75c30d012a349412294eb1bb554566479511a2d230c2a87cddb191a30bc9eb83190396371c1a1879d22ea1df4a7b8b3d024e471c41081990196082aa85c6570cbe53fe0b48143024e471c19a82ef0542157c0e98e1323f534966888d2529da0ac46ec54fd8f3e4644a57c2f71d1e52ba94ac5cd241d3496a568095252a0ac4692830f05ee0d0c3cf9191280253fca7e8bf0a52b375c17b830f06861e7c8c89401252a30b4a7ec5d1241d51ae17b8e8ea8cf268ca0652959d1e366a4e7c66b0d85049609b8140812b049417c94fd28d60494a338095139e542ca87929528ca3752a87d4651671542e17c831b2a1d273e4e78c30a9fb0c74a87546ba8ce0be4a358125183551aea3594651a4153e6096837b08e953869379312a70b4c4c9c28158a96b125c253840ca8cf519c092831d2a21526e18b94f0a8cf0254a338db50bf2198c5d982bb1b61519ea7694fca3fb04f44108168a30305e49904125824a0c7418682f906861e7ca7194e09af30c74a854125812a519c0928dd50db209448fe8d79084253f4a2a918908763b424abc6e1103b206c9ca4125a8ce1b6412891fd012a526c4e7831706761b4ca8381cf061a0be4a5a8d2112ae256467e8143019210848c385e70bfa17ec124881d2302143468585a50316080c05e80bb044a0494010549b812a1b4c40782f906861e7ca4d8168a98f12549da549ba3220be4a20809506761b4c0a191870492526ca8e80c90bfa17eca63549b89a20cec9f492470bfa089490f86a4a8cf08bc04a480fa8aa462204ac23b101e538404a82f928ce0c741a1879f2322545418e82f906861e748ba94a30f3e4644a8b82f9063a0d0c3ce883b048a0cd48e38127054219ac2af86f7097253e40b05467991e47a43cf919128cd0256305880f05f2526c647831d0129526ea4d94e0aa3f1b5c0e982eeaa370c340c5865d04e1526e18c830d048a526a143d1750efa0a1c3c854a3898a528aa85d2a7106116562c186c4812b0d0c18681dd0f3e542c8c88833272a3a3c99586e1012a14642ca551980ca023aa7ecd27055e2f32a73c7810425526e17c95190685507ea738c88a6c753c40a6480f901e08ea5edc13f04e9203ea4d85e7101e05a412291c7024e066441080cb18ea0c64109941f23d1203ea5693632936179c17c8d11101e45945ed54ab8f3e0d0a407c2f90d96203c60d874703961df43c8827d04194d8e1869363048a53aa9b1d36302d1520632a8272a6c7526ca40936318e9520619e830d0da6050c8cd949b09a217d42f880cb1346058490f9497024a047ca4082492a3654742865481861a0bbc137818924954d8e19e86d3028652b42fa85f10bce0be49b1921f06860c348cd879d0f3e1df48c8821103920bbc12494ab290253f29b1d4ad05f24d8c19e830d0da6050c8cd94ad0bea17c42f3877d0422072417782492a36547c28695218cba15f4364551f92b20abc46b551d8316197413a551b849217d43529246aa334c1c3cf5195a32a1d62a8bd401158d5456a008bdaaa2750045f8551185f2543e1a1879f2322203aa86d2f30281203ea008c1a8e232ac4a7b8bbc8b2b1654388880f0b71542e3cf879d0d964c1c11f8790aa130c940ad5507828a091c8c35505860a49440a6428d84160b3414654dd81ae5372a81d0e90502)) (q (ReplayFast.packedGroup 6 0x12e4a984b3fa7b631d459f81cb060202bca0087470e9a45d43be87390eee079ca738ab12932082c0db80eca9cf0344a51820b01da06dc5e653db812a306a928c55f0d45480e38d8840a35b191c7d0d2512801089e11387469e5f534c0f34f238ea254ca74ec0af2a712cfe1928327167d37660578c309b373c8c0e18f2e991f17c49014c8b87d246b2625c747064e27568ba94a293a7457c07949bf836e3e82400c80b1001256609593c2923b1b4492380c909a2155ca8a4095812a54ba247c4fd0a0617fa04ac22d012905566ec82b31a4d02560b18bb3012a0554451830d066208cc74a848f12b255444df8b39163a247459d49bf82aa0cc404a830d1d2a08cc451848f12b255444df80d11a22486c6d789d30ace037c21c925f1ff9274e6cd95552a3926fe6448c8b18da24762b3841b01be526421c8ffc891f05541988b25091e0acc6d848a3861a197c2ea86e8891f0254186865b27e2539c3758179092a555c49089bf01a2066c08b848e82ab2ecc4518345012a0c3474a82330da225640aa8b3b16722be458e80b10ace0914a8793db0b0e374c2a8829e82ab02541868e95114608cc1a2891d064a034462589d31a4e27546ea8d9d048a106c0588e9d01de169439a86e927be45d424e815529ee547c0878dc9281a1a7c1504c4b81a20c94a5187550eb2464439c878129d602541868e951b3202c474780ed058e06ec1054959a9ce05e412289592aad247604a830d1d2a1b4448e8921191e312c6448c6d2aae09140588c8b0ace5384a8785552a21543e7e28edb2521374e2aa85869147374c45288a3012a555ca20cab105662cea6e9c27b0466551c6e98c8f046602544ea89d32aae5102a73c30d0cb646c40fc82709ba702541868e95064208cc6e980d12946066c3aa875929ce46443c08d992a1e3a3a6e9c095123a2484aab82b31ba5555e186865b236217542e181f904e20924364850d0aa21b0aa70c4c50652091414f95370cd6043ca7055558162106c8ca553f8aa254fc3514dd38642374c645819b29cd554e20d8e9caa9f02c40a55545860a3a3a9dec26f2a8a1d4441c93bcaa8b040caa1c3050299025604a952eaa83110c341865529b554f609e8474812b0d1404a526f827609ca37ac329098a49bc9ea4095812a350c11686f4aa6f091414e549180ce52424abc30512ad54ce41c86dcaa23161c9edc30d2a2147c6330827084fb043ca9e420784fa081a6f8c67126cd1bd6a9782330dea05d49ed8245176655048f882a10abe47ec00b806f00d237c2a0fcf0b03863c426f8c245061a37c4a0f85872a23062c2938270a83f37c4122830d2a6e1af4a8f827103ee4aee95d8e429be309141868df12a3e54dca99951105de507ca5081ef0ace3d640e090caaa6f0914a9b4df19be207dca8892bb9c0e039471351f18dea4f6c5d9824500e647c48fd813d257554d676e81c31d094aee186813904de06240f792bb05de54ce76e81c71c114f6e37a952f046606b49d393e3291a4f6c2aa95412a665264a8855338e02551aa88cf15038e401237ad52f046636ccaa086f517665444122829d053e0c34095812f027a04e4139826f0c76062c0c481ef2a661b4caa88ded05dd54ce35092bb2a895446122829f0cd60c34a99951115ae323c19484c52a695446122829f0d22546ca99866b053a0c3409e813904e609bc35e81731bda547caa1942c8deb2ecc37a95411a225444aa755518b0e48b42a88700aa23066c15994a12a21553e1598c8aaa9b15443515441863e0acc6e98b3b29d6376281bc065011e002406c448f864205543ac87570f021e24109828d0bce123a690cd21189538ce22384b08deb5504a9782331b662ecca208c7527e21b4caa68e330dea2be406895108deb41bc74c86d3061a40dc37a8140a06f0a1487c813f206d38ce74c830d027a3cd4719953aaa9b066c6885539a72a457c0765441aa9e54e46258c8f15ae0ca4182954d20de0a1495390f90e8e510481b554d85025532908d21126555536262832902b20a0c3ad8841262554e61868d212a9a41bc74d8e99050a43e481b813f0deb1bd4a9d50379d323a6c18690372a7207bc177826508a643daaa7c10f027a553caa68c8f15ae0ca426281590eaa1d6c4198841277a273c989554f9e6a54ec0fb8fa701ca5442719c1f703de3e9c17780e5048e38cc7f6554d83363482aa5c4c306524b8408b926e9a43348457c8d272a930c94a75554796c22f1c5c38ab1179a0c7ca755545861a551417781ef04e254ec4bd81bd03763d62aa2ce0903763a6aaa1c9d5137e0c9c2609534aa83058ca97553f89e6161a37ac1ef04c7098c1774207863e0a0c10386f4aa7b040c0a0553b9e6a07048555539a15609d40e186bd21e154dea8d942caa6b1bdc983883eaa670914345829eaa63179c38247498ac61d22a97c0951a85539e06894a30bda539c3ac552da74e4f8c380551181be3fb2a7fc06909c153f603481b0a9eb0e242b8409586820252a75c5ed294645c49ea54d18d16491a8c3c339230d533e3488135054152be1f386e0a95b4f8c8e281ab00e611d2a1bc2452a36462436a9436a9530be436f480f8d3a1c1a04ac80f047a203c04a952d1a4a0bdc18e94fd068534961879294901f54b4407865b232e025417b831d1a49526e2e791b0901f0254407810305ee0c749b1480faa5a) (q (ReplayFast.packedGroup 6 0x4c8e17d9322a7974f2ca69941aa6cb18eca0586a284bf0c1412f53238e8e1d343c88777261f0b3412981e68f331e64a9952ed8a560652974c2152645084e9748db2841f084c165820ea5d3497c59f52ad8d2204bc96f8de308e94a9e15c8db0a4bf34443a888392771408630786e09eeb18a43634f2383823f72728c03d028138de29386669a230bf46884dd9aa8a206ca364dd5864251ca6cec64b1f4130b69f193a70e0d2d869b787468e2301e446b8b73170e2f2c3888b61046208b4ac58b528e23235c03c8b73170e1c445b0c2a917291c4646b8b61185a2f2c03c8b7305fe2e1c1568bc902c60d14119954727e21c446ce8754823f0ce4ac280c9248e08943218821023e093a6ced1911a23041c0a64ced8096408212fd1911066053412f932a985b01e45b98b5316c22f2c5c3824103960c0ca00831f0d961d3a59fc0791991235e03c8d110556332240fcb73172a0aa45c347ab8f56327415a8cec8f570aac1578ca88e7702c432fc3051e464e5223bc6270d8d086600d800d0181085e2508406824b010c020826e813b17eca44407980f254ba04ad24d00e201941e34079967e0cb4ab5830f0da2025404e8079048a1eac9ef86eb0cbe049410d9537053e04e4a5b800f2ae504962d284a501c6392c38188d511ae17eca434079aad60c3c04e81632b22025403c81790492049410b86eb2b2e125425b9213286210e4974810b23c61b241e6958f24c236c210bd56b0cb6367459f956b024a196c32f8217043217f4a3342199a2202546168b3f28d255e210bc32d0a0613e42fd952b261d049659f956b065a0c3c8d886e927be197c24a92130e06268c23b4079967e55ac187809d0da21eac37580952ad61b441878b3f065a02743d593df0e76058c32d86570cbe207c8cd82ef0436086410b92130e02133435280790016001c08581249b3b510457c40798aba1cecab98139021201e4a5c481f8b4a12940718e4b0e06235446b84768f570cb424a849d25da484a247c01d001e02fa0aad2a70e8d027659f832d2ad60c3c3688095013a09140aa8c31179a376418094010e9a1ddc24785a501c652f2247c095179a5644ab5830f241e30c4a00874d0eee37646ea95831b3a16cc0e081e882ab025459f956b0da20c3c196809d091e09140b1959102aa535432b865f0f56170471b80af103d38de59f832d2ad60c3c04a82450da2123c39d81631c4e3c2410d94e11f4e06ec55848fd898a0ca40ac47abaaca177c71387aa82ab0254ab5830f02aa483cab24155aad60c3c9078154903f2b1c47e81a529c1123e1229365021604e405f92630542051c0ea92ac82ab0254ab5809d27b6564459f80c5061e091439d832d0da21ba49ef8657093a086ca9b829f027204bc13786a112f63f3c2ae83c90872563c7ba84511f5502766da93db012a30b405780952ad6058c9ed830f2b2202740aa920f185a123c40f81c703763f149578fa6903f2e1c5588323254e23fa247d3db2ad6058c1879591013a055490785d300f608045d981c703760704a9d8dd32195069e0dd953a82ab069c0aa8bcc834f0254ab280c52a26069c065925f01dd069e21c8fbf01d23dba04ecdb527b6025461680af012a55ac0b193db2b2a0c3c90784b70dd62cfc19695911c6e032c04e881f02f20b8c123951301e61044ac781a70456123c728861d07860fd41b191d90042022c1e541a78b82174c8db8dd307860d441fa8363281a47640d355138e6a1cdc8c895172a2630ae19492a6903f3c2439dc13f2b19027604a81632b2255ac9ed8e3701965654187920f0b4a174c59f832d0da23924201809d05c6566c11585e71ca218741e1958f01e61cdc39d9191103e185c615559ba36e374c1e195992b1e3d42accc0391f3538de07687350e6e45d48c895171c5f0ca471b409da6ca027471782eeab2b0254ac893db2aca30b4a00874d0e7203cc92fcdb124be34441598bc6985b2fc45a982b318594f6eac895952ad60254187865b0dd612dcab293db23621694a00874d0eee07a40e08bb2ab2f04fca318274ab0730c46ea8d9d2802457cac15595812a55ac187865b0dd612dcab293db28021d3439c80f32b27497c6d7559184622cfaac7cdaf0842359aac6d573007a09ba967c389259d55e619093e9099a55e2ac5d465178d562627d8586a97313f42ab94b90041561e0de8f34ab0b050c36992ed0191560e20d80b301e556061bc83caaaff19ac2ca557daaa255ee295852704e955aea978db3012a2cfc118956aaaf351cc6d2556baad6306aabbd3e90e0213342af86a4834f069c0105575899a1c1a8b9d3d5065213148b9557384de556c0c9557180ca4932ab7c5310bb955b6122865d0caa516a3d5c6d70f5555aea328dae85130c8c262931305120562a53c6d5294d55a6020804304e9559e18793c4aacb02bc0588c0eaac7169437455618c76163c330555f888a12c2aaec2f50685533e19a94cea6cb556c9b2826ea70b1314194917510764e129e6c3372799556e137853504e551de1229476a9ab09c429894d4aab301ec078537ba6f603b2aabc301015e072ca0081eba9a607aaaaac31d068554c60e581e6aa3f160c364551d85ee0c748b24b3f967e54baa88c4cf026a0582a87c55d0d452cfe0b193db18ea2cfc59283310396034410888fea9cf16949074211864a45d43be815b0422) (ReplayFast.packedGroup 6 0x104c5054eff8a66198274ac247021204026dac12908e136668cd932105dd349e27d84ef0cc131060b98179188134860368065028132263238c5e98db121c5a34c5f85f2532ca544c418a1213dc8f8475389ae1d4c0ad4b3f890e121469b4afd85760abc57e4b3b954e2c1c1598af09673151c93a4b1d88322e6a57cc2730c762b5eaad94f293ab141c27e86a4939b344494e8dd49317004c003810c92434e748c9955c923702dc2d993ca8527050c1498160914b1274a0d80e2903f4edc8d0946c8dc3468437047d18522086a3d5c445059d1dce3b9923d081d1e66325864f19bd1bf635d90048d37559458e850c85270a4c17746158f56207a149c2930c2919a67e380e5200d190e03691ef026d138e00484e28573002400380da842714acaa841c9899a1c1208fd18f292612c203ec669039201f415c81f503f2084c11d811f02d1084e03c833104264f7c37484950a6a496c38142b98f3205a43cc8bb3039201f4198822d0426563415c87030e0212549ef949928ae10e4ac9855b0fa10ae63cc807d066207245d982132b1a08b415c952d0c86526448d4695836a430a321c1c9045a1e6406f42b980fa19a40e48309042601e434a8b39057213c42cc86650dd10ae603e81c90f3208b41988bb30612084c334958d0c861a6c56b8b390dfa1a543698af9093a466c15c86e90b4a1754aa389cd114a24844c582c7864a0344aa942b980fa0cc45d981c90612084c369869b0cd21e64116864315ae037c59c86fd15f201e437182b9176601e44ea807b027a0a741718203015203b439a87372322053c68882c715ce08446204af9a7be2be42d280e323352ce603e830906621b4c3828495094a4f7c8cd89a32a8d2c76709801d01b12be6a8a93df12aa37aa56bcbb300f247ec034806f13aa0ae6a5082b915ce034462049d5a83e071c7914799839201f40b1823b023f519c08f47118a66199a334c07d0cd2536403e8669047607243458169023f01e43888311023d19a60b181c9061201f41988bb300f21b4c109866911ae1e640fc81ef032a4f7c374800b093a194c48fc24f05dd246e21c95930fa11e660e48bb3042608b40b1958d0f32526406f84392b26430c0e08f0e8f3301f40e483311766084c0b18669045a54b4ac693f101be526421c95930f32025a46bc5d50cb21ba2334d58d00fa08b434586630cd24f7ca4c80df0872564c2ad81f90fa3430c3ccc1b51fd119b69c393cf0dcd07260e4823c8c870cc418595510a4e149437441c99766235c03e823704260c2c19886d3039247fc3818669043e12949ef86eb053e466c296863f134602720e4c079199201f434581c88c2b03ec167c643049d0b3617e938a84af05f45ca423f8a5a199a0f3d32303ce054207bc10f24c501f603e8db480ff0c74a8b407d80f2332403e8bb3056a350a03ec0f7045a03dc0b182132b1a08fc03e807f18ea106c5d985ed064e53ac59d82fd1d1e159c9cf874c83bf02c44e98e8e80ff095c58e407d81ee0c240b18213047e01fc195807c80ff058c5d982ab1a4101f6ac6807f176607040dd81c700fa077a12bd54918d908fe07b82132b1a366417e8e8f0e8e45d41168c89064e528c0b18b38841b06e47a541df80fe01ec17e8d11020e1d1c3a6874b22ea1df438c8787041a2b5c19484c529d2056203fcd110f321d1c3a691750e7203cc20d953318da528c58e407da55a3a5436881dd00f2040c09f813903be1e645d9866d038e06ec0e0808100fa01fc36682fd1a221d1c3a6874b0e3645d43be87190f0e1f44106891b123e31b456b8c7f18be110419484c502b238bc08887bf019a1c4c1e881cd059e08fc12b829d054211546f1835908b60f2435e8fb6841b17b4193820d041e0b3407482612ac61852336cd110f321d1c3a68eff0e7219b4079841b18d91e6668880b10e8e54cc63689d5163919b641d91750bda0c9ca518b2f0982117437d41df8082493c0ef4253864e528a0efd2910082092c08640f7967e03dc0e4d2a71765069e17d81df04ba094c3cc40f7847a1b3460d8bb300f205f410986d106161a3c74081a7068a058c1558af91a4e02bc33681071f3a072481582ef008203dc08641a7976605f403c830b0d1e08dc05781a68d1f4e1c9e786e8834f0c2c19586d11d023e748cd80c5091e1a3c1b8813d034a069c79555638c8e558a347c30b0d1e0dc40d282a2ab231a0cac855978d06110c23755958d061a349e055918d1a1722917c55d245d349e19083291a4d563e419946cab1b0c4474a558b8622194c375558586220bbaac1c25f0ea955e629885daa5f714cc97d556b8176080aab2c01b002a0362aa3c5c30baa521a48ec33d0da6050c8cd91bb0b862472a99cc6d064a2c726ecc3051bb14c2e363930b0d9154be27f85050bfd54ae00c800b0181549617b8342aa2f0bdca925513a3223442a88c6910d8d538606e8160a97b092c15054b98b9a1b9aa39d175107638bc9ea80cb28e520961cb854d10494e661a88355091e4e629edc4b727b519b6057866ca9131beca39c5e70455519e0649441844a50c609388208d1f1a3c1b8541b8b4a4f7aa05c30b0dd54f6e2e986590dcd203e19b880e86e312dc90786eb0b82174c1b8466da646500231cc66d0c7220fc98953198aa61432271c00701b9095619a951083cf096c12a84e303cd4b2602093192591))))) (q (q (q (ReplayFast.packedGroup 6 0x6d45f1803b1f361d5a5f1c7172af63284348847d19ad2f6e2c08e7a974b00dc0c34b9fa79242d25bac1dd04792d3608b857d11ae08f238bc28d022e1494295858116ea1c5c69c8b912362235c9ed8ca317e634bc083817d016e16cc8128e751f291c5e5ba828d0a5214942c086bd0e2e2e8c46b93db169a2e945cd47178d7a160429585250a520a345ba82b517b646c45d182af173e19ac348868b0e2d2f6e65e88d727b62f8c6598ba58b66454a38bd1b104ea35cc6c1810309820bdc9dd8717107d2e7e68191b1192d2dd614681170a52149429585810d7a15442b18b751a622e7c5d28b6d055e325a5d2cb9f0b02045c6988b7f856a0aa45bf4b9f851a154435e85810a56149429481170ac62dd4698866b0d221a2c5ed8b9f056a2e925cfc5630cd61af42c0852b0a4a14a41468551022e2dd469886910d162f6c60282b5173d30162c081171a6219ac3c44bdb997e1e2465b4ba182060c745c44b759a6209d4081947716ea0c5c5c4c2f926c52dd65ba8b8922b646443cf939f08f62e84348868b1ae92e8667d86891a092e2667e824522a6546c2d88c0496eb2dd43488cf896eb2dd467d868b048a35d4a8d831d230a300a5bacb750d16132438285e72a860be43a687510e3220e430c946d08224a2c67b4b7589e619ac35382452a361e2460485b122a51e2618e84c127ce4e7a146c1170a4a15f429585810d7a19ac3c4828d16ea09d40818b89174234d41578cff0d221a2c6b88c9f1af92e2635e852b0afa14a42c08b7519562f6c5138c070d222e247a08397220a4bcc66ad1b720fa0a0486f4cab8d7a14ac5ba82750746113ca4e4c9f89824eec41f8b97a322550a5bac57d0b022e5c65c8b75022e32ac1578c9f0d2211f466a4b978b0215f408b8b9717420ad469a4bcf84ba42d25cbc57d022e2f3c5cb8cdb05522e2266dc691180f11f45df4bcf8afa045c23e82b5055635343488cee8f1346c437384b50f1235442428d348f131e245d082b519711e26ad882b5090a336a21ec2d105a64bcc1c2829c851b16042be81171aa635ec5e7847d1b9a1a441578d28822f10f42be86bd0a4a56ac2c081172b6635ea08bc28d0d7a16042929063087a045cad5848502ce2a4a146c16705191d5e872838b21bd0a362c0857d0a4a10f435e9063022e121403e4117ab5629d4335816702c635dc58a84232b76360c34586891a0635cc19081171baa1d543ac875723221e043c49401180e08b463280d103360a32addc4bf09ae48149894a9187d207945f2443d8afa10f454895b3890a56ca548c6bd0b0214ac2be852920c610f4adc8bdb1972059c548847b1ae21a441558cfeab73289c2278f610382434a513ca271e8156d6ada95b7836a3caaadad53b1e820e141c58f48ab67059c54855af893e13728a9d5af22a52a4603e8a90ab5b53ac93d53c9889e434a87bc1b5089e43da21ec6bd0a56418c21e93c9089e114486990570382527609f8f60a793418c294852b216a06d40e090df293a3d02879c4bd2929289e0e090b4887b14a42be85810d7a289c2d78167087a43cc9e4910f2943113c8a353c9883a108c53650f380fa29ea513c57d0b02289c0b3843c948f00ec7cd4a278d7a14ac2c0852520c652847ae857d0aa2059c8798bdb045a031451391431f8e108c20e9444944f01f45238a7b2792289a879d0d100d247ea868d0d1036a43caa50c1c121a1527629485250afa1604acc840902ce10ea831c1670d7a1604295857d0a4a14a4ad683410d5256cc83185b12b6a1214a508b4d02c61a24554949d141255241168b58ab6b01f450755b38b0215f45d095b1890a2f1a831d15321a2446412e803720c60612ad7c44f223156b635e85252b562ee2945c4b325161372860d0c1071642d2ad5c30b0dd156a694e8158ab4f12f417c84d70fd21fac41d883327761b7c33586470d89461617c85b1230a5572ad2c30b2529568e19d8700ab43154c1bf559f8b824cf2044c057011139f60e28e7ca7cb00a49f24bfd85ee2ff246bc31111ad310e1918c42989f0c7418c8317189d567618186deab370c040a75593825e4b72852d433214a0f325fec30117f925f6242847b12f9558e2ae86a6a15b042485653cb8a524f2aaa9c4bd097e12ec59b55478a660db2a99c4bd097e27faa84c0d12a1153ce3f584d6a9d7004400380bea9b315842864b3b88062ceaa65d1cf08dd528e0e281b721cd07660ec85a2a943121423d8b9ea93b12145d25499897a4862a4ad27709ad524e25e93baa8ef0b6c1688270a8cf12f418e9218a8930c749034bfd860a2ff2a0fd4a70d45506e0a19476a79f4d440fb8408a79701141b5539f85f255529c5c5310bc542b622290aca70f04bca9b4f0f883e10642438d60963b3c3c58e8a08a64747841b2870d0a6609d2990c5270a5609c2953c52906d5353e338867b1a9d49d618e8c5e9667121c23d8b32a4b7121c23d8dd0a49f12dc2024e33848e38ca91ec5c70b9a0db2719c2e7049238ca0abc4bf02ad25b66ea896ca3ff14c49bb50ad848e42b28f8c31b06850366004800701b147be186949ca343110c3498472a14b51241b6502ba3224e72803c52f06c92cee297949495fb2cec57e8ab505622a927f4c06b1f6f00f40474f25a90e1c1a6cdcf25038e06f46cd4f259e4a06d40e08d9a9e4b42940dd8f249e4705740a04f0f883e) (ReplayFast.packedGroup 6 0x15ec28f86611dc1234e1f1860f1b1119fe29582a70dae1b540b9860b104a0f8c1f2867f118f080471548259b12356c4c385790a1910a61f380e70851178e36b86d10bc51e2e02e92788bc714c40fc85e28e433b841008e228dcb00c46ba467f9f9a387215ece570402383a070c58329490226044935301c2114473040e1811214d436a93531fc214fc070836f054e1b5c25184a902e6393c15e84711cd2018422d867f203a234c3dc8e890a1a1d042af92c1050a3ac215ec0890a6a4d4c0b982a70dca0384727813d06de0f246f9805725ee1c8491588c725623ac2044cfe10a7e0384372836f054e1b5436886d302e633ec04488251d5e15c43fe880324561e3c33f8e6908a6393c09d83c91be62e8c958943504a23ac422b88c7057a13bc8b140899fc20384044853f054e113c2288e031cba1aec09d878b1a5e39ba7f0c6e51d4e3f8482bc44f1dad3f863728ea726a6490a070c6e501c23b7272dc5351fc137a62278ee081c303840e38df31cb64d4c2288de89cb737cc645c44f1c05038637282a7007a454c29a93531fc2064c35492a301c2145422881bd1c9a35443fd81f71cae396c7078e630062322a070c2a70dca454c9a985351fc24a8c29f86a920ae06f474487fb1d5a398c3fe922b0cfe4adc73480e11c694a8e753924388a23952916c1f7018947de02b92f6918f48ac36b86d5118e14342af92451d112e8e5d1865116d9430614f81bb244d3a8e6a88dfe9c73113c75b4d03838e37fa372c52b1aa2340c7f086e51dc2113c75446e58a563f84751862d245a161c2a88e390a72374c1a5859121823abc7448eb10a3205b495886330dc947360dd92a29fc31b5436886609c733ab422784511dd24d4c72d4d039a0618b46a88e391d4614ac15386d70daa05cc2bd850d001e064c0fb8fe110ea263c0588e2a9fc33f8435e91539d6e43062278ef49fc31aa431680570da210e44c389b709a616bc99991549f6f35bc2f68d689d4738241e08e398c5a340c21b4d058a9e4da2681ca59095a126c6a8818108190a9e1538fb707124d446824a59895a126c203820108090a9e7db8389054e3a8c87b91e0854f3edc1538a5922a63af2153c395054d29667db838926a2340a153d0c100ca019c034804f1f6e454c7488e6b054e08142a6828103421dac3a0813f264e3952153ce6b1d2238e417084a302c21b5c36982e709523f8431286010aae0a9c76c847908c20a0ca258a589fc339ac7488e3905c2128c0b082e709523b5414e84711fc1454e860806900ca0e2417582e10a561f8c316822b0876446e0b3823aa18300f475cc389011d3a8e751839b07163ae2751ce9f07223a8a7dbc38921823fa47db50f7895a126c7328717081543061d690b59f2a3b72831c5910c1a16e282bcd511d513f7e1418b8a9f6f3edc1c493511be53ede1d08f95074637f41c48fe89f2b05cc2958e7a9e4b1b5c36985590c4a17fa69bc02b1069340636b86d506a653625e7c6d50da6543a412c6b51d5d052e3a8814a8ff31fe471c8e55004e20941028bce99d334046748ca3055a34da73dc6d70daa0d4c98c40c3808607dc0614d518c56354273ac6d7095a0bb4251849b1d623a7c1a9922e9b9b012c8fb4d7d8d62201c9514d77804a03ac0434d7587d20d7a6a8c6d70da235426b9c6d70da2182c3068dff1aa307e4ab74d35874a4c22697d34f0ff934a675b838f1c1134166828df3072e3a7a682c38b074637da681c39507423a7a67fc5570c1133f636b86d502e60d4429b850c99f714542898eae99ef4d44216935699df01a47db4cdb8a8215c20cec5410339335e2f69206997b108c0688cb2996f0c6c25f921887fb0c0c2d883fc996712fc3a94cab897e0ff2650c3331e49327e18784b52789325e3cf8be3a32220cc9084b9f973e2f8c7a44c098ec206125e7cf2323991d9e3b392988eaf1d5c5e78049007e154499f83892a1a301e6038397075244a2603cf5107223d22602d53b037656da5e7c757000e15441c48bcf23aa2d365a69129073644125e7c02f0aa20e247ef4a2784b6097482b4757805e15441c48589144e1d5c3168bce97c70e8c8824bcf979e3d041cd8f50979f0ea41d1910e973f0e2c1cb8f40944f00bc2a88757144e3f8c5a6c36f07222d32513c757005e1544513910507363f8c5a64a278aa20e2498d48c187aa102a3b1c8c111860aa445f4757871200bc1b5471783ee3f3a0c0c1f72965045e2a69242805f1d5c146802f0e2e045c294857d0a56143c35e85510d52430411d823d040a07740c0838b17b50606882911d04ba06043af87630c0e1e3c9b882bd144e437a5a6d10f071644a2513c27b29f91d5e2a8828d0b024c6a146c6bd0b0214ac2948717005e1aa414683970746441488e90b525e600a483e937504f60a048db90de851b3d842278f40805f1c5c294852b0b0215440178a2707460e2cada8f2b0d2206d4a9d8f4900ee06c2017c757051a14a429585810a1e1af42a88b4d0b622e7c88e90b5179e06d486f92bd2b321fec8e794fd1fea3ebc88d907d0d22016401792cb030e44143af845b0a8a48ac1bb4b9f8e2e14a429586bd0aa22f8c34894fd21ee2e7a5f1c38b25962f6e2279138969b1c5c29485250a56154488c90d1071601a40d891330d224b2a3abc117169a352435e85810a5614a438b8b4d2b722f6c5cf82b5055e)) (q (ReplayFast.packedGroup 6 0x30c67e85391f9e077429b8351054e1b5c36a82d909461b4436982e709524d5c56b83dd0a620b0468181c7037a14446f7923f1c0235cc731880125850b0612885490bc22ef41608bc28bc311ec03c8a0e8a932f1423d8bcc8a631a3423742c1897a135c93a87eb058220cc3c786db10064a22289d3510109009e0428513010a33b41288cfd0a6e0d4415386d7095a0bb4251849b02e6009c2988f951a0248bc6fe8e910fe23b62298cdf71d7a0eec3954027810a33b40ce935304a233f415386d505b21b44173935115ae0eec01391f31d21009e72a8dfd004e1fbc0dd87f10ece39ac3d98ed904f6115c2ab87f91da9146e0428513877a4d42214ccf701090af635d8edc833b02149a883bb1dba02147e7935726a210bc1ee83af07760ef467b81dd19fa14dc1a882a70dae1b5425184a9057a380c6fb8ea30d6e06740de8def247e157c70086c508de38146b984591b95067670185130d6e14e425184a9242a06743ff85571012418c70042bd810a4d441dd81c70d761b245db419d8d8a11bc5e0847b1791045e1d990bc81871044044c08521ee4d5a042c67f01123e54042807b0bc210441e691d0811319fc7ca8edd011202142f0841114b20a9c36b86d30c26144408b8e89037e38640ce87fd040a181c15e83e71c2a3f3406184ef1c6a4a5c3048eac857b19fc7ca808500f617842088a59054e10a208bc2a7010a02242f086131a6e46e43ff8e191d35022633f83530dae1b540b987211d52022476f8559022e1432044c7211d5219fc0b980891d26340408bc5351bd1022639085e101123aa41f28e1d0cfe3e5476980850056104452c82a7037e4c0c0618e3a8113021403d867f1f2a178420883cd0cfe3e5404285e1082229641538b9b0bc63b4c0df91d11d25021604480851f2a37dc9bc81dd1d3e14ac2f0841114b20a9c36b86d302e6178c7e68ebf1c2e146c1f186e50f5a202c08b860b0c1e1cba08bc6d70daa4b0c761854f0c46263c28640898cfe17842088a5901121ea408b85e31bfd045e3908117057a14c439086d71dbe15642a485150bc21b4c13f91b90ffe4c7c153856b0a821fec74947218bc2104467d453186a61b5c36a81731d523ab429885590a190af62f0841114b20af42f18ea8857b14ec2f08611054e14542a4856b0ffe46e413f8451089e1c849a982bc8a930d4c2f0841114b21b540b986a91cb61ad43578ee11de234bc2a4855d27811ea604485e1082229642f18ed281130d4c36b86d502e602243d487af1d4e3b542ac850d0a6a415a3d7c7af1d5a05cc36a86d706a6156428685351d5e0a9c3fd8e890fce39a409d84531c9d1ebe03581730f5e340429a883d089e3ba23d7c2a70f5e3a5c09e87e71cd91ebe2f083e31d3605cc36a86d706a6156428685350bc2104452c84a3093606f426e86c91752121c5d647a981120d4c36b86d502e638046f985590f521432214c3cd173502262f082a70c1e02246fe8df30a761ebc6f080a704fe1eb43e184291bca06f46f7821d1bc510a630784288f5f37cc7e687a98a6a322a358c13d0201022675b82a70bc21ac429a80890a761ea43ff86bb26711ea62f0844f07c61444307841114b220248dc92c304fe07740628e228d63022401e819303ee00f40c981dd0a22178404282a702e61ea473a8e150d620f9c731880120c51ea601e819303ba128c1a9817309361b5c25682ed245e14ec28885e1054e0f8c831880d10121ebc3ff827f26721abc7124089807a17843078591054e3a9c28d83e30f52064c7e681dd0112386a3d4c5351dae113c75345e1810a1784765472b85c20b9c2a885551d8a430474645e1a16a178433fc0851d9506760df8055033917862f08ed11e4a3bba2f0ced10f6219fc29d872b0c1a38243da91b91c721cac2888085054e05cc0e3856f0ffa201430387290bc23abc29a8d011cea473474445e18a220a9c37282a7005617841ee81c708a2501c69a80510f52388c0618e408f5305cc29a93530f511ed629d860d0a220a9c3ff81c70add1ec633f872b010a3a7c6fb802b0a76183428882a7038e499c3ff91b90dca178470b83dd245919fe042867f1d951ea66808e4c8e5f50ec761472b9aa23aa42278ee126a6114472b467f876e3fa22a4c6d70da24e2a044d1b50dc9021604480851da1147e36b854f0da617fa042c6d70da6021428f854f0c4617fa28fceb7118e0f8c1f2808914b2178c08bce1d1f9a14d48a940858112296428f80850bc63b7a042ceb707c602141b7808914b20a9c33f860b054e1b5c36a81730a562092042c51f01123adc52c87b51daa14ac6978edf07c6146c1538fcd1c4200c437287a90f5a1ec4915872f0e56045c0428e00822f14ac7e68e21095a128c24d84a926f2077408b8e3d01ce024c05c4117807a4bb415382d90da60b9c95e8e970a9a018c08b84570a9241747768e6d12f649ba3daceb70a3e022452c8d2f1dbe0f8c1b782a70ac6184c1e18d5e8a3f022475b8a590a3e1ed44698d2f1da618446c4808914b23adc3da88d31a5e0f949168e1c9a5f1b5c36895788f6b1ed40448cfb94b2178a463c08914b20dbc153867e8f6b022452c8eb70a3e18ba33fc3c31ab5147e36b86d502e614ac28f850d130e0f8c1f288c71dcd147e29582a70dae1b5436885550cfe176c4698e93248a1ed48dc8fcd1c3a00c41f28d5b06be) (ReplayFast.packedGroup 6 0x59c4d1835506a2142c428884910f621342a484bf11021b9443a856709ae1fac3f691910e324e7430d88610b4a46ba372c8512732322c430450b8a16058c44e450b8a16058c00e841102ce268c25f84d70fd6464437287c70e421eb23e3d40112051b9600e841102ce268c25f84d70fd646443f491750a16094c37282311351142e0b1801d0822059c4d187c7110e1f9c28547c7801e182c3e3856713611f9e25f94028f8f003c27e84f50b0e123c7e280af11f5142ea0088b8801f003c4d4816713460074208816310d2178c28587ad921a22d43c0c4bf2809142e0b389a3003a10440b1850b10d212f426b87eb23221e04a0088888f03059c4d18411097a135c3f4917506a60ca4add81590cd6043c23a886a889b071c0e18f2a801f059c4d1850b02c600742088a590462113400788b9109a221c465921d1179003e27a800f032621a43c0889c8a17059c00e84111346178c28547018b061b1a285c9a313ca12f428546e590aa500447246db897a12ec4e5450b8a92500c48440e190761f1a063c3310e01007600e89bd02ce268c00e80c72b4a0382063c01d137a1f9c00e95a5130100760b389a30a1625e428587e7001e007406387ad1f7d142e1a883530786142c36d835106a60f149bc90c30a0613d42ef800f06a200748a180c711e223d47df46db8462142c0b18017803a005c06e89872001142e1c4816713460d4c1a883c30db6182c285850309ea141c372882491eb079447a4987913a2464068886892f3261c209897892ab0c7437c916d273d038624380e112a91b8637093d4997b0c6caae4cb7a7fe4ff2645d4032739246e180891a93cb15244f249d5897a12fc45a49bd8a0613d41aa8351091e101c20484b70bb9234e4698874923f0c6ca9241db83b6247a4cec9a9084621a249dd58f0f3d178e23d85e3133921ae226872f0fd61fb48c8871908f621ac688842312761d2632d91b10e921b224c7c2f7196d24962a489248e43322c4ea87210682134c00b801d250e03748fe89bd131d322e390834123e92426440940112112f2681587ea97870c641a14a59ab1a4e624efc31123752756390834109a605a49238bc30252049c4ea49558a92277a468c33d27e11c8639088691792322c44e895509ea003c119819311a208c41198781923223ec06883250396487452c9281130e1d64040878112f2082c21781b72185322e8fa8bc982c625aa5e1c017003a134419e928729c1255625f889c8e431c844b595a512a92e6e068889c94b3056c0688918941f009c81446b786a60d5c35b49c58622173c37449c186224e6a4dec583286525f60ac8975a53a344249bc19304e923c688783e91f7d237e195829c8f5b25d405b88f08e5f135c4be835306a2104439787ac889b12e425e84bf097611323f7c41909ad0f961f2816712d50f964c789370fde160c4d8898f126e10cc4de89b70fce0f9446f49bd931e24dc21987ef0b06270425a84dd098e0bdc4de89b1063a45bc9d2899c938324dc3f7898f0b0615244ef88df8576237a49bc9550fde13d427e81670b0e327c468896b056a24da4dbc4b51327132426e49558fce0f944db47ef86a20d4c4c783c309b60f244c986d10fde0b5c8dd895511a1264e1a88353131e0f0c21683c9003a51642a48993110202c47138e2b0fdd2646263846e931f1f9c4bc49818a92260249fc6670d91234e45480d11245206e26384708fcf1f9c40d48c7896a228626384dc90df0e5c1d683a321f9206e1a88353173d20061c583951e75178e26685e28ff30e847a247ef86aa0d5c3f7472f8b060f0a2a4c3e50e5e15241a988010ff20e2c76348018a920d4c1c58eca8ff30d4c1aa835106ae2d343f7c4db09b212c22a4c35306a215242088b4c8fcf003c00b8eb88fc70e6c1c58f428cff19fcaa147b5898645623d9c16f02e21dc23d4c32519791cbe1f2848513450f962f083e48bc70d4c1ab944c889b0d4c1ab88a1289a22d21f5c0b107d50f9622685e307ca1ea439787b189ae1fac8c888330f5f550c229932a889b0f94365835506a2125425c87a909ae1fa43f591911066550c9ca932b1c1602a42d2840d089a1efc1f089868f530f942a489a28e5f0d4c1ab84bb097a2674a2689bc8bc726c41f28549090e268a2a4c5e309b615222f1c351221d0f964bc841106a60d441e187af0b061cbc28386d909ea198420885e306a21ea443d88610c960f9488e47a9801e007420885e30182141c36c84f50cc20d443d489910c96178488e47a986a202c41f28fae8e5f1cbc3d445e38966178a3d7c4110e5e1ebc2f184b30f53497c3d447af930e21a46ec89a88f5321bc03c893e8e5f10441a8835307861cbc3d485830f5b11ec4e0842328711ea6397876788f6121c4e2472f88220d441a983c50e42178c24a813d28311cae1829191106652bc9ca4721930e1b9620c88688db7261c20b89a88d6f133c6da43e587ca0f8c4ab467f9036382a2f1c35506a2504420385a50152255a2f0c44f08a254122a4c3511d663adc26c918e8a370f04316858c8a2713bc27c85de8853039404142a780a60a9a160c5170add0a9e014942a833b1adc9ba40c3877e14a43f14089896a502a042c55d0fc1009e04480850a6e1b54368819d004e1aa43304027810a144c06183af004d030e7328084804f146c0138429010a33b40ce93530c8e))) (q (q (ReplayFast.packedGroup 6 0x49e2440c51500aa06fc69a846919b521ee015839f00aa508a43ac4f9048a13ec27785f690d70c44ac588d72376170c1bb43998aae46ec2cc83988d171a2c96248698a9e4a32430c071070121562cc855906ed21469118666885301440128428909b03b48af814e90931a2c363482585f247c2007c00f19411ffe00791ee8ffb003c8c047f1801e36623f3c00f2b211f1e007959486e3003c1b847bb801e55b204ec00f01391eb600794dc8f1f003ca6242e9801e0ba23b4c00f1d0d1d9e00794368e47003ca4346ed801e52da367c00f1d151b0600793c08bef003ca2d45c9801e17da2b8c00f2859145e007940e8a1b003c2e444ad801e5032251c00f249511e600786ec8733003c9064377801e1432010c00f00410b9e31493048583133434486fe857f00fc1b342bd8c8e49d2146cd8324be32fa0d4cb1524be2b7a0d1c55529f9020e36787231aed01be93f82c080db36b463985ed1b4d014e7db8c5a809f00fc1b5403b804e3a1401d8e090382013c036806f01063b7428b81a303523b2c9798e73075a014c153819f0e523a6c40292590ae214ec10f8eee8353009c73e8e848347009c74280831dba01b4037803b1c12068c8e88e7d1d95068e0418ef903461b0476e80271d0a00ec70481c11d3647344248769074a477c75b9221269239820d1c0831dba01b4037803b1c12009c7428e7d1d9646dc03780271d0a38240e08fdf1d35020e036806f004e3a1401d8e0905b20b9c0418ef903463bd413886c304ba32ec4a187f1089e0e5c74d8eb71d9614a468041a3801e020c77c803b1c12009c74281c100521b5c36a85270346143473d85551d96509c74d41a381063be401d8e0900da01bc0138e8502ea3a6c14187f11296096c1d18e6126923ada041c00f00da009c74286d70daa0b64173855106ee00bc35e87570a1a3bd4138825d125901be35482bd06ee1acc77c406d81060af401d8e0901063b74037817500da3b2c68080271d0a00a40e0827b033a3bd42998eb7074a0e1417086d10da60b9c0978e7305420a9c34887271b0235fc3c79275057d020e037817500da3b2c68085270f5901b6007806f02ea1b5c36a80831dba1554036850c8107009c742803b1c121aec73e406f84f6009c742803b1c12070417082e71d360a7c14e92f30105013e0138e85007638240e082e105ce013c13d806f1d360a7403a80839d964a643b3876c80df013c0138e85007638240e080290dae1b5425182e100de01dc03981a9034639140b08ecb1c2601b476e83990a7e2d649198aa880db009c742803b1c12070416c82e70a4e14a49908ef51a5209745b6404f804e3a1401d8e090382128c254804f00ee01cc7658e7300da3be423c828508c22e12036c0771d9638240138e850dae1b54369855f1c261a8c14686a91cfa3b72027c00f009e005436b84ad05da128c24d8e9b01063be40368ecb00ea2f3c9178e73005e1b2429982811dba396475b406d81063be474d80271d0a00ec70481c10dae1b4c2a687bb0eda4dc486782051ce601b4722820919fe3bba3ddc0271d0a00ec70487678e524f92041c0271d0a00ec70481c100523a6c02792490eda1eec394828305d60b8404187671d9601c472280e91da23c94777822b0412311a3b3d2b11c110dde36a86d32a99029e5b48b6b05622dda01dc7c71d361d9c01d804f00d6019c7658e730a9a1f7c3b687bb08b60dda01dc767014e009c74282d90da20b9c01d808e8f8f1d9c05380271d0a0b6436882e700d23e6c01dcfdb00763adc730826f04b617845bc4767814e009c74282eb095a0b6424d82e70f8e54d40da8e6104de3a6c12d959900d2391c7158fdb1dce080c2068a911d6d04ee27786a0814f009c3f388252a6a3b740538ef90a7a2132053c00f1da21b5c36a813b1d3605d4acc87fb0abe143471587671dde14bc29d8611014e3ada09dc0271d0a145c2a086bb0ae21ffc3fe91df0c0e48849988e61027639ca426c0271d0a145c35d85710ffe477c910813f1cc1209600787e7004e3a1436b86d505b21b4417388251d3606d446288491df21544286852726422e8c77a484985c20b9c335829f244d2096acc8e470ecd1f9e76887e707363ada3f3ced10fce00fc1c88e791d951f9e1d38edc8f8f009c74281c1036a38245238e9a8f5b14a48a947679dce3b440138e8505d612b416c849b081638ac10183e703ca2ffa3a9c31b0e5f0bdc390d4f1029d1b968f4917704a51b6e21192188d6f1b4445282ee8bc70cc4aba454985c60b54137450b8b1a154414685888a0f024c96c43e582fa07a21a8caa7156a0adc551400f87ca0d44007816886af0c74aae435382064d8a1a8c35102ca268c1a986b70db60d5c18e87670e5e1fcc38e952489a30c74a924357934611ec4e5435386a60d5c2688db502ca268c2f187668a070cd4093932489fb132437f4351801e25aa00bc3370e09003e4348163001e08b448c816713460d444ce835102ce268c00b85e309fa22a419289d511a61d4a27ec1671346275421184fd06aa22d227ec16713460c94068815b22ea1fa421184d6802f005c4d844f586564c92247c42306ab0c9c66b4017801e08b435483510a0613f427a850702c61a6c00b858717361bf200bc351001e059c4d189251246108cac68439002d0d46119800e803b12f43f7400f801e123c0b1801d0822) (ReplayFast.packedGroup 6 0x142409786a109921c1431289b6915b22b44ae82a9128523160ba81731b3625d415b88da803f12d48dd862b0c524a54006923d09fe05d40068015003e05e40b9801b04de04fc8528d9b23aa1f8c462494788362516a80946a81c305944a2958d01c2232449c888481c32514188817702e6086410185a50682059414286d102f2038c11d82ef067603844d3494582ca226447b831b22cd03864d18899135a26e4aa484c5123e24543ce80e1129d24e618d9516850b327c142432f82861b4419749078832108c4c64905915223ce068919491bb055449548b382ea0c241a28e9b1d32466a444c17902e60c34137415581ee22240aa893d090e250a0aac88901ee055492f89d082ab121c0aa488982ea2224459894508f6271c154898312bd22ce92f8934915f05d40bc91c6911303dc4e8925f12790d4e9ee84dc82ab277492f894281ef05541a980f702f205944d9888913464f5c5d148ad856e0ac44944889948e317a1a9c17501ee055462082d1270e05945d1817313660bdc1a1888918bd05560b2817501ee0a144c18ba3115a22bc0aa830d06a6241c8b3887c915f131c344899c915b05d407b8285130605cc27f801502f222b434493f10d8e0b442c1826f23aa04e423a48ad82e622b44578947055e257a457c2af12c122b64708173128e237243bc7b513a6053a3dac0af016223ca0aacba305ee05e40b9826f1522040c4f188af12be05540a6435382e6251c49c40f786a626cc07b87b502ca322c43b88ad1132245443294f7133122b617b94ee90ef0c6c18c816511151ed645989c313ae21dc48289531286097c154875512ba059419b88ad021e1ed243bd46510ed22ce15d82b7116622dc45f8953861a2a42459c8d928ca212a13bc17902e609da1a9c0f7099226cc0b28285003e00549e6813717460bdc4598353028122ce0b9813f191209d2446c6090c5d2226323879f111209d207bc88d050a0bdc0ba81791366254c4e4888313c205944d188b31272130c4de89951d1e1d1c8ba94f702b203dc49349e192c20abc470493993b6461449c8a9092a722344d9828502e6251e93a8647174209d249cc30d1215223627f85090d42254c4a3831d111a270c26089dd02ea05e4151829f021e0b4419a8c41115a250cac18158911b251c18e850909fe1a840ba8179056e0a8c14f810f05a20cd4620888d12724e948b888fc928f142427f86a113c205d40bc82b7053e2ffc4a34953997e254c4ee89c312ba19ec3c449538562257c4a98cd78cde1e2265fc96105622782650c4c92565322e26493ec97ff0b446204b9782862e5a5e7c4b729712e8e18d831711212e6e25e86f8972f1b4c19e919a96b31e74aae474f8e9e4e32554c7471a212a9e08788de952305e40b993bd04e1296637c860f09ad291e52389dd0c9e2512523c6510c96250a4f2c39d242d0cbe19789e492eb05d40b9897493cb0c2c8cd49d5820e22fa4cec50509fe1c0c4ce86fe929f05d40bb8015003654bc06d822b0666253a142c167050a26cc49a81651132259c18d82ff0686097c3cf49bd89664acc21884a1099226f420580a9272a46443cf939f137126f62d2889c91bf05d40bc88de93470c6c18e88b2933b0cec30149759b3622fa4b6c42d09b90866006801b017e563410c428582ca0a124a6c4b5256610c42e693b49293059c4b3444b88963f92142c935050a059c44a82b511090a1649a899d02ce0a1434593f112ea272c4b6428582ce267449a84b50da2003400f81730036268c142958d062203048dd919b021a169407188c3055225d44a480b102ea05e44a68995053a26a608788fc9293383412d8e10850b268c0b3817502ee26a44de84c50652272c4a48d110e8e45d441d88fd1c5e094c14280cb2912244a4e5c2a9129d26f64b982a912c126c615582b5129126a64d18167096a05d40bc829d053e043c09e823d13521af431486e6935305d40b98d9b1186238445b831b098a56a4a0049a382ce05d40bc885d11060aa418d84c510b60a74087897c933b059c4b3893505e60c544c3d4f11a2125b64b68948930704bc96f433789fe05d42848179053a0a8c19b86a08f1b096c3c6922093030b4414e4979815e22da4b5c5bb12d61c1424a84a123760b542d1496b85a20b748dd894b8932168a496c69910d91c1e2fc8706924b154c97a492394de107620f841d151124662118c1c921b10e421d83bb081924262118b268fc721bc3f1890390023cda47dc011000e030247ac245278523c6122827291cb1b2c3ca48d3863653bca8448cb86360bdc8b748bd83ae567a45cc52723810e661cc8702826311140988472916b1a643498376915312fca84489d85f25332444c103172d21b626686fe8f4b0c3c375439f899212d438183990e09020e1cf80828a3f00a40db80550f4a4bf2111c2170186153c2b1801b02f2003427b85051fc6088c28f886d11120d1c20482f1047a0c4443289a7130645fc4d9488985ae4a4405f486d82ee05e400d82ef093a12bc771840528b23a844c1461d80fa21b210bc0c30a9e14947f182168447088c11d83310c0117fe046808b0041085e2cc854f0bfe4a7c19d851f0c3a149410b88890bb61af43298703013a12948cd45db8dd6125424e870323361b3a10bc5db0bba07f40ff922923361b3c3818495042d22260fe830b0479221e1c98425246a)) (q (ReplayFast.packedGroup 6 0x47e006811e8ae300343f34517801a1f1a1b8c00d06e1143600687ba813b003404e4509801a1eb2282c00d0ed113fe006876689ef003439144ad801a24c223cc00d0d9d0dde00686c0868f00342fb4337801a1722142c00d0ae109de0068516844700342864209801a12b2103c00d0fc1069e006847882f300341bb4021801a00820bbc05f253505d6179946682e7131c8e441558636227207bd0a701ee43ac0db8f5281ef07140dc8f3081c30c3c33240db816e4fdc9ce401ba7fa32dc8a083a51ea100560da90f0801b219400d801501c2003411789b9063a22b200fc4c72565006e070800d0462259a00ac0e1001a05dc0ba85f9067608ac00a801b250e036a006c00d003e26ca006c0e102ea05dc0aa817901ee069c006885d110621141a2822d28e6213c41887a6801b05544b381a7003e038428284f702ea00340b9801b045a177405f888b21a216c447b41a781ee05e40aa80e102ea05dc438897113b6229c1a2822d28e61d1c46240f782aa245407b816312e103de07b842302c6038419c814301ee05e40aa817512e6230c25e84d70fd6069c8cd8935036a3a6a0d3d191047a007c1868d1111b905e60aa8179172e0d1c4b3417982aa03844d3820710ba0d1c0bc822d034e268c4254207934e03dc269816901c2007c28284f702ea00340b9801b068e05e41168e811d32177405f81b5111505561a0823d01ee134c1a08169115e254c19b40f78c3a007c07b40e182aa082407081670c39038607082090a0a13fc0aa82230c02081c4598277124e23840cd896084ef09dc141828124e2058c3da88a684ef216c488848f12b5088e00f822301ef03dc4a44223841205540ba8173068a0d1c0bc861d172e129438282771bd63a94111944684ef212c13b88ba840f081c104427791b21ea4442420982aa08ea103c0e1068a0d1c46f8175027a05cc09c8889040e466c6f58285117d081e0ba81731cc230144ea415581c208cc4b3820701c208cc00f80f702d22e5c1868154840f26e407082070466259a103c01f13664e7c3cf88332322007c07095432656040c323827702a9038600f850509fe13dc0ba8509116e1a6c44a8345068e23b4070887d109e211442986cb06060c940d381792336220c74d82070412216c55386f4834f1b2c427800d02e6006c74080bf1c4e2a440d3885681c322dc28484f70a0a13fc34d8895068a0d1c07088ed9c8639148cd4895916e007c28484f70a0a13fc34d800d003605a405f80f7112a2174476891301a202bc7b748b7916e058c4b3491582c6217245bc865122a45a447b43fd88460ff2448d1751151222e45b89790b623f1a3dac175112222143da888a9347007c43e8179172e038c42285b1064a213c1168852803f007c432432186520c84696499fa36e532a4cec30b06e126660c487fc852b01a401e8535141d0a3e14a828f05dd265607a80590e11034e02c809301a5092e12593e0871f0e3c8fb498d8382379a153c2a7038230224c3c065104d25d6342824d054125be36187570d91258e29385250dcd257e6768408833f017c0cf42178c3e085a4aec027283920060a191868ec70e5c4004337866e1d8a4a7c0272a69250e0138e528263133c098470786761c1a3c5c32b23d50e4e1c9878a8a47148c5d242e985ba0ba249ec5c5290524d60138e84834f07940d341e78602079a103c209040d0a1e18f828692631b44a8a45f7866617da0cfc1bd033d24ae19d95768f770ccc3dd42e585ca38ca494c1f9279d2476162930e92170c0ca42490786222472174c2eb05d1241626688b50e052406266830b06620e62475c24d0c890e661cc921291cf108c5da48db86624fc246ac24b0242498a0bcc17702f21b4c19882ee91931b44ac248998162255a43dc33b05dd1fd6291887a8f6b17b40cd90f48d6f0bdc18d84bf131e0d0c07391788bbf0bdca33421985ee261a070c91501a2226200fc01f0da2003400a80e1062208648cd814328aa08cc35b822d2b1a229470f890711922214197c0b1120908661a287b5067208ec070831102ee05cc2e7821904050386006801b017e007c4cf88d50bbe03841978423134e4a541878935115e272a197c8d5065e177c17b80150036519c4858b9701920c3c47388db0fea208246dc127055223aa197c5df065e08d440a80cb0672487ca0284bb133123561978966919b12f4a0248c5a8022402456d16711ed177e3da832f8da20c2c1a2919b114a2332142ce5f04b63a02070c6d10a0a13dc14280e106160cbc1a2919b093a4f7c2ef862b046255946ef47b5803e05a2070c8ad050a007c368823d046a05a40a18339250e466c18780e111ce22dc15a88ec81c31ed407088c912c60ad449840e1846a0ce411e817502ee106407088c50c4a08ac0658814918b05d40b98f03137e430a070c8c301c20c7447048ad803e01e449e86b712de0ad446a46b7803e05dc0bc830b068a1adc46a48a1897e487243bc2fd1d1d0a1603d801f027e0a1445088d5119222fc17e841910ed228609f8285027a1b44450830b068a22948cd48a182ea05e411a9263066f26c449582af12510a160bc817325c5038646a88c3116e238417a9498803f25240708285066e007c456433781c205d40bc833705a20a7c46d829c866f007c14284b5237618a431588a1066e04f4462401f861e007a46dc28509fe) (q (ReplayFast.packedGroup 6 0x23de5de8b5f0f522aba43cc879165d217e6e4885f166d23ce47b87a911e524be2119528925b376469f4927898a0c6c3b382f9113a317c1a185b50b521e7441d93bb27aa150c31987c0902702c447447c18bde204c3e04917907636b49ea8b22922b0c7418b8d1e92271b548f6491182020082487c31d06362cda485c2f906861e7c4198da728da36123a9c31b0ea5202e40587c0908f211c1b5420f841e2652069c20f01a51c3e107870e800b083c0024715841e1c52384c20f0e111f0610787c089db083c2764713841e1c4a385c20f0e152416219899292030c6c18c8ad491f338bc6d648f79902376463548f39662376458d48ef8396242a476c4b3085a264a474d161272923861e1855d291d23768f4939f190d2366a338dac916f0c5c62448b5a8ce373a458c319190d227e20c8d8491375004aa28c0c912f369ca328c18911f108c20c8d9290ff135c25e8dac8ea70c5c57b46b78d6e1d4a43ccad51662123c59b48739b961ea4641485f990e1ea46e746878d0e13f242cc311073d211e0058446908b0c748b793b68f5f544c3f547698f3e2092360c18b04e119f68c88833041e0c14aa1814f28da03d4016925289eb0ca4366917510760a243c8434f8ed24e7a1a6cbc926b50d2e3aa883f262623f4335810f09e90b261b19408841f22d4243820f135d0b0e2218178841f0b0c4dd820f11a219f2107c89b116a12fc1a7834d041e1b2c18284930f2e1d4441b9210841f26d445a84bf059221143f5820f09ad0d26188958d06ca401c29986e8859322d425f834906960b2475a8ec9041e135c76787eb075e46443e39351029e3b9474181e50d820c44ac686e90ebb14cc1b246c1916a1214477420f8cfa054c45a820f02d21d7436088db096e21e420c89848ebb0b0c4dd467d916e22d2161c2c3116a121c4d742c391ba22d425e834f069a504c3f584d70d9a058c161867d112e0ca43ae848510bd19f646e87af02c6211c1a7834d116a504c41f84bd0cd64c4c37b889f064619f2423c8dd116a0d3c1a684bd11b21d44a0987eb0d861b1c380865b0af6003443f935b003a21ca161c8dd0f5e058c45a834f069a12f4a098755107e0b0c17e83010dee19ac361865b111e23a4717822d10b11ebe1a6834f116a12f43668797106e1ebc70589b48f5f22d425e834f069a504c3f584d70d9a1e5c41b883f0f5e191c995884711620b0c24286f70df225fc335860f0e0223b2423c5a511ba22d425e834f069a504c3f584d711b21d4418581632362483c43f935b003a104c1f38847029e0ca417e894111c224ba43fcd1112651ebe2d288dd2b5622d41a7834d0d9a12f43cb883711b21d4443f88ed2a3e25bc3d7897e90ff22d425e834f069a504c3f584d70d9a1e5c41b88d90ea220fc211860f0df20b0c908887e91db0d341a788b5097a1b343cb883711b21d443d789d8916323cc458832911d923ce0b188dc91db22d425e834f069a504c3f584d70d9a1d7443f48e1869e0d3445a9413107e12f437b88df8cd61c0246ec969116a0d3c1a694130f3e134243cc8b5090e21e246cc8b5069e0d3436684bd0925233e12694428dff55048d8865b04ee1a3436145db8da2559c8d8830f0cb6125c24a85c70b76176c23c82db0c8a1bfc2fa8276918b1a3434181789187166c8dd48bf8be225aa383c69d0e0d22ee22e9102912f121444b48b788f6266a44fc47b113d22d610789a0916717d449648af8bea0b02435c33d243d083e107886a87d70a2c939420f87d6083c4bb48ada9d60e02107c489041d21d6329833690cf01148c1477d88ba4c4a107c165135e219c3be820f0f391df648f889a841f226c1a7834d041e2544345877c841f226c1a7834d041e1df64dd88750d9a1efa107d1751baa266c3be82c127e2179c19d891701a2083c0cd88ce914f0dfc1c084ef000e0da2449c55d04f121c61b38365000e42e242cc859121e0344447482386760e7a33ec691112513ae12294ce89cf09149eb43eb87d6059444d43eb89ce0fac27581a712d10fae27384eb136e1044216898510ce0d241a683eb28d513ae4dd84eb130a219c27384c50d9a0d3c1a6958d11f24ca4a0044eb90ce0ca40b3951712d1139e4da886b10e213144dd84c3098a21ac1c484d309d6139c45386a909161f54411867d1336219c9f88689067639fc48b80d12015229e4d782b11336486c4a84895896625b2445c69d08e922260ad8885a2ea220e3ce891e8ebb0d3c1a684930eba1d440ad80e7029d21f63cf891e90eb13144dd487186360be4365834f069a51e4249486b82ce25a2432c5af1c15217663b80d1164d147e145851e90b7095498641618a12058242bc079152521567ac81bb21e1214e05888f32a11213e00e884ba36621da422c34d069e1e523f3c5c102f11f86a3b95368f331e6466e86511bad189e31391a68f8f0fe4803472189ae12f425f84871691078e16581e30e410e66198830b096e0e623ddc1d523b11ed602392ec8f5b073c115479b85b646723b4c7a30f361e7441d831d097a296444e47678b5e2272391c42328091bd62a88fe3005e146a356c6330d5a4b1a367c52d0b3605e2006c00d13390e6600683988d830034480469b801a24122ffc00d0bfd187600688548c03003445a45f7801a21aa1cfc00d073d17760068874810b0034042400f801a003a2e4c00d1cf5) (ReplayFast.packedGroup 6 0x15ec2c08178925f10646c7416186720582496c44308e5245e34188dc922b3d4480080e51f7d243ea0b893c9217128c9774907883e10646ad401d897a007426b84231b1124060299448919b233465346458886191247cc12f217d223e096888e91ef121c6a345d58baa199246cc67709d923369dc8d48916f121c6c548b5883234f2458c487160d227e20c8d8a8bc74e9c9f185e2912f19443258aea8bf317e4988488f8246008243fc2a914091e3e3c7823301dd1e3e077822d0fe6134c542825f2b1a123421c878e8fe7058c07747c9915203449bd478f950a23bc06f90008c2f108c20f8d70891b24bc4478dc281df097c0778617091a4a54187878f1a82331c15b8da88f1f12d42e686e708624eac9ed8653129a4a2c022836b0b0618bc19b8234891b12343c78a851a82243ca8b8d848f1f097c0778617136e12d4312862b24d646ea30bc61704be1dd6ac6823c8c2f369c6a080ef150a1e3c6c2825f01de13246a08a8508361dd441193e90622179ca35874d0e32185c60c478f9b0a545c0b2890e8eeb2a146a087751202545a3bacd4104be03bc25a8a850472241c4589516891b0594077cda502d21dd46a08a8501de0c744a040ef8eea12346a080ef04be2a146d69295250e0bc460c88f722c91dd612f958d0919141649e8178891b35042468a85113e177a246cd4101de141424694ed1b59123654288f3018a12343ba80c9113e18947df47759b2e22c44908c288c7f11e4ad14505845e2a1412f8505150a121c44b4505913e235c17b822f091a141446c448d8fe6106458d878f18d503be6d28a8501de12346a6934505ee22d2246c0ef04be2a142118d41091a1dd44668dac891b563421185df0846365ca3591910fd621fa077cda70f92097c5428d410c7e1adc59180ef11f222da077c2f7084623cca27874d23221ce43cf80ef0686032c18b8821024e2fbc2468d0891f3032492393db0d0118fe6a087c902d20bdc0e7825f06222a1419d86d1028623e4177890b0bb2465c31f91910f3e0d0c18b8da91a1e0adca0d8cc68c7f18fc0e7944f0152080c29a82650cc9242e6c29517128e0c5c06594311a1d23e646b80c90d02491a3e4cd41150a1f2460c916918e51f263e488b7890e36a23f9c901131e545c58d47c99a822a1412f958d1b0a05a4a6888b72a2d1dee3a080048eeb177c61446818d020272246c2f5084602cc2d9877526b612341f687c90e3a1dec47c477585ea1fac3f987750e3a23e6a1482cb2ab9190632080fd088d23762ea85c302f1225e64195271b2922462af86a690f3232c9894671970a2f043388bc48fdf146440546178b66185a3c7c4bf05ee234a331c8a922ea1fa425f87ee84bf36ac036c06d02ce097a2f5c53327f113fe0338136865f1b0c36486f50a15097e036825f09fe350433182f9150a0594487889d18be0d0c2d285190f3a1e7c8c893952a86245c05480ab015a16441978da7256610c4a63432f921e0d0c3ce891722ea36b441d8b230bd638bc47e9313132e033c07a8633065d198e17c8a8502ca243ca8b889d18be0d0c6cb8b1b131214643ce879f098a232c8ba919126261be40ad8159272a550c31985430b22033c06680ad0cc513fe27f81651a8236a43c7831b05762aba3c7cda90ea7192c62f44ff99161a2c9f585e702ca35043a9890b096623b44c9841105f20d0c3d087191b4e18646b285691761097e0368a850476350412f88dd0f3a45d40b288ef11f22c8a1a7ce670799097e5428ca110f231ca036c25f068201b212fcda502d235044968a850f1e097c1178941063a36b212fc78f1a8251544968a8504be0d3c8b39465063a373a1a7cc27069e30a212fca8505f2097c9a2889128ce21fc48a8dd10fd60adc66c830d29c5097e17c8a85268a2244a33887f122a1fac27f825f19b11e3e4969287150a225c369892d06723504a2a8891062e252492380c90aae17eca208d1d293e0adc3c78c9a9293534468748b1863a22c245bc319116d25068b38c18926b1044205480b90164b0a496c06d112223de18c8c7291230be462f845326c521e6a938d8480db01b46a08231150a08b444b48738f0a13b2331c0f5065f1c4c2764287925a0072036c06d1a820a1c0b1832f1b8a2a1403c8cd30c9a08cc7d08c24865f2a141198663090e320a143c6cb150a0cbc03c8c7f19a60bfc0b18b2f01a208cc61281cb28021d1c8ba82872a12094c68d84b9279a3722197ca8502c60cba331cb23183251a4454432f8466217c1978bd91f425014323841f2a3e3172197c663083e0cba42fc4bf1645198e182866311521d548c8883328021b7c60188498c8e547a331cb11158a46b4a8f432f89ae50143f48891158901b61978d4102c601b46d28a851646121c439406d82c62a14331885f10f20ca4424806d268a481a424cc7f2a92370a206cced0819198e542833100fa037c9a288ef11d202a447b9001087624d4a968849279a198c2bd933f092a1284950840c91ef23dc5df49359fda226c0dd83c11e2924ce0e3958691373fb40de9004865f0cbc44d8d4091df26ac591489b950a058c119893318fe3644612889b29a623ba499c8f3164626ac44f88e89263312caa2492d8fd64644aa248f3816202bc606471f897e1c7c454432f950a23cc6e18d4d1902364c20c8163065e2cc2479ca85125a058c4798dd91b21)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde432e837702f2074c2d185e72892297c1578a168b9f134c0298169025242b4267801d08ae08ec19c8161243e10e44d181890216430c112821d211a412c8a290e9036a2ce2284c98f151d0cf6468816885871804436401d89a600740b440c9863a0c5c580401d803a08bc00e82f701920b0c284833d0b9e0d0c3ce879f10764644a3588b7096e513c05482f7090e36fca4981290cd607b449a9466867b142417b833d0685142618e831918f90b0e064801d05ee014c273850906860b0c19ec79f232220cc8ad848708a652a46de40c9803a0bdc02984eb11a2313c1a188d1293613ac62780c90ba21e7c8c8883322b60cf43cf9191289e02a43ce883b09d6313c06484110baa524c335812903da25c420545d585ee325c6e0433d85ee519c22994a91b81032617b834305ee1e7c8c8946b192e363200ec01d0192121c17b8db71b7e108ca3340c9819208ea00ec23b00a61754275801d12a60bdc19e85df08460d0ca3383171a31177e6dd939f1b710cf63cf87a1232220cc39c915b08a652a419e84231b71007617b85df097a0c7400e86db0fd651ec6c445df9b1e525c68c45d590d608949884509862e0c6462340c990d60894064433d867242b4094921f0a12032c085955902810b0e267833d0e06032445185f10c01014e0298a6500a629141798d1123221e7c1548a57105e0b0caaa8a8e80a7175402985df160a344425f8747232245d43f588a909ae314c211822f1a89177e2ea805324be352447b88d11a96213cac68d3c8bab014c65344ad890e2ca2029c0530baa12b415b82f7084636dc688822f232231e43cf8bc28bab014c25685d5090e177c6df45d5895a014c90d848705523452256c05302eb121c6664135918612b2029c05302ea106409a86b715c62c64ac6925f165504d62ea813511a2180c18e82188c07563449741358baa1064211841124be34446c68db90e8e160c46885d110763704a4982a90cd6345c09a81ed0d89175617b841919822344ac68cd1199e325c9cf417589a605d40b442c3899a4f320bac2c300a605d42ea85df897a1ebc26b45d591a20aa468c8691026a4b744b883790bed05d60ba88d124be3702161c6b715c617543f582c28bab1adc5719191106651ac660958d05861fa441d8ccf2952191c4688cd1097a0c744e786f68587135c25e88d119a1014e029848514dd0956266870682bb266c26b405389a6014c0b4414381a2314a098c4871ad5014e0298131167d014e029822f09a605740a1958d0869050e029813102ba050c09483110b9e0b0c12a82cf09c6125c25386ef2306493c4e442c39392465c25b936503da493c433840a82bb272c098c131120e107c65a925f2b1a35b2098c4d302ba10d4ac6805309a6057421a88d1045e04c438889c3058612f426b87e9107654444a386f70cd61b1a161c57d0aee1d5c310926d127a0b0a1a4d1d5051b262c0a0415d80a62344267815d045e0d24ac689c1138a125c094926d08e219ac35e93890036269a0aec13111a2270c25e84d70fd620cc466413191a20572029c053167e014c098828d2b1a17544e48339059e487a2eac311092e110c37585d523750b3e09484cf24da224c238428d80a604c40a1c86b062204a4267814310421a4c34c869d04f223742388497088a1bbc16786650a6a21ec92b898b1a4104c620e84d30262057624285df051904c621d8129099e21ac19e921b0e061a6406489bf099e11c424b82250c064a84271813109e20dac8ab413189c633a41b38b4c80a7014c2428d3080a7014c468841d2b1a199c09484cf0286073c19c921f119204c40ae95930f5611c2098d1d1130609e427d868d0262093a333c485120226aa029c053083b10742118d6880a7134c21d89d102522754267866708ea565c238868d12c2125c2538445080a102c05e8161230625bc02946678252133c3338013000e058411d49d589a610ec26789d10252275419c921f01ae199c0ae84710cd611140b089d7051a12f400e92052775275e603803f1699199e8ea91db09f613bc34686670d7d27564a8848500a52746344886b29164dac0aec15d08e9272e24289cb090e32ea4e5c48724be35fa4e4cf0f090a177c4d5496da47225b24e3c4bd09ae251c93b47119946497c69c46c5825249b44b886c508861c4420249c39962497c6ac49bf81924dac43549bd824604b444784a32ad526ee527925f153d26ce24289b29373292492f8a96936b290492f8a74936728c453b835514e126c60a2955e935f213c58649ada56a05024d3c9a7135734ec63395271ac5269e25e91a92929242e48580bb0041268e544841714f1268625f89f690f71b4c0e7887a90ff268443f8a0293430ad41578a3c933b3ef47a780e51ffd208623a948b26d620824cdc48722d5265ea3087048b97172c65686511aa9172e327864b195d16fe19e85bf0b961a6a4cac5f10b45263e54485ed146926262438a8a930b121c52d497fab2647444c14979890a29d24bbc48513e525ce2438a9c92e3125c85d496d95361944525496b8b4605e24b4c9f113f63bac4fe4967890e27ea4b0c5d70b8a05e24adc2070791242e4858020881b4e8c20649338d3e1a5c7094855926621524a9c65b232d1ffe122869f0ffd254621184191b11014e30280532289098e0138262929347640f683d91189251e1938c429283) (ReplayFast.packedGroup 6 0x52343f6873901e602a414883b70a3611c400a849509421032148d04b08a6451a127c4eb003a08cc0e4815702c6037c38385650ace0d1411983090426181449e824f1bc652b40978935028211d4270829113161b04499424f90aa30148fc802703f207bc0fb852b2576161c17784fb12521544097812d02464b4c4a9824e8427486c2f18855042630122b3c163090e24322b2c2330ace0d142b2470788461a8e2438db68acf24543d58f508acb058c4738707099a486c38187050bc61a64a3092e512b513ae00e8233083a134c21d81570b1a45040b180df200221742b285670ad213ac63146938d4611d20e4c01d02c6037c11984d3087225e40ab834503922544800914510ba0a1c3498ad318f20ca435990f2933713ac63c4999889a3d6234dc3310d350cae1958912931f033c066871292f3055c00e84d30466058c302843912a20cc490d85e3128e13c49a0895a92bf11b40a0495ba1d245040de86bb1219254e8ec89990405013609c813d009a223a4a3c60528c24fba49fc1a5118508a611482a2926b11d42af92f112b5222e6f194ad025e222a494c3790aa211d23d5c1f70f55163e279858e922f107c5ce4565921a15945ce490d96c61c7c55a48c38d3e0a8a351c4430d4521ee0e891d88eaf1a5c0bc469588861a520d9c1b308e11b8e8e89389054504ce099824a8d2b1a5c4754157803a08b40ab453181a231ea143cb2d01a231f20f9c2870d91055e00e88db0612134c11988a302ae181446181f30af617dc29886e9122e1b0a298c4990ca61b8ca3a894083e708cc46d86051186563421c80df11ae1b4448085890d8613e42a9865b08ea14c49ef81ff068a04f4956812326ba377c0f94531892e12542984287878623341e54157803a08cc46d860511460c242698707050e24f42eb85630d2a104421d83b51282565c3418495094212e423a84d7021e1fb40ab87190c36169448681f7017a26f234ac01d0466236c302893d0bae4ab4a56869512821a0caa0887b180a07e40fb895e8d2b1074494869521d1175e95686c70d9252b4462853500290a1e00e88db0466228c38380df0c0a134c21c89510bae451480084d710ba1d5c3f68693255a1c64a56828721d2158c0dd861b1ea216bc09e9503188924be497844f08a204fc824492fa21604fc229903a92031a340178588919b00fcaa34015802a06f40e190aa9193070c0da90e6850f43a414381bd2281005600a90ca9187235c363918b0d1a231446e85f703a6252a0afc96102bd228e0b1801c9127128c37c487b877254f20abc85d02ae2c9a2ebc4bd097e2d145908dd916950a1e2eb82868e0f239c383486789de4162410cbe30ea91ffe99784748f57070486147078e0e1c7c5ae42878e0e1c7c5b28b67050e2d6a3abcc7b0e3e2caa388d18b127d1c1e55c8aa106aa2aca377c8c50d8d1b6e9118e368d2703442f68b2c8ccf108c20c8c6e8baf108c20c8baa89d70344594433daa22160c4bf4053915e22fc0bc401d803a23dc19e822f003a299419e801d00a6134c0b48339215a178490f810b1e46023401f843b0b9e135688784512095128e18285d6867b134c0b4805304760074a4d84d3067a128c27584d50ccd128e00e8a6500a608eca4d801d09a60cf42514665882e0d522f0c4cf025205822e7c41f1a61135633585cf09aa314c6a48d4b060a0c9c37b85d797c620fa2e7c9c71a95128e6a588b5097a34f426b87eb232255146a44405884635120a1c1431609062e1e1803f0795057e186918c81bb125ca37401d89a605a406e833900a6487c0e7830d025242b426781610312173c05e821d270e5154a53820312c2175c2e2801d02be2314332415f80a604a485684cf02c2001c23a837923b61b1c53940dd8b9e08ec2e8818b09a6014c0b48129099e515400e80dd0bc229cc217815f08e2125c25384a90886101433283610db5057e856830d0aba378c1bd869302be138c9c384a3283d1b6e19a87fe8bc3173c11d818b09a6014c0b4801d09d6254c62785e12a3e191c62f86c5942a0abc52e45e180a6134c0b484eb047600742e7818b01ba52b409489530cd617442678a0d0d8a191c32e86bd118a0f5449e85e70db64e2423884970dde001c8c18405082251242f08a9e8ddf1a4c271808e8db705041368c048d8b25bc1578a5281bb173c11d84d300a605a400e866714e604a44b881ed0ba210bca7c840b01ba1a4e856830d243e242c16e918c8ccf49b4221812908ea25c42e886c30d8e19742c1857723b605e4003893d06d618848ab4665930a180e15782b11425177e01786c88b7f181449e418b89a6014c2e78169003a21ac11d86650b7e177c301818b0c0119960e98c8e831710bc186818b06c215fc92b94910799180e4688a728bbf16fc094882112e207b4a7c842f0816037605d80dc8827294c2098a548b9f173c00e89888bab15742a883ca8b9f173c11780530b9e526c269833d02d213ac00e85df082210d42c1951f0baa191c3358a8d0bc352a4ad388330c06285a2efc05309a605a4275833d189e173ca4d801d0bbe547c3238c5f1519177e269805302d213ac2e7833d189e526c00e9323141a25e417c85df0bc219ac30191911066513ca5494af0c8e25bc5364603907e524c1578a5e8bc3322436145df8bc2443a2eac4d300a605a427595410252007423a86c303da)) (q (ReplayFast.packedGroup 6 0x24245464399891e01b41cc801d14f212fca8487a90eaa464445a439991ee01b452c848f0732277400e8325097e16b42ed815b0eaa20848c88a8d280230d22d6c7a9151e16b454649dd891e01b44e489dc93c712fca848755090e4644a008c3293bb121c6db87a915150e6603684cd0732236c49ac8931213208424388a91515224e2438dbc8de724d40a6448f94b201b447b848e8bdb4cf40bc448f895a2c6424789c9003a2cac56185ed090a2c3a2f6c8db0f1a547c2c1842f0e02191c33585712b3a18bc41885e710761bcc596448f9392007446d848f0bda1e34561890913fe0c9c44945ed8bda2cb2247cb4313fa123c5a549098f1a2424a0245ed8bda2c9a4edc4871681272e2438c1e836747140d948e3890e12146b04821860a208246cc487090a3602457c0d1151921762438a288ccf121c56545db90ba2a222d6c4a327b109f6418883722ea1c6c0ac827d2a85123648489f680db30fc52388f714b201b44e58bd7091a16b456984bf0bb60ca425186f7090a19ac38086c3235a28c22edc48d0b5a2b4c25f8a3b280a3e8420f86472a3e319a2d6c48d0cce22bc36c84bf0946276c9ea93130a860ca418288e314322f7421189350bd2135c6598cab272a550c4f185ad005a04142ed898f11b122be51a84bf13ba5012333c48d15762b7456c84bd07fa27aa246c48d18f6196c37f951f08f6121462e448d891a12fc51788af097e2724333940517ad28be51c8a19146e27241a68a32891b2b6c55d8add0cb6272425e8ad1090a2b3ca8f834d15b101b64e58a59148e23dc46d848d08f601b22edcbd5145e5194626448d8bb61232457cbdf0e4632422edc5db18f5123645784bf11b611ec2698c85150a2f644e4848d280922be46d8adb15762b544f589c90bb612ec33394048acb042c0a042c18aca5572125c8af1d560b042f8824a8ed346443b44a5991ee47d2529c12f0d3e0a8c2b08474948f121c63c49e393c61faa3e9d49b0fa5276e51d8be119260ff464a48f791ee276c0b18c5291ef23dc4ed8a0f82c6329a500c423199523de0b189db11ee275c00e8163140221ac0658a651a8a2fdc2118814940323440b1801d09c2351c5328bf71b3a3522318c57f0c6123de4ed8a0102c623da500c16313b6283c6a58a0114c9283e4ed8d4b13b6275c53286ff003a0c9c25e8d4917ee3e842428647094634c4abf86f69403123c6a249e5883250124f1c30729c527860e892ee93bb108c63b49db93960d0411a49d9a80230824ebc47b01dd275661d9401153d274623d825e939f0d0411d49cb88f6178a4e4c4b72acd202e2c8880a938f06fc7eb49c3824252f24dfc31b230926ee4dd8f29218e06fc85449bd8016001c09b49bb937606e40e28f32937743b40db8f54937326e40e081c31ea526e686281c71e4d26ce7a583951e851e0e3c18ac6936352ecaa349ab958e1e0c57349a38aae05e24c0c7930e1d22f616989808f17091499085871ba615443c5478382fa2ac231fc78324c90dc619d93db0c7e0dc416989a3013a22f40bc49a38ca6482231fc4f90bfa18fa459c17d170d138645984e082e3268c3aa41098212042c010416f82de05c43c849a7831200824d1c44111c90e7e187839e92f34a74a8442cb898a1b34165936e89ef13dc962495b8cae09da343c277237517d62fa868692a702dc797939c920721bc4814951879a154c1e249478d1213f249ac4bd0e8e46443a8883b0fd620e49ea902109ad24ce60a940115011f4e187865b23620914a6a43e58b4a0f920a5c14b0fa524a66ea8bec92470754451427385c60b54139490da73a287a480cd4f0cde33c214fc6c705420a7c2bb94e489eb194c35f41e3863a2d6417c8d7909ea078c70548cf863a0c6c59048b9862e0c6c57948b594fa500460841eb8b6607aa165c43f0f7d07ae17a8921059607aa451c3332481220605b89e8849f093c5464851863a2d22407cb2b297e2b0a3fac417164d1eae4d8802083d74e7405b81ea8f1f1a44380478d897a2cb22d0c5a107b506ce0d9846e8e9f4e745124707816202dc51645a18b420bba360c8b514c90a1e1438a8e8d3b06dc3fa451f838e147a34dc9010b19107620e892284d325444d1426384d2098a313c5250c4d0a9e01482a68a371aec28d40c9863603222f1c01d0f1d177634288ce8baf1af445c45bf866617722cec53310a1159e28a89e48acb0c1464b451f8a8235f228dc1c30f1906760e1819c89d70c6418e831b15b9138645f830f06aa082424b86e90b8e09dc30094da874b4e745fb4355861e082437540d381ea034a120c30104821d3a148c5ed1a89093ea5f8a248497550432e817883b30f640ec422d97fa053a0abc3a51101007600e822d02ad08a6266880f0d3a08a2109c88f00e211c20abc01d0466055c109840d1311084e0ab898902ae00740b18213146a0a44a99824f0496175cac684e1128255041aa44e1924626ca109c01d06621334382894709e2074c46d95510b3a058c06f8157141a084c00a81f7007a29cc8ec8195215a17fa206d2ad29590d564dd8a8d1372128c9db4309807e0db2148ca111402285c9188354849f16fc125c9a3146a2a3c1aa8a888393152c28f4157803a08b40ab415d8be21a6a0abc4eb003a08cc0e4958d02ae093c45180df011a022c383890b215a048c2b3813f088a01ec125815d0bca) (ReplayFast.packedGroup 6 0x308425f8c1d08461ec213cc6b704622fda133c26504ce09e4195c8db13a109e61328267046212fca0284231b7212fca0294010e8e514c7d085190b561b2c41d91750832108c25f8331134a4c4c71793d50c9211242a180cd10e61efa133d4010ea220e43a39175097e501435b8267080a17e49e38ceb1baa3502133c83b083e1adc20282670c8e4cac6a442679a964c4c33585951a61099606a8ac301aa2cac209823101aa5194593418d81920d0a04ed5410d124c44a61809c801f262400784bf031a08c424389cb280a108c6db418d801e121c35b8d46801f003c03d80d51666199c0c680af280222c43a682310e721234079426382ba262210ac0d515850576449815d0826272c25f83fd090e08c46db415d842a03544588c6d0cce50043a8883904620572123c98f039908561a08412831b0d04333832b2a3a0aec57e84e71691058605880af1581031e8db81b10aaa0f2a007c0d509a638fc06386d102c2003c0858169065a2294247821504c6099c1aa92af0dd1003e0a0810f035e058406384d301aa38fc007816904f22294123812d04ca123c6028855031a3f3c2c6858712a2104442a856309a610e490785a506961c843f487ed22ea1c6447e861b1b750d2e3c68667280a259a132c6d10362155410d835504ca1bac37484b70a2509e636882450f16229413c416181aa003c0d784e10e421fac8c8848702c10cae2438ab4818f134c06a8e3f001e031c20b832b021604e424785650901091e4de9573091e091c03981368657134c06a8e3f0ae2050420b8413065a003c0d780c706561204096834b180a2154295882d0b0e11dc115434b840a134c8db821f03622e7c27785551a4e0f242839569087610741a544818902097a20bc1af082d15c67e785eb04e9120692d8b330902552c68a4565a36e11d4ab0925109e6535a226d1b70e3e06c21aac99903821134865432b843a0ae424740c789a6035471f8413035e1e2c1958307129e031a195c00f0f16091406a811d0282009c097955304be0d5442a91cf0436497477b84591d8d0c1e1228959099e0422007c32b021606bc00784d301aa38fc19d80c7060e123a195c1af001e134c06a8e3f082e0cec195441781aa031e270848722d6284ca028b54801f134c06a8e3f0da609144ac84cf021223c4aad800f0cae02740b49213018e1294376400f89a6035471f800f23e90d56270841729e5003e12289590da6133c084800e86570c1cabe885482c305845aa40c7865a031c38185fd0bf612541aa4307843e085437e8e4b294d003e12283072ab60ccc57c8ad723d64ba4280832b043e12940074503a642162a267c147124511de69382728827134c06a8168835f035426991e481ab058c11e928701a90586a008a1281ab03541228163082611dc122813f024e498c0d28503035e09d401e937702c24b320d7c245024e498c0d285030c7606bc42d4477a99e275a209c1630826275a133c26b04cd104e094856502c1035606a82cf02c60ce42698129243e05840858f23102200fc21a84d50d822c7448382af08250896112862e859f058c4eb42798436215206ac0d502c6134c4eb83390252487c0b0810b1022050416795ad007e125c25394b5080e10ec2b8847682c342b42f040d582c6275c06a816081af547460040d582c6275c3e48d270672133c094921f215a035406b85e10212204413c8398902302340a047c98f92058c32d89d702c3133c09490ad02c2042c72882748f93058c3e489d6901f459c60547c98f920ce490f80d701aa0424856812902c605042ff8a7311c6236403f8b3e8ff3243453147f58c561ba23e4cd2510211ea6846845d22910d1e19b82450b7e0d1c11182e926791bce18286f28f4f12ec42f4763a36e53f438fc55f08e91bf610f892a8d2719bc5c74271848a228c01382708cab16fc32e86550a1a0ba4111833726791996481886f0ec61fe22e7d08d08b644a22d6c4972761141e09c893689c348c44738a108947173c530448f90aa419c6024417a60e28548c89401260e2d5a1a5c91506950e663498470869744a48008fbf0a0e4512198cdbb08462a3a0aec7a713b500762f1815d003a296447b825f2b4a2a14062824f91e6037c4778f6e82bb178c03688f714b200740ae824f06960cc4613434b897e105c4298a8486632284542424f91ee01b452c801d02ba0cc41278d928663097c4e4824f13c62a12127c7a9150905761838b31150a097c2f18ac51236555ca738b1a803b29640ae833111ee01b41cc834b003a198c127434b803a0e6437f84e10cc625cc42e939d0e8e4644615834b13090e6600e880f0dfe138400e83990fd646449ce866687331c8420c8966866301b4198815d073200743318a890cca246c516439980da05741988663097e296446d801d152a4d6c3f591910e9d0cc60ae88f7003a0f7406284d30fea10e47df80b1270627a44d0834c82bb0e64036848f14b223dc0ae83310946007453c84bf2a121d548c888211265128e37f88b68663569400e8325066216b437e871f0946121498988df14dd1c7e25f88212a111bf625f8a8d12f227622d6c4bf050e056c3aa919110422752198d5a51269057619888db099a139c90984e1185a037c0ae86230c4a187c2d68a791b16034437e45ad8b5a29cc068871f1136245a2d6c361079a102403d80a90f92))) (q (q (ReplayFast.packedGroup 6 0x6ce122955a835f0a4462941a98af60cc20bac30112a504d622b890080a71284029413186360b02094c0bb13c1014e24c8134801f45d41948e2f048e1e42006c00d001e06bc92f8c20801f121c006805302ea0a9cad284bf001e04a4514915d18260b3420c9402825300340298175054e569425f847b025206a40d981e702621e3c0f041e7909e302a0f0ca1d1a2230ac3a341b3950a213c6064129801a0a9c0ba823108f6569406283410252236c12782628353086410a400f854e56940078a1b17ca08c41fe417580a600340ba81ae833f0f4c067871482eb289425f8d1123221fac1934131890a2882029c279001b014c0d98131001a51749dc400d801a014c4494131801e05d2029c13100a60a9ca8f800d001e160c388852d09e213bc3238129033e0c0c36f88370e3611ec12f822928020c0ca8f86470dbe20dc38d8d11035227b20cfc13100a60a9ca8f800d001e160c388852d09e213bc28787010cd604a40f0847b04be236c3c781e7165608a411880c5054e236c3548389081a02bc1908fa7033e3f12114c8db0b0610bc31782310c11079e5768ce72802480c98941e193fa2934688847b0e8e2a1441d88db26262a7a029c00d00a606cc0f084bf24be1c8c6dc41e1897e003c3918cca8367003c006806d948a497c5464053801a04a4007805312ce01b492f8c6c80db2bb4a328ae880a7003c09482a7001a014c0f3806d0252497c5a1878d0e4501b619582a680a727f492f89ec801b0a9c00695a5026201b425f81b3090e014c44f940480a712fc02982a72b4a0314a8f8583015e041ca028f7f082204fc1a741b3890e04c4006847b150a2a2c153830b001e1c04a8f858304621e3c31d868d04ee4f7c24b849503661a3c00a8a0c80db04c4006806d090e04a4594847b054e56940628129015e38a4029830b001e1c04a8f8583046218ec7e2822911b61e3c346827727be3f1c24b849503663e9c34781bd1f3a2a9455c8aab03c20c8c12042298252093a036c12913ed014e15395a5018a04a400782290352121c25f82a72b4a003c23d805313ca330a029c2a72b4a04a400787012a3e08c4335863b0cb201b4127805301a2198c9b38cc48353290c243847b273a292c542874711b61e3c5278c2b1479003600686a303520ce4094800d095906a64c4800d826206a4132834b06720a9c185878108320d340068268869b02bca00874d08f61ddc6c98bbf07ca483a006c30b001a4f6c90785c10af61bba1a5c00f1996099425f81310e4606a2132c131035204a459382a702521c8c3c688db0f4d079e5748723097a12ec57788db15c906a6153800f025227dc0d4847b150a12fc3d784d7046e0a9c0f38a57055628320f3c12f127e003413441a9897e0c2c524834d148600349ed920f0b8215ec3778264826306a42428130835304a424282a7001e0d2c0f389b503520d545549175115208c462d4355801e32d20f3c2a7001e04a41a584852b4a08c406281e706aa236c1d284bf120e50121fec66300d90e9656f89af162d0d56094847b049d079e0628129001e25dc5209445146238a40e5832503cd0d2e242847b14de0d2c46d8355067235a21aacb17162612f4391434b8c2e1e045884339897e1c8a190c33924be0c8219cc4bf12f90cc634686c6865b165c2f78785102d0c9e48c84d6859f4ee466642c186520c9462b42a7825247d213cc129158509568ba883b0efa23f2128c31d165908a60078ae2844b0e9469e4219945a106460b4215801e28b460b8beb1096135a0f4c707150505ee2ae92f482bb422c22d91268253057416781630252121c4688d4682530b3c0ae82f7025223dc4688d1123221e7c2438bc318f104a6167812902ba21ac9f9817b03d20aa415b82291a2907a600781e904aa2f9c8b38317193107a6065800f140220540d7c00f17cd05ee09481af05520adc1148a5a82bb05ec0f484bd042a344492f8747232220ec3f5847b090e135c242821902c62994427841118a6128c2028d471a7a3524193815c8433104419c87f302c6487c36084a314ca10146a48d470b9a160c1124215801e283a0f4c1631a9505ee0f4817b056a2eea0f4c31d04320c7400781af22ce2f9a0d7c00f148905ee0078cd082bb160c5cd85cd1679035617485a2803b3564aa58cf2801f0944007847b0039027657f8b4b25c22cd2007c0d5042a0274007815d013a003c32d80d502f61bfc4b7951f08f6300a0bdc0d502f611ec60c417b813a003c06a84bf139205ec13484d682f7559c24a84970fd21fb49b78719186e28b4211874881ab06bc007809d13920274007815d0cb6035413c91b1018a16944b782c1015e50047e4874d0eee07a40bd8275027204fc7c682a71e110b064fa9533069a27e213cc1af04f20274007847b065a0b0425f9401280a1d1c20c95671392125c24a8d9f26de364a160ca9905822a14ab3939d092e12545b0432d813a003c25f834d0e46272453c42c1939229f213cc09d001e057619d865b2ace0dc48d8849525f21c1204ec15d013a2892133c92917f1098e42e8267143d02d615d8ab6813b03540ae89f7035e0574131809d151a08144108a890b62218c54789570de638bc47e80b501a5027613c847b090a35b404e8daa84f3099c13c831b058109e623d84851a6202746a0426791b6099623d8a8482bb0574132826704f2) (ReplayFast.packedGroup 6 0x1b24a8886c7272e089c1d286e900f60d3411a95ad2b4a0d5420b42598c4a09641e1826106c207ca130c62504b2062c1e1923d07960c2413095a52b1a0b3a12cc2592b4a56345e782cf844e08d212cc2590cb21b2212cc5590db2182c126807f0c4a096413082cf0d8d0bbe4d8948e859f1a444d888e084c31b64305824d00fe271435f95ab050a17cc11a42598db2182c126807f0b76187414284f4849b187c96d8227271e4eac11a42438dfa5092113c65910e9076ea938c5a834f069c6b68b0f194229bc6ad868b19f255143a38c5b22ea53dc154825f049632d20e6c1cd0d1633e418f8d5b1ada1d9c6b441cd994207320d6cb0f1ada06b46b441cd840a273a0d3cc9f136e1a2c67c81db039a30f40d382a918a1073664581cc83b705940d384c903b63b045818a610e0a21649f885e717e618fc07741db993e32d43458b7e839b0dc421b41ad937e300208ac34103ba2c3c077800589860c6c17c86cb2a461d9c1a18b89113a317c3ce879f0b4e45d40b7919102b24e5408a8111012600b4002867d0e261c3c18381cd0f261dc43ca863704b2090a0d5d331037a201a03ec34d046601f2038c0712669066e0cd86511b79066e0cd81670c2d066e30b819b02ca0ce20cdcce30b960be416740d98d2e0934251407f86620d3420c82ef00fe08cc130834c80ff01e406c85650a62133c03f86630a62072c26782fb0a0e058c18f8513044e3a3a06cc26100f21b4418582310cc61a3c4528163068a03640d581ad0022004c27d84f903b503660c780c501b23e3c0cd85f902ea16aa06cc3d301a20bd40cd8f690382070c15980d91e023e8c2f085832a310bd618185fa85df10641a683312b4a098603c860882a30544191406f805201ba12bc3210b81029605282ee831f02c42fe857082a3034419640b3869e02cc5e8413b89e604ea059c6d9069e19445bb407f81660f740ee840d00f2031417a82fb00fe095c5ba818f020e05447b8874d0e961ddc3c3891d04c2191ca8f870d0bd60d6c7c8418f89c2063c7cb9381020e196a03fc2f5056a01fc0f584be80ff0bd403c82b50c121bfc20693c700fe134a17ac0790bc60bd49ce91910f3e178c304840d02d25344aaa85b08dff077411a45fd815e02dc2fe41e983ba02bc0f446fd83ba02bca2244878866160c1e186c72316558a1aac4150162121c1aa46f38a8e4c02134c0af04d11bb67ae860d1ebd0496092818901411baea2c89ac8ba7174c3f34693807e4a4a2c3c70d06ce00fc0a040d3860a1a4c26286cd01a507162c389510b1906e60dc8f111fd606dc7ee41b9838a3c340dc8f0a838b07144e3420da186528c1068f2c8dd31ba41d483a707223d120f0c2f903c11ba64d983ad072e44821c9d22b07251b7e22c845b21251b56168950a8d27131440f46738ce61a4a360c6c30a161b2235bd2ab00ea50220f0c93b104906be0d781e118ad1ace0fc8d9a8d47132416e81cf03a6265c9b6469986fe4e5c2ac84fc8d0b12d43d24681808a38c2069c5af01a5199e21684848bdf051446a87d1138517862f782ab0bc1198e19682310cbb01f41a6465b9eee071c77e465781e6457c0a441df8836077a31fc32501a218fca7b4405880a0ce2230d0e520de118487c46499732497c5b5464582ce107a109c145094a12ac0a38213004104a606f8128881b177c206832b056e104a2efc0790699056e32e85df0d85034e18288650cfe255c418802d22ea05bc0ac80d302b5145e28b892d06ed092612494808c631da4aa1404f877e013a2c8c5910fdd003600687828c2f00343cc4615801a221a304c00d0c29109e00684268bfb003453d448b801a122a215c00d085517ee0068c9c8bf3003468545ef801a348a2f5c00d1a65178e0068ca88bc3003466e45c1801a337a2d8c00d19c116ae0068bf08b2b00346174571801a303a2b2c00d16e514c60068b528a2700345584507801a2e1a270c00d1729135e0068bca89a700345e644cf801a2ea225fc00d178d10960068424897b003461844bb801a357225bc1c3037a42a2256d0ed036a431a032c0652961128e2f28644891b1a64646448786ce4d6401f8f02890b12d426e44818daa1b5c0bc447b8b02160c211911a88ef1d3c53c4449815e02c45a74423884610ba21cc4b50bed10be19d936c88471a049f5441f801a2eca20ec00d183510660068dae882f00346c3432d801a31d204cc4c1063a1b345ac94bf22ea20ec47e8e2f26264f5433c845f0f7e02641964413801a3322206c00d1b611016327864b15d90b3e18d83430f3e20cc1678dbc87fb1ae435d86b322990f961fd935884af00345fd825719510f4e00689aa874b00346b343559f560e847dd434f8c96193c5bc434d801a2a1a1a5d47502f10ce644b8b46866300346d9432b801a350a03ec00d00f90c9e34288ea864700345924321801a215a03cc00d00f10c0e0068302860f130c469430391662fc2180d54b14a10b064199191060a4e549958e0b0f6602ac28c8872854f150c3e0411d861a133c1838245023a25644d3427993fa09e456d424f8a62093a006c47b0bc60032148cc7b04f30344595426981622fd2132c28528a1098e14286c6849f22bc51c42479baa3452120c4ef085e18c20bac1cb02e904d609a8d570ce633d2114c223298d08660908732842b0ad466041e792be1b1a0f0c2911a95)) (q (ReplayFast.packedGroup 6 0xc9e23e800e86470e5c0074321872a003a18fc391001d0c661c6800e86170e2c0074309875a003a181c3ab001d0bd61d3800e813326fc04c42598dbe09620f4c70703d106ae2a081aa824b0c3409242f384961a62029c4af00a50bc602d86f285d3119c320404f8a52013a171c6850bbd0b56266848c859f0e7c2ef42c9993e177a14fc00705910a4e3728926823f120408f4279a17a568400d424f849e09e2125c24b27e6251c266829309ba0a7c23d862125ae341214fc6890d8d0a4e1258947099a1a2424b897108de01d498b847b0d8d0a261cd800e8497092c46d921b0c11092e12593f311b608ea070d1bb01c21b9a132c0ef27be097a130c6831259022689b908508ea1174077808904bd0966840845d225d09362d084b084872ab40688b5c8457012c9c9895c844f16b4a63840b08e60f543ab421588ca11ac1ff41738ac201dc0b941e983d2305a0edc99b151507160e2801b80360f3400741cd894e111443d8020835b192c3288ce4834f195403f9521064e0d1a0cbca17142a281c66b8a12823b0f2c374800e822b0f1c3f1800e81b7199400740d78ba210c4945400f81ae003c69840d782ce0e92007c00f1ade035c6b580db06321d4c08a8d6c81af045406d80d70c1607341d2411581b6035c08a860b068229bca9382392b1a356a06dc11518b5035e06b83a501b632846b440db832e036c53a8115146204746b583190ea5036e08a8197074a2a2408e8d6b068212d49d580db0b4a0adc8dd830f1481065e08a81db1ab5047606b811d074a04540b281a6823b04541d280d70d1633e463082a91972327c0e64115822a35b41d280d706760e7c65a80d7023a0dc415b8d6a822b1b641d280d7191608ac0a9811503ba06b208ec22b1ab624e45374115980208ac1d280d70676216464582150682065c077811d123e1e748ba8dd519f21a2c6b58227022a35b2113c2b71971047618d82f70076541ca77803b1baa047467c4197923e0e949f98d6b0f3e20cc775833b10b235b206bcd6f001f29bc00780d6824f462c19b400f832e35b417c831d06860be4537800f0f3e4644a358227024e362426288d3045e3162113c3a50682089c67c879d10764b8407784c7001e4acc6b442278486089c65a4243861a0be418e94e32955089e92f8197044e085458a4227832e003c6bd8a6f05e61314469822f18c9065e0078d69074a4eac0cb831d180224846ad4197832e35ac1138d25056e32d2113c00f1ad1065e007804d1ad1003e10a8a6f173a0c7436682f706861e743cf9175107605bc8c88b0f098a5524113947d02b24f5406685e928020ad4600944f029a32d405680f5032e0a24007422b874a05945874227898a211462d421582ca0e920ecc6c30db61b1a0cbccf903230ccc01d818faa0e0472093d46b161a51ac0b284ba80ff125cad7407d898e0d4a037c4b5024d013602685770afa1b64305806f00fe12d403e862d09ba12843148127a5b646ec32982d512d5013636c860b00de01fc0b3818f02ca4eac64f807d23161b243638659044e10c406283650456049c979813d0cca065c07788c50b7607640c8804c832f115c44889bd032e0852093c6d90c1601bc03f86c70d9219640c7822708620d9426c841102ce059464f824d01de4e5c093814100f618ac36c860b00fe12d49d591bb05e211f467c8243029e1d1c3a691750e72375407989f2824f04fc3328126849b063c36c860b00de01fc25a8c9f00fa231434685bb23760b542d184a708e24c6c1a4422b917e11e20b0c161110227d2113c18f0db2182c037807f118e059c0778c9f08fa049e67c812705560abc65142159b36049a0c7c6d90c1601bc03f84b500fa10cc2c18905118e063c31785bb0d921b1c0f98085090d063e03e85cd044e18ba093ccf917220aa45b640db94c2288453680db146101be03785c70b760a147ba406f80fa01bc46b825913821264a3a81790aee098a037c25900fa01bcad293db252a0b4c16882d5267a063c0bc406f80de049c32c824d04c5063e1328234824f01f4126862f25b6547c21a406f80fa0934317806f0fea1b9c16a894a80df01f403784990b46075c25a834d092e076427c84f1049a18bc06287d3024e06440c7816301be05447b38f6d0386107a037c07d03b213e4126862f0fa646ec9ef82d50b46129c0378127886a08540b4813f024e1ccc2ff4215886a08541158169024e0502115c98b2a22472210ac3c92a8e05a4093869280df01f48dd93df049a18bc3e9860b086613c41b281d9032208d416a82f105a20b4c20886c70d2210f4077806f043a4afc14e406f818a08ac8e7806f042a0a4c7c98fb31f520e840e18a08842b11f4121406f818a01bc0588ba7042a34f2037c26105263ed47c98fb31f0a3ea429d845100b20e840e1806f0cad0a4e22d8f831f123e041d081c3173909867b5845b1ec9093612c807d0afa18b42bb817904c208d412682e9096a168c25084dc84c315f42bb825902f201f49ef95ab04620d1424c86bd053e0b8c2d142598ca6177424b86e6849b08d419981d70b46126437391bb0d7a0b4c6ed42278aee15f403e8bcf252a194c16a85ec80fb188c12c86d90c16093403f87d30c4a1b44a8886c90d8e19641139397050a0e942cf86e904c201f418889c1092a05a419a829309c65462130c625049a1b64305807f04b2) (q (ReplayFast.packedGroup 6 0x3c88a426b825e0034263807d0462137434f938909664754243800706ce006a126c16702a219720c2c335063e0a2479b40d1867620ba04cc0991d9a0c246fc4099866a0bd46fd405380a600361a6865d001a0cc2029c099098e25fc097814102ce4d2406880db0036474426d82a30d2e1a7c8ea8011131609ac136953711ea0b7416f82e108c6014c36791c109e20f6c17f92b3040608e2068c0d1030a11d43138230830b149c8e891db0aa60a8c4c585850d2e0c3c2eb40d1898e03448e891db0546262c8de85d681a3149c23a84710d2e175c24b80e08133131c4bf812f074e137437184750d2e034404c89630c4e038204cc0d1025e131c3718471094e11d434f8697074e25fc04c85d32376038416982d10a660a74acc91ae8133034409786e308ea1a7c34b84c7074e13740b284370b0e13849d582d305a2031414e94ff072e058412680991449034609784c70dc611d434b8167074e137409f816512fe47042eb8eff0bca14b4122841f15ae0614218830d01a203141cb844922ba0aec13440d194f228942db89fd01a211aa187c30f09c1107e09786e308ea1a5c23e8a53098e13744bf8437083e174c8de441f825e131c23884750d2e04fc12291c11dfe2be429682d1296a56649c341e3827e23c413a82d119de4e1a05bd08708ba44ea042c40b0b5a10240f683d5010a206a04cc099016e11aa04cc24d083e11ac04081e902a2298c1028a0b0c5a0aec51181e314aa29fc0a1951101a2026454241e38562050c0f180d088d702040a8824d151e2994194872e849b054c208815100f609345fb89d3289d0936208807b13a6566a0a9c0b1015e302a0a1d3ab009a4572068ca81016e28aa040c0811916054c8f2408188d6138c07784c3049a0cac26b84310822050c18d84df18d203449408081174d137e208824d086211ac26b84e301de050c26484f528d61d1c8ba8dd509be311a27ac41109e9050e0a98c53028634f4a7b8755102a46445fb954527563522271c4d708d6054c12684310822092c90d84e3028634f440a8bf72756204c6a444e389c613d462382b118f113d6068894489c7341c1588d8a89c312d434344d7849a132426b84df8c4a005a26bc46b14ca295c1578a0c897f092c301446b82ce09320b1c1630cb91036260831d22de4eea0b1c16306630cc4026840c849b05442ef846b0c110296052824c871f26343b0838e891712cc98a43c7878e0a2418f90fe887b153c2c68589234600bc25f4185887a122c19090fe805300a49a3818489a73d84007911c883b1074191800f2209072e2a581ca899f133c79c832321f5133e007830b1e8513362319396897f13f421792d6897b20749c844bb80a2021a123c2471b5112be6a28da71b72307404c8dba8947417c78e81b720d9123626391b7133e206a052c0a50961122e21e9110864b0c9433844898d2204bc4b84487a402120e241910f066a3d02241c289001e3d4223ec497025e12542ef84730d2212cc2c3847114a6136c23e801b048a47449c382d10a0511f62ef812f074d104e348897086630cc42ef925f082511ae20694d102d110f61a9830b22550f4e1e983231e920c2489844359a22464c1ab44339122005220fc43506570544219841f0656177c15a841286970ddc1a5415d82ba117422c907e884f109c22e84591fa110ae12d9048884f3fec22d8fd2884b0bd478244219f620c847dd441d9e820c2c7a444199eb20d4c7a04417882e3ff418f8ff8882f0bd41908ff687e70fcc7f783531ff10fce18583211fe10f4e7ac83211e910e5e1cb8fb306163eb21cbc32106a63ea217fc09f05fd0b8e4ad82e2872313dc2f88016868b3d2422c8f62864b19cc5c5867b17a50bfe1f983da85f71dbc3ee425780fe131c1ff900684a71d141c54233807e0da4277931a829303ac07494c1029108c603f881a84231aec29f838b26760dca105c4690721072e0bb828b0fed06ee91a838c81130e5c044417d8866231a0a8c15102eb059c1a6415182ce003203cc0e701d63c2a006c07902ea198c00682ff02a2082a006c17d046614c40ba8163001a198c06881cb068a06ec47f417d82ea05f4105c233083906ee8ba82111c5e134a0bac5df082501e603c95a504ae08cc03c95a50b2a0bec26b817d0cc6054605795310ef21c6cacd407982c6059c119841700f2198c0ba80b1018a08c406f81511ece054406f80c50bbe4dfc7cb8f6903763bea0bac1750a6101e632281670466105c331807907a60c940688253036e10740e5820b20561dfa129c663046601e41e980d1082e02c407687350e6e45d48c88253068a106410881cb083910669ce84bc882f059c20b441594fe28a42db8a9a879736846ee85b71871063e199818e878f448c1859108875b49544c943ab8c76268a1d4c147028a17fa1d3c49712e24e2440d43a59b82322c63d43a39f62116c7c343a188ba3e121cfc39f063e0c2c885439fa2020a24892439da16e0c2c857439b8512444a1cbc45b08b2426a1c4d13b0616447a043c389010d0e561c4856a87230e242b7438d8712109a1c5c38909150dd61c4842a86bf0e241af437387120dd21b8c38906e50d961c484de86b70e24212400f8746003a1aac569001d0d4e1d0800e81030204007434f882a003a1a4c489001d0cee210800e86730e7400743358752003a196c483001d) (ReplayFast.packedGroup 6 0x67e09782308297052c22a4155827e006a0a6cd8b1b7a37646db4133983e459c6a340f3880a051c8cc407d88fa169c03e824d1a7a093403e8a650b4a093403e85650b29026669e8a650836351203ec0990b4a01f42b2893906360bdc1a1879f1066382c6c6407d8aca01f40798a791512164454740f381e62a2c15b84bf148a139c52b409982ca27dc0998165165a02640798165049a169426b8b0502aa053458f41559652053415b889d15c2139c45c409982ca0934582813301e605942d2809913f627fc26b89fd0cfe041c15889ed09ce27ba04cc09900fe03cc03e81550a4a079c0cf83792549067e202847d08de0f142ea83f508060d8c240819f0961079e23e813d070611c20aac09900fe04cc03e8165049a2cb40aa86d306f2079c09e85a10b3d079e23e801b08060d8c1ff819f8426377a04cc47d00fe03cc03e803b0b1a05540cf809907fe006a0cfc47d271238b20aac575027a04720a6c0b112ae2caa099c24d02ca2c14099816508fa121459540f382ca11f4242815516560554125847d090a370419486cd02aa03cc23e848500fa09346a482f72a2e247c3ce879f22ea20ec0b791911c5e4f546dc80cf019a17a4a2782cb029a02b43c981050e1d055607985a503ce055418283290d9611f44ab867f1c16226437080ab015a20c48ba82cb02de04147178597033d05560f3824b049a16940aa8d4a83cf03cc125847d090a01f40b2824d0b4a079c5a28b0b1bb20cec590889d062a0324275812f130625d40d2896083cf09340b28b050267169418e889c81e711f42428165049a16941258a8d060a382c41c871d14ca4e7c8f889fe80fb09342d2847d0aca079c09e8629098e01f4118855d0266092c19e85170d92191c079822d060a1b7441b88390e361c7432f87f9273e07a2116c6c514d103ce0f3813f28c618a409986c90aca04f423e8261047e1524856852d0c8e131c03e82310aba145c062824d0b4a09a46c680b101e61cdc8c8822c84d3092c32f81e924ea09a2079c07b016203cc076834f019625242ff413388fa079c09e807d098e518c09f856502ca09342d2839b04ea04cc17e8ccf06262264570431382aa16c217eca4b13da293451f816386361d4a099c1e7027e518c2b2813d00fa0e6c13a813312da14ba099c565049a0bf40f3813f28c6123409e807d073609d4118855d08fa111424e849b0932131c314807b02c616dc06c813306ee17fc0628313046a1eec3e880cb0b76193c0b484491f8116ee8ae884c8b6f09d4a7e85b7033605a45db45b7855a19340b482b71725058e0b1864f03350ab61568d2b056e33ca156c2ad055235522d8cca50b961cea149ca0315462de45bd8b6b05262dba297ca2721a50e6e29691c082c7058c17a839a891b079c23e803f0a5e0fa6259844483cf18a40f385b102ca093423e8445098e0fa49ab8141025e01fc2468d9b0aca169457e8b93063622745dc41e78b6211f42638445200e0fa42c181e703e516c6314801a8b5704bc34b807c8b4f101422245a188fa46822cfc9610479165644c8d488b230c743b38a8c8b0f093411e4079a18601e47cc43e98092478a04dc3e91b11003604d800c84d709ac00641ad835a0032042c0850019050e0a1800c8917122c006443d887a00322c2d1bd00191236246800c84af095c0064231846200321c8c3910019035e06b800c82fb05f400643ad875a0032044c089001915d640d800c874b0e9400641a7834e00320b9c1730019007e00f800c8ae346fc006456fa50600322b5d3ad001915a644a800c80ff01fc006407d80fa0032037c06f00190bce179800c8acb231c00645318cce0032289c6a3001911ee23d800c890b121400644238846003221cc439001910be217800c8a1b17d4006450790b20032281c8ed001913f627e800c89ef208c00644f593260032271d2db001913869f5800c89bf322c00644dd9942003226dc68b001913664a6800c89af26dc00644cba5160032264ccf70019131e959800c896f4ebc00644b5a7560032259d255001912b6934800c890f470c006447d898e003223bc4c9001911ae265800c82cb0594006443188620032216c42d0019111626e800c8877136c006441f89b2003220cc4b500191016259800c879319bc20643a78a8a06ea1c6c99100190d3614081bd17050c061808a6a86772b34a328b4a8663475ca7a430fa3ba4b4a114c00d256610c411442ff80ca4932176c06b2669036e1e480da85d7070c0da906c85c300bc29386c285bb15d437742d999da1ed400d42cd8e4a1f0c1c6429d9c16164499541bb83760dc204dc0a30136470a138c6d705d60bb416c850d04e109ae222881a83c72ddc92f8bd0808f011c408416183d245740b0936f26ce49843a380e708ed06b618893ad2376237431d892c82d312dc2564167859a2fa20b1d13f06a6442a029d21b04d6014c34a897f025e058c0b284c702ce0a740f1813f0dc611d4335869f02d24acc2c681ad04ee0c84229904484ef114c82841ada2720c848a74169886e0afc13b816922720c2c88e4169833610142e5816910f206b20b4c64f199d058e0b1843b02a205a214ec12f053a0b741e982df883a1a4c95342dda3a2230c8ea429d84d6014c0978007287e262c529829d04da0f4c67b91d10fc10a76953841d23a2517c3f0427784ee4b6a136c4190612))))) (q (q (q (ReplayFast.packedGroup 6 0x8b635581a084230bd419a8f5683b7076c19a83232251076e7a4831f1ea106ae2029358834318cc0e5419d805e16320ccc47909f906160c2845908b641ea0c2c8bb20e1057e1e383e307ce057c7d44183974e34f415782bb056a341c6c58cc1054622f435e88f082ff0c4c0b2917c82db132c12682e682d3101420384a10889057e18f845b20e504d626380d7094256b42b8411b830a133a033c067137a023a089c11b01aa044c0b2824d047608f40e787e50aaa153c3e392a726a2002400386d529bd046e2a8838882330934077411382261544144831f066a440c0278f4682271544893832306163d3c027910c81ab15440a8862d00fe0e3407780d5022605748938323027a3d3a089c0d502a21544316807f071a03bc2bb8629065a0a2418f833522063d1c8308987027a131ca63842702ca56b407ac22f03b503560a885510c5a01fc1c680ef0a9e13f42bb855501aa116489483351e910356077813d05460c9409a80bf85760abc68a4061866623549c3810c80bf05e419b80d4806309742154001800604f40558113000200c4001813d015600fc09f805323061d8c8718453205d00060188003027a013c01f813f08ae000402f806123060c8422990ec80c304f400180ab0225017e807903300c208441904001827a000c0558575088612ac2548475009e09ac01f813f08ae250c034876329fe0a5c047802104f6564c0ea809125f609d402f86bb0a7e0e2c3ea922b06e6000403080bf0a36114c83240bfa01a067480c405f88ae017c82790230d72021612e8ccc80bf017c82f90c700c203d435c825280bf0464019c06101ea4b040b580330ef500c602f854d00c604f400180ab0aea125c027826b027e093422b8031077a17fc1b9807d0f721ef43a087d90ede0e2c35486b90d7602fc14087df258206d48279023119a1c5c04240bf877a02ac2ba8497009e11d484888cd0a6602fa018c05f000604f4027803f027e014c1909351230600c480b811988a64242018c199006206d40b484532045017e001813d0156013c01f813f00be014c8c18119069a410c229912c8233404c229908480bf000c09e80ab009e09ac09f8457077a17fc03e805f2102420c35d8541037a1444198838a80bf02441de816d0aea125c027845700be0a0408c904301ea4b04129873f0d721c2c8968033119a021485b80bb1f9d046635d933105f60e2a089c3bd046102fe04291c1017605f411e40ab807e01ac1d9808e806f163434d82e10ffd00b624c8444800700b4116806b0006023c01c802300a646dc7f4813f027a059422b80370156428482d8f9102da017c07a828102361cfc3a1870b0eda024c7ec903726d608148598547034102ae1268165027e04f40018053045a3fa48db806b011e00e401680370046096c05f8afd0692114c08c8b7714262e2c08282750a9202ac14082831f0641ec05780b10aba18ec5aa815f175902ae0b5906b1f3e044c05580af0e121d7c0bf4119838606d486b90dd0aa64b4205fcfe9236e00dc12580bf038606d41c190d6817f01ac047802319aa1aa412d8b6916fa4dd45c782c924ea2e3201bd011203e40b40da803185022e0a016c003027e0d4c19e83830459000e11683b700fa0ea404683b9027a04fc0b2824d08ae000c018911506f2115c35d838b0fae1f548ef8607244200b485890772662436414a8453222d00b622b86bb07161f5439e8607076e1444016860d0c2600dc839933121a900b622b86bb07161f5c8ef92210fb620143ea873d076e0d941ca81bd09d214ec01b90a120d6436c07a94571fce39dc02c82af0232060c107802d1f3e07dc05f4183819a299201bc06b08ae113413d80371cee20f483c4037a63a1fec7f94031a07640f4808903f0c261aec28881ab071640b43ed8805072a14ec3fd9040800708b41db807d075202341bc806b027e04f422b845106ee1aec1c587d70fb646e48ef8805269600dc0c18003106a24bc86182952061000e22b86bb07161f6c402934b0fae20240008003006209fc80a903104a609ec226427f8a2a184c1f1839509ca14ec2dc81dd017e3dec41e8f72817f02fc062809f0add060e81a9025052a113c82940378a2a070c967803703060d941ee81dd0b660314823827f1ef10dde09f83b9067b1144828422d827a04fc126822d067a0f0c195837708a2414422b86bb07161f543ed922b100a4d2c822853f06e601740308fcb201e087411d4377867a445411684570d760e2c3ea922b220a04f422b853f06e6018483e41df85ee077a19ec13d045a15d424b847d0782111219dc0a7056e1922116c13d0aea125c23a847d04e61bd42224213845a0bd4109422d845a0c7c14490fc845b08b4883427384e60c2c1a9913086270024008808e85fb0bf4185835320850bf681e832120710b2e139830b08a24112139d10506424452134c6bb1f8908fe46593d4845b0c2c890421386420d4c87d41e797262eb41588b80833f079cabd819f045a08fca9f8212847f08b40f3807d08fa135c96a847508de04f4221866104ea163423e846f078a4d5c0c085ac845b079c03e847d0aca08b4222807f093211bc2eb860104e62652116c1e7033e08b410985510b15084e23e8212845b1594856847d0af20e64240813d025a0f140f4821380fe11ba0f4c47d08ce175c13a935701e6479a0f3c1390461) (ReplayFast.packedGroup 6 0x7c1c292ab0156020c9a88d9a810702ac9cb92ab176e0ff49a4937d028101e6509834f175900c60188079003e0e041bf800709de0daa03cc03100c2007c077811d027a173a030c0d5255100c600f80ef04f2084c08d813d027e05742a8858b0a56149c140957b21860e7c0188b7100bf066c15d85ca80b31014205404380c2010c02f81652ae2105c01c8059011e53ac07a801f0086018410981ab25720cb4132406180be00e403088fb011d0186030840302d90186021805901aa4aa4265405f8086076a02cc04300be0164ad681da80bf23ec93d811b0d02047202cc04301ae0d940ed4043803e010c45685d1265a5684317404391f60e0200fc47d098e016402182bf24020f4c021801f10e201660218059000209b202cc62d00860004241404b90fe294450382ab147d012607380e90849011e5b782a9170100b62bb862d005a08c2021c47d098e0cac126804b0b06059403e80470086079c024806106622e4a024c57f06560122021c32b009615fc03e824d0086012614b849909be188c11a94750585010e195800100920f141bd8047018e010c02c822f091d0166195804b000201241e2837b008e031c0218165049a0cfc2bc857f06560a5c24c849d0c4608d41a58c0525da07bc0fa94a6808f0cac126804b0af215fc03e82970b56126411840438656000402483c506f6093402585830af215fc0b2856500fa002415c80431022011c375810b0bca01e406c82970932017c8fd8c0501664024869909d1f92451c7b0911d00b2020a03cc5830656031c60280b317262bf4053831b18be0ab2021c1650656000402482b9078a0dec126804b0b0604bc23680c700f202fc0218c04817f02fc079c0f305760abc52d40f394ce0acc52840bf95fa188c43680bf1a9605d448a407997262e0c1588bb680c3284c50282b1140d0126025857f065609342c1800102ca0ec41b69357033e001c02280490d2604bc0638565057230142f280b300c2281450382a91405018603c8a27014d012e000832b0aca01f423e811d003601840a0812f08ca11b40798161028a012c4cf8d9b0d8e01140f185e524fa04945a88269176d078e1fe8bb682c30cac08e846d08ca006c2b2847d0a6614dca8f83fd04ea066c4cf89bb176d051623e832b07d103ce1958001023a1194ac0801b08fa50541b0888f090203ca030c32b0002006c0a2807f00c1051600f8e672a3d0186000832b0036012409c811d06f656042b2807d08fa0934030840506c21204079802102120514200822705b2031c6cd833b03c5018609c847d08e60004195801b040e19ac02481032b020db4278824f00c2486c000832b003609349ab811d06f656040b2856500fa11f48fd822f018a0e644dc839b02c23f021cdc3cb082a351c18e8132873303145a88fc1176d018690d807d00c22232127c0010656006c1269357040e05942b2858f09be222c06f8d9b176e400c121824f13ce18c450342078a660cac2ea82070c76470445f85650d410e264ce80e701d63c4a1bbcfa51e0e3f0c3b98f7c86630324a8b417d866205d40be82a7849a0594582417d863a05d40b289f72a2e2c620bac24d02ea0ca404c82a7096a05f44078d3c82fb05d404c82a7096a09341a7817d01de09543a3946b04490b8e1718584854f09340ba80990c160a9c1948d3d1b1a1b946349167045e302a153c329054e545c6a442a78652131436683052a8a24c444c872b0e8e1d442d483df0b6a20fc0b788390f7e1be437b932b0c6a0a9a0bac17514f2026453282f915160134546872b10f90be6532814d8576283204cc411029a059426b82f906ee02644fb841b16310dde547841b1b1d0266208814d049a026420c829701de0dce48f82550f390be6126809902ca36245448939164d05360a6824d06ed05360a6824d013105366c48a791b1a0be40b28b1906e60c6c8f8879f23224e54073952304be092c3a9814c86ef0ddc0b28b27151224e404c4377883602640b281e086e7106c4678d8d1632363c262889d11960d9e30786f883c329e454489f703c22a321b2c03f009e460c364434da242116c844433d8a7a15b491b81768673423419c90948663363c1a78a8e864b153c8e942fb942a194450142e79e360d4c78e429788fa1112141c23d0f5a08ea140c41912c509761b084ac81ef03dc7ae8323226508c6311805f069608d207bc0f7001e3d7207bc2e704620a0c14091d1052e0bec12e935101ed09768e890eb080a3b8c19a913d07e209748aa832526fa099422e908e864b152c771845708fa12c4232908f051605dc3b587410f9e5084356904d2692452a17dc253052f08c48888553268641dcad084570502474486c82e7080a0a0c77182970862163435481ed08c645542c4852b26e642c431981b7039507b623e826107aa07b40178178852f0a5c14042e790e2446214bc33522110a0e7698ea90a521722037c96300dd0a061188f3d1ea6094e29491db000e0daa118cee30ac60c2479e8dff05ea3d341298f5b26923c5c3ae840507e209748e891551e6208c422b847d26a212c407b846507d63c7a129c2f51e9a37fc771825322aa09ae12e826a84ff10ec231426b8aba4754003836684bb10141f884cc84a70bd47a68dff0ac63b8c438840507e24744798823108ae11f49a884b101ee11941168f1e846309949be845d1e3d)) (q (ReplayFast.packedGroup 6 0xb648a80e701d23c2200fc01f08b20e8200fcf8b08b63ee200bc0170102160c195801f005a00c647086c6805b020400b832b2a3e14cc2c180af03160db404080170656547c2998583015e062c2598445097212841d68dc7027a01ec323918b00fe01340b2824d0e223a542ff80bf034e08bc19b862f0b4a2cec3dd80cb049a00c401680a7060a007c74e86dd106245d4030947d04cd0186053808102ca09345668061157d02fe0948234815f020400b832b0b06547c29986c70cd6462c0538165006200b400f925d076615741c394bb239205041d684b30026040c7338dcd0d4e1114086822304520d1c6cd84b92a6e18bc0548243062a179c18288e92a8654e43a3814910761bec55c40a7815e00c40168081009a029c0588d8c814f029c1268081009a3522053c081009a2ee4018802d0102013400b832b014e02bc2c1801f289e1d1c8ba8dd529ee0ad468b8c7b199e16fc177951e815f029c00b80810b0601340b2824d006200b4195801f080a137426384a1048202bc05f840b0c5e515c063822f03ee0a44098947f0eaa1d648c8873901da01ec6e381730372513c5cc40c7802e02042c1824d024e08d205fc017003e020412080a70b060134018802d0b7a17441318c211a2e51a46ea40af802e0204263804d006200b419580a9298e17440578c20814f0594040804d165502060b280170656020426b80a7165602fc0538081002e0cac26b86f1006200b41d282f7060d02fe01884c3014e005c040832b09ae137c26e824d005a315405f9508814f031c0538088818f031c0b18031018e130c040847709be137401680d518e253eca848c130eaa4644aa18d110206330c1868bad055e34340d9839081ab020426f8031005a02c4a27874722ea53dc63c40c78102137c26e8165006200b41538b291dd620dc41c871b0e3a47a4a358ad0817f1d548c8824d1a92093425a8224816709346a540818102029e23f803081030204044c24d1a8d02060408089014e02a426c8142814f005c04080b3027a05940448031005a12d420c801f014e03142e68bcf252a349412080e105a60b44063863b0542091c05f40a7802e0204059813d014e00c40448165065613641d18b2902ea36fa059c081002e029c195811d0af20b8c0b2808901ae00c401684b5090a12e405984d901524b24a7480d481af0c6c42840d5818e056405f40c78eaa4644a0081668167020400b80a7065604741e2857905c615fc044816506da1a4c08780bf063602ca05fcab5056a2baa059c031010212d4044915d28e21d548ba91910f3a32f40b340a78102029c04480170656121400f817301664aac08b8d9b176d02ce00b832b0102007c059801b12a2502435b82e3051902ce00b832b010212140b9824d006200b425a8089094201fc0b2801f00f6022c046813f027a0ee417688e10c5e0a8c2e68235019203148ae80b301961eec3cd8910816703b439a917528fe2bf2053c4b50832005c195866d1f9e161417191ff12a1022604084b502ca029c04482bb157102260448030814f00c417b83c9006200b448f879f2322020ea008c22810300c4041808101130bdc1e4408185ee00c401680890106103418d83430f3a45d4a38845f0222548c261860b010236f2041c089063600c4016860b014e020c6ee40a78112058c6e0408982ca00c4016860b01122ae415d8b4881130bdc260831d079222ac5a38089273e1e240ee889d18be1e74a8b86790cea146441d880b0df102268b38aca81070bdc1a1879d22ea51c4088952309861104040c2f706861e7c41991910e3a1e74a8b86cb18be50049ca8e0b02de124c28c80ad131e164c40685b88063007c08c402d805a2a3404280310de20202018c083010a00c40448a8f1baa029c18d87531515029e26d8a568113059400f8017065627fc4f382bb056a27ec4f685830a1a056ca64408382ca0214016824d0eaa20cc04189ff13ce25a415784db13dd020e042803114f2130c3aa8833002e1104775808310922a2a042c24d14c9020e1829191106623940a783e10db900c61268a650062005c0b284dd010627fc50b831b010a3224a8f408585762a72041c03109ba0206016824d00c2065c15d8a8a80c3005c15e951e8063005c26e802d049a2a7c5348a1505ee0aec54d85830d8e19ac206402d849a0be40268a8a802f00b4316801f005a10c400b90bd114e09b200bc01f02320f4c018801707a6018400f802d086200fc8f083690a6604ec09e813f07fa112c04482750109005e0b28061005a189423b801702a2020457e4061803e0184363939707a501e617383090945018601684310d92018401f93a880c3007c85e8031827e0b2a016c01f006201841b2802d04260a94363402d806201841b2801f259604d42be813d049a03bc311802d0a0206640be85ce805b18a42be8577046212840164061803e0184ad081da80c3007c08e801b07024cb400393b30c5d017e19a821105ea117478e4049841a01240dc4031849a00c2021c421063e0bd47d94031803e018413c80610062007c077804302d201e4030811b027e084c04185550b16149c140957b00be0e7a041c061023604f4018801f01de020c1448184810700c40218061042605a408d813f027a007c07785510b1614940af818280f30cb403c4061810600c403082f5063e44c2030c0610107) (q (ReplayFast.packedGroup 6 0x3c841d7907d085a158c7388e73239200442278451213a406c31d801b26aa3e3403280690d520494258401b8036024c837925d1e420c242168077213e01047388e730182027c13f401b9e42071c2b1908d0606006c04a906f02e608ac2b49069250a399c7ea909d01d201440144095802e158c00d8f21211a026418180670806425c28886130a3e2a2484f80e902f63f52049cf2106123c841d7907d0d76055a03bc3b7076a425479081c7076a425435783b7075e41f429e851529ea200c3ec807720de497422b838a80ef3c84357815680cb425483e85150056019403b8fd520de03940df8142811f114480d4069802e482c9fd9099212e183404d406788fa15a2025c3f10087488c2998847096100fe0218321007d010e6fd83231d7500fe1848df4807b1664086403980720074063811d080a0a5c0844039803a13cc0e2836327a63f34a638568803f0c146a9401d803a007c01c842d007a0f0c08d80f526f100f601c842d080a007c01e8e6501c500f638b801e8073007c9a8801d083a00de1268001064e03ba011c0170475007e00b8023003e155401b858d05c2162201bc0370046007c0d1816500d2209c2aa813f049a005c216808d001a08f44b0890b01ba0862006c00d22f9007e01b8023003a007c216817f002e10b421e80d7049a08ec00080ef02ca0a0c1998067089606d4230401f802e00f401c8551003e0efc1b2858c803f05941268017047a08ec00080ef027e00fc0ff81fd0ae20f5c8be813d0f36109c151815d003e09bc073804a807f05b42044039849a005c11e803902f2258429484ca807b085c06184ca807313c427c83d5127a17147f180c30add00de0118039003a00dc01f8941007a301201fc11b0a52005c6e98c04807b093400b823b047a087c49e4039803a076c01bc023049a007401c803d01de10b401b403d804610b400e803908ae020201cc017085a142c01c8475049a03bc29485890226116405b4039885a005c29485890aaa0fe41f883fb0b1a09342028deb0eea08f420f81390d8202842ce4023803a008c01c811d07f6036a01cc13d049a00040778023007200740b29571004e01a4047842d0786025c1b08069049a005c00080ef003a070c12c823d107a157c28240278086009a011c24d003a00f400080ef004600fc09e8043838606f481390a2807f093401e800101de04f4013c02705d606d422d90e0804f42dc22d905e8047008c00e842d07860d8401e824d002e000411d823d043a009c04b855f0386093400080ef027a0962011c01d007a04fc00b8001049a0f740218a8906aa0254034808f0016008c01f839705fa0e7412d816b047608f40b2883d043a077449e83f3012602e43968731041e1d940c385230a1e41d40bc81a509fd025600b804315120d54126803b003a00f400080ef047608f404a813d017a0d341b280d1031e03ca05ec01d007a025401f813d2a32005c0218a8906aa107c0944095817a070c0de90a306324282021c01d007a0c4c000816522fa02540214129849a005c11e958d003a00f400080ef04b204fc20280bd285e0fc4050943d0daa0b5c45e82830b3a155c36486a4817b0e740da90e10616435a021c2130086105c04b803f01ce3e6c4644095802a00f409f80691fb60b2a03cc0171a8900f608e842d07a50076094801d0ac202f40558079007a005c04a8d9a8253093403c80bd06c200f400b842d004e08f205ec079007a121c05dc4a10ad102562a983b1090e12b41ea8941254900f600b858700f210b401e80950aa625842654095807a02ec05e8079085a04a40358021002e093409f800102ca49741768095050607fc16d80dd0d6104a601e812900f100f6055801d00f20ec4202842d017a02ec1b083f7007a042692e8d9a807b11f4ac0837b09021eaa013c40502f22584460401d80f2007421684050aa60ec4295817907aa455c1008570803b01e400e806b076600f400091c909de03d40c9401d849a009c03c842d080a006c115836106c633b47e78ded1f9a4f4c18681ef0b5a4c54a63840b121e0f3c0bc85590aba0de41be80ef23ce1fc43fe8315002e08ec10288012312568c1108e950212043c298801d013a0c044f8401d828a02740a484c3003a05c4a38414995e219ec585409d85ee0d0c3ce879f22ea20eca389307013905161c4837681eb07e40fb84ac80f301e47f480f480f301240a28079000203d6024814504d901e68e890bd272e4df412680ef00f203d422e835306123cfa0a2c0492b4200de00b803680bf005c2c640498092568423e81448093017c26484050092017c29b8fcd01c7531c222405f815647446cd404981564744732820d0b4a038c95c82f5066a37f40a4814f10c24e5c024805f1509053e19a80ab05ea37f412b4149842a4df20a2c4c71051046e1e2811a8287150402a94f508d2021a09dd1b72a22497209ac4fb239104a6216801a824f1174116412588ee4baa086c52d0755042e00b809882072a8c1548aa481eb128c22e8f5721de06dc86440ed85ee247caaa8b4481c303640ef8aaa81b30c6ca8b8879175d034e0699517174d034e53c8a1513ce034c50b40d7878215440ce858881ab07440ea8236818f13ccac440bf970237645c640af885a0ef47338140814f005c21b408184da568420e4037800209b401b8061a6861072026d25f1771) (ReplayFast.packedGroup 6 0x11dc02a80050636352a002c47700aa352c02a8477151e11f423b805501de247ca8b879d0f3e363c8ba91911baa020c23b8d19066612940ee81cf000a2eec6e0801d0622244a02ac0630f3a0154034c91f14c9019622d913480c711f407780552a960ca425c9175107651fc0ac93d52626032c087806314ad015623e80ef06e60152031c5e70cd6467c92e804e80b7110419486cd123e545c17b879d0f3e45ec3d988cb22ea1efc8c880cf019a4f540ac944f0bd20444056898080ab016c23e80ef2a96005c67580611a92019403180550132054c062841f1f7d019623e80ef08fe0222031c49f0bba0172030d54b19d64d84a32925f1a8e2fdc0268ca680bb00745c9405b802e351402d847d01de552c00b805d040a11f400b84771b6e344c6dc84af24be0134665405d99ae36e202dc47d01de016c46593be80b711f407780171b6e0b246658d1104aa1d1a02bd5171b1101561648ca708fa03bc24a85f711ae277c2e189cd064e33ac2bd826280a3005c11e404f801a116c05b404d84e2063a024c017047100b6024802d122a03ac78a4049805a3dba020c04d16e100c647e8dba805701840014029885a00e2012cafb09b62d1200fc2f7003d003e0008025001e000c1db83b3077200c45db40258232000c1db806b07660ee400b80250006238404c87a8804b04d400e400f801a046422e80030d760ecc1dc83b711c24542001c025001e000c1938118804b003c00680250002046485e845b009e44a417a9130804b003c000942f08760c9c132400f801e006e0ed848304a6006c8a083351eb1006e18482f51ea1003e007801b07a60094136803b04d5009670383091db5006e007826d001a00a422e811908ea13243e383e501ee006c3ae91830092001c8e89317004a3d6479a86ed0a221abc19e40258612432c7e290f10a3a07940e4401b8052117413683fd00360092014cf6306124542012c02506123d842298f18804b09dc8a7401b8e1a01248e8801b061243c40d0914e80373d647b081271e69003e007836f05bd003e00b800f004a093400d80ee804b1a6c23a400f801e001c8ee400fa54e003c20e80170aa600942938588804b113c269401b8a1602da007c017086e005c20e858d0d5214847fa800d1e82154c759803b080a4744ad090df08ae11f40f6846304c212c488f801d087e05dc14581cb0ed61db431987410e5239dc214814a801b00348468025085a00a484a801b210e47741c180071e42003c953907c803700348468025085a006c1918f2080370dbc0149095001a423412686f5003500a6006908d004a10b41a98321061241f484380ab1e410096014901b004a3c84006908d00560ef4228907c8053009409f8f20804b01ec0a08025212a0034846807b0052421c06d8e67213a1ad40208e7d20d101060129095001a423403d80290992036a015c025212a0d4c190830920fa421c1198f20804b00348468017086e003484683bb20fa0ed400b824d00364bc4227909c8037421c84f847508b203ba006c0170132006c006831f210d0036012801b001a094c83e402580360bd484a401b87ba003483e80670ad211dc235802b212a010400d8f21022e421c29f8025150a11644fb9367151d009602e81ba80370f74033856908d600ac0209095082201ec08e925d038e41bc02a801b1f1a009416680868037150403d800d20fa2cec00d909720361444309820b081d010684a841100ae42640208f2100a20472020c00d20fa045c84394571faa039c02e8f8d0c2a2cec0204057a12a016c02b8fd480b71844006907d01d23c841ad81170f960e4c8434057a12a1844006907d01be0874102906f00ae3c8408b908700c6185202bd095082201ec0758773023a3e3400d901a8057003483e856908d60f7402783b11e42421c02b802b21320e9c2a280e901d60dc47ea8f8d0f7a06040f880df0ede41a48378205036e4dc2015c00d20fa013c790856908d600ac07494571fa900ae006907d0ad211dc19280670762421c202826508b2427c4bd84e3213a1044a638017234a181499b801d0e2e0bec10f87e0801b0a240068f210216019c1ee802b06b210442b4811b09960a7c0b9892520de3f54074869d27a641a2006c10b080a0f74015835908220ee42b484cb210e128423b846b080e0c94006820121323f54834854500ba4b3c94783708057042c208833906b2019402d84110672019c84a851506b200ac3098611212e4264034901b006a156c837935f210e01c41768fd501d23c82034c41102a9016e034805b005501a6208833906b2019605d857080b7425430890990c26425c208833903fe03141ee806729d6156c99a87b720de421c7ea854d00b606ea015c10b00ca00ac84a851508220ce41ee83750f9a46e41af803500d100ae2088339212a3c84085802b07ba48942b9837480cb104419c909506b2042c1ee806700ee3c8408a802b01d23f5403890990a76159c92e806480ef104419c810b00ce425428a83590ad20f0c470948f08d605cc176909f0a7213ec17f906f21321abc00e8fd505e248dc1ca4069827e406a032c1bf20dd014607480711fa90106309909680533c84184843b075e41f40148f8d0036023a014c0291ce639c403b909f08c6115c79083af20fa00ac21680690146071c7ea80e509761c9c3ec86bb071500a603b909f0aba)))) (q (q (ReplayFast.packedGroup 6 0x1d68b3802e80e7001408f40719bb200ba035d2bb005d0186aa7802e80b73a3c0174057800a488a02ac00508e5013e078802e808302c40174031883600ba012c0050961004e00b8d88801700142224009802e001401d801d000e1b1c1a0800101b60e1ca88824b0192029c0d4843b027608f442a81ad01a5001e053803b06820ed4003800908ea013c0774009800a001c053857b0b0212041e083b508f6158c21d841100760d0400e86bd00160024258811f0026564c028801985ee06343d087190c32186c2f385a528e9004e0a080f927a10026002800d0682129c23880ef08b62f6c8824007800a005c053857b0b0212041e083b508f610ec01d8341003a001c097812d2b2e03240d8894100121af4233800b09620f642cd888f09c6034c60282b5055e08f40c48c9880173acc2278ef28013005c00280a7076a565c4a083c10af6160423d843b00760d0400e830f08de12ac11e843901a6076460281d303123f340fc81cd28ae168a003c03b027210ec00e802f014e0ed41e080070012381c72f8eb323563b1c05592bb03023a02004c005002e0d04053857b0b02004c004800b057226f400c93d1050a473c14c941705050066002801709021b0c4158023047a0f6c026843927e9004e00b802f000e0d0407780a70af6160424083c1076a004c09080210032008c11e80d5009a10e40208c05051e0a6c95e81fd03f60d1433482b5199e16bc6604019a0ce4bb402680228027001400b834101de043c053857b0b02120423d80c9026e190c0d880192a5603ec07e84b1047a4fec905843905060b4436a809d25d9001e0178017068203bc08780a70af6160424083c108f60044009800711f63484095807325760324011823d0872034c60281f525da027412482db088e016a00ec03b011e00bc00b801d00622b248b38017063a0c5c0124031863600bc8b38098803b005c017809b0636007402b401f927200ba00ec09b003a10b4036813d003e092c26d82f3137a020495380c2803f005c036810f110a00c200ec061000a101427a848500aa00bc17b84c511a60f7418d81dd068201c4049801f012a25540ac810f00d6025c1998975003a02b2035c8790a8635e433b829c80c3005c017831b00ad00ee126803b00f10176163802e807709346a3803b00a2001424282c92b1a020c46b8439013e170c053857b04c60184077804300ba0d64035925d076e1acc5c9406b81de036c09e808d009e2e4c0ca843280c315ec16e405dab1a021c25b86470592110401780b10296041c6534043862201d201dcb051a9200bc6ec8087007655240448c53008601840774043a4be329caa0805c807700ec6a3824b1a9500ee0178dd9010e030400b8405085a01b49be813d07a610741fd83f11a96163426d8005005e00ec32192bb008601aa00fc01722ea1e7400f955500f101a6a8b802e80972c7c47e8da2805f0934532800500d205340178a8b090a0b240538a45009610e446b84f90af6098c1548a568097005c544802f009629e203ac4f7004501a60b28017005e0782025c1eb144900be05d802e806f00fc061402f80da00dc03480850682012c9be813d005e10bc024402f800a1b4c20282e90172005c2c6802f084608e2025c001010a0d040348037009601d205cc0b9023901d600b8069049616341e9404b802e01d48ea82d5047100de03480bd006e00fe036838700ea4c5c27e4037802e02f403486d3080a031427a824b0a2600dc01f82e1018e108c066854f25ce05e41ea841d000a4d449e588472476080a01fc005080a09cc364803f009500de05e8036819b24f40cc40c785c217144348198818b02f402f80c3806e0f4a060c0050b4d02f600285688177140c034406d800a15a40014069951e01a40368085148a10d4512406982ca27dc00b8a8f151201a4262808505ee211451a88cb262619ac47c8a5705622a2caa0801d141901a60b289f7151e02ec0428a85017a01a4aa5808514ae0ccc1229385110502f60028a4524be14c454640bb951e021401d8165150a27dc03480bb25c2295c00b8085068208f40c7806dab1a01b205dc9f7150a20fc420884323221d6c38e8d1106ae37545228a250322295a034c01700d102e606d803f2699019e0338002816f0014172826e80df1064037403388b600ca056c017176902ae0e0838e814b0f0c10940a3802e10f204fc4192b15026e00b8b268133005c60e4097802e344a04ac01718ed024e00b8db8811f005c6db4087849a34f2041c41913bd01de31e935480e3005c4d2406b802e0cba031c3330bdd016e00280a50962482c3cd4005849a001202ac0171b7500162358477000a2cb402d8055000a11f4077846b0cde2ca202dc05b05ee11dc235800508fa03bc2068b2c80b711ac0028b0480ab001423589f7000a11ac5828055000a11f4077846b09720bdc02d86cd063a555420695170f3a1e7c3d186790cea20ec8c886f90bd2018c59582c91a222b8a031c47d01de12e416084410f2d016e23b846b000a2cb202ac46b002e2c9c002c05508ee0014098847d002e03bc235805b0bb651fc8ba879d22e603b40d7405b80c60154002847d01de12e4aa4805b18a5018e02a8477000a005c03140698a1208fa031c50927aa210c38e806880ab001402a846b08ee04c425c82871111015623b8d4a800b11dc02a80171b76) (ReplayFast.packedGroup 5 0xfc1e940078006362c01d801f000b2ca4001c007000a000c004800b079a003c052400b80760d0400e8007000a0024001800b0932158c23d800d221e014400880ef0826026400c894080231ea435e94a0801b101408540098006002c00485810d2612ca004c00b080a1a4caa386c8800b001c005849b080a01fc002803b003a04f409c801b00124d5c008800d04961224091812d002a0ec4044838d180a19ac0f480ad02050056005840503e611b4363400d8016101400d810f068203bc00681f30d8e157497f400d801610149ab801b000a0d0423d8581001a12cc7a8904b21860114028816b0382096c05082928023002c8f18b3b057200a2004c007001100362028031119e0bdc1a1879d22ea20eca38804b164222742608366801304e4005840502161352003c03b000e10b4036813d001200ac216834100da04f400482e1027210ec1fd83f907e2028c008800d0d861544039893d267a075c024400d87e20fe41fd842d05c20dac26482b9001a155402886d501390036170806f001900460a392bf00d5003602b808102f2152499e400981864bcc363400780760d04053800707760ef40068023043e1b1c364866b0a66108c42a8008801b029c00383bd077600ec36486c7015e19ac0088341001a008a008d1cf10a900362708009815a2ab2003c0a7082200ec1a0801d000e1b1c00480ef00a2004406d807b027a04fc046800d004600cc0128065004200b4065821d03f2013c00a8735155a45d418d947e804b0d0401186c901de19ac01e821f0106009404b80b1009a433401340258d92136c211815b0a6a00540558047062e01a2010c00700760d0400480ef0022036c09e800d006604fc00e8065005a392401d8341003a029c003800900a2004406d813f01de04f40068065006600b40fe81f90046073c1d4843b0042129c25491d90bfe03fc03180b7043601da010c03b003a0d040038009014e1b1c028801101b604fc077813d001a0194019802d03f2008c27086c923160ea4046808b004a008404887bb005e1e6c931930b012a0b2403bc01516e20aa45c1403388b644c2017c0db0abe224414a86cf04f600b489890510066432a016c60d20aa114488c402582021ccc448879a802300ec1a080070012029c363843b23960edc1c3817b0aba497447d806b00460044364814100ee00b49058f25004900b6270879b12b24c2a014c02d005d005e00b80288163038401740ad81b200ba055c0bf005d00e600b8038813f04cc017409d802e0a0a002c005090902660028260812f005c99b4095802e219a049c98f005d023e00b943c811300144cf408590ee00ba040c0050b39)) (q (ReplayFast.packedGroup 4 0x46001800701690036006824d000e2c12006c00704a2001c00a8069164200440068b36802b1344001824d000e1e7441d93bf01de01a458c800d8006001c006842d00a60ac457a400d800a001c000800d00722ab2009c0070135004600180bd0659003e001824d000e003c25e8b08801f000c158800700062bfc40e8eea801b0d24001400980fa122c02c85ad111e0f543008054800f09340288003000e00240438041049a259403c810b00e235243688083062215ac2d285c30c8e017462984f71a9600348c887c500b6021403083ed07de0b14653849107a200d431c8209031e14e4675810506ba37c404984ec801b000c1268079021620649d08b9280130c6c0348003000e004c48f87a10e32042c00480830b4a4e845d3400980060c6c3a98d8c800f001c0028008800f56340038dc10166058c00140078006563412680071a920bdc48f83c90f3a097c8ba89a900cd001e0018329098a4d8408c800104fa4e42002c6a90007059401d800506360d040038003123e1e7c419800d0b4a382c6de85d9013d003601d8005123e1e7c8c8831b0682000c006800f0002027c688944f199a02a4008935100be09b2008c30d011d003e01d8005123e1e748ba831b0682001c0779471021e01b2006c0bd000d002e02f8036801301b405e813d00be) (q (ReplayFast.packedGroup 2 0x340058c0b00ea0adc18a82cf15c1002e126800d00860012004c0070006004c002800d03d601a418a8507056e2af2002c007002200040098071163100061268007000a0034005842d09ae0054000807d002e0024054800f09ce0d42004c42d04ba12b41b18008802b0934001847f01dd002e002800b0019) (ReplayFast.packedGroup 0 0x594003824d160a0034002800100d2002418a82ce8003000c00380050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31533 : (runProg 6 (evenMask 217) (s31533,get4 s31533 0) p31533).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h28 h39 h42 h44 h64 h72 h76 h80 h84 h88 h103 h106 h108 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s31533 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3795,(R (R Z7151 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z1140,(R (R Z4785 u72 72) u84 84),Z1140,Z1140⟩,⟨Z1968,(R (R Z5465 u39 39) u103 103),Z1968,Z1968⟩,⟨Z2835,Z6016,Z2835,Z2835⟩⟩,⟨⟨Z160,(R Z4044 u72 72),Z7364,Z160⟩,⟨(R u28 Z1368 28),(R Z4874 u72 72),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u44 Z2248 44),Z5573,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3026,(R (R Z6398 u64 64) u128 128),Z3026,Z3026⟩⟩,⟨⟨Z455,Z4354,Z7738,Z455⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5257,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2515 113),Z5669,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3259 u128 128),Z6718,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z905,Z4584,Z905,Z905⟩,⟨(R Z1813 u103 103),(R Z5354 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2668,Z5787,Z2668,Z2668⟩,⟨Z3540,Z6918,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3835,Z7206,(R u65 Z34 65)⟩,⟨(R u88 Z1182 88),(R Z4803 u72 72),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z2049,(R (R Z5486 u39 39) u103 103),Z2049,Z2049⟩,⟨Z2872,Z6088,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z232 65),Z4232,Z7491,(R u65 Z232 65)⟩,⟨(R Z1409 u92 92),(R Z5194 u84 84),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2319 109),Z5596,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3046,Z6538,Z3046,Z3046⟩⟩,⟨⟨(R u76 Z541 76),Z4404,Z7770,(R u76 Z541 76)⟩,⟨(R u29 Z1565 29),Z5284,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),Z5698,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3351,(R (R Z6778 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨Z962,(R (R Z4631 u39 39) u103 103),Z962,Z962⟩,⟨(R u44 Z1832 44),(R Z5378 u84 84),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2726 113),Z5815,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3617,Z6963,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,Z7253,(R u65 Z66 65)⟩,⟨(R u29 Z1255 29),(R Z4828 u72 72),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 (R u42 Z2084 42) 45),Z5516,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u113 Z2933 113),Z6160,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z4266 u84 84),(R (R Z7538 u64 64) u128 128),(R (R Z295 u72 72) u78 78)⟩,⟨(R u28 (R Z1439 u12 12) 28),Z5213,(R u28 (R Z1439 u12 12) 28),(R u28 (R Z1439 u12 12) 28)⟩,⟨(R u45 Z2394 45),(R (R Z5617 u39 39) u103 103),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3100 u92 92) u128 128),Z6586,(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4455,(R (R Z7807 u64 64) u128 128),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1606,Z5307,Z1606,Z1606⟩,⟨(R u49 Z2579 49),(R (R Z5726 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3427,(R (R Z6847 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u28 Z1003 28),Z4680,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1863,(R Z5405 u84 84),Z1863,Z1863⟩,⟨Z2768,(R (R Z5837 u39 39) u103 103),Z2768,Z2768⟩,⟨Z3668,Z7024,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4016 u72 72),Z7315,(R u1 Z103 1)⟩,⟨Z1332,(R Z4849 u72 72),Z1332,Z1332⟩,⟨Z2209,Z5547,Z2209,Z2209⟩,⟨(R Z2993 u106 106),(R (R Z6232 u64 64) u128 128),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4310 u84 84),Z7599,(R (R Z351 u72 72) u103 103)⟩,⟨(R u93 Z1492 93),Z5238,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2491 49),Z5646,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3182 u46 46) u64 64),Z6680,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z776,Z4510,Z776,Z776⟩,⟨Z1750,(R Z5335 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2617 113),Z5758,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3489,(R (R Z6882 u64 64) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z1102,Z4726,Z1102,Z1102⟩,⟨Z1934,Z5430,Z1934,Z1934⟩,⟨Z2784,Z5956,Z2784,Z2784⟩,⟨Z3735,Z7092,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R (R Z7171 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z1167,(R (R Z4789 u72 72) u84 84),Z1167,Z1167⟩,⟨Z1973,Z5472,Z1973,Z1973⟩,⟨(R Z2839 u103 103),(R (R Z6028 u64 64) u128 128),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R Z165 u12 12),Z4196,Z7371,(R Z165 u12 12)⟩,⟨Z1376,(R (R (R Z4879 u39 39) u72 72) u103 103),Z1376,Z1376⟩,⟨(R u44 (R u42 Z2256 42) 44),Z5577,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨Z3031,Z6412,Z3031,Z3031⟩⟩,⟨⟨(R u76 Z488 76),Z4364,Z7743,(R u76 Z488 76)⟩,⟨(R u93 Z1528 93),Z5266,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2519 113),Z5674,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3317,(R (R Z6730 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z926,Z4597,Z926,Z926⟩,⟨Z1818,(R Z5359 u84 84),Z1818,Z1818⟩,⟨(R Z2677 u84 84),(R (R Z5792 u39 39) u103 103),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3575,Z6926,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3857,Z7213,(R u1 Z38 1)⟩,⟨Z1193,(R Z4810 u72 72),Z1193,Z1193⟩,⟨(R Z2053 u39 39),Z5498,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u88 Z2879 88),(R (R Z6099 u64 64) u128 128),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨Z247,Z4240,Z7498,Z247⟩,⟨(R u28 Z1414 28),(R Z5198 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2323 109),Z5603,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3052,Z6552,Z3052,Z3052⟩⟩,⟨⟨(R u76 Z545 76),Z4422,(R (R Z7775 u64 64) u128 128),(R u76 Z545 76)⟩,⟨(R u29 Z1569 29),(R (R Z5289 u39 39) u103 103),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2551 113),Z5703,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,Z6803,Z3357,Z3357⟩⟩,⟨⟨Z982,(R (R Z4636 u39 39) u103 103),Z982,Z982⟩,⟨(R u44 Z1836 44),(R Z5385 u84 84),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2742,(R (R Z5825 u39 39) u103 103),Z2742,Z2742⟩,⟨Z3632,Z6992,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3984 u72 72),Z7269,(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),(R Z4834 u72 72),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z5526,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u42 Z2952 42),Z6178,(R u42 Z2952 42),(R u42 Z2952 42)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R Z4278 u84 84),Z7555,(R (R Z299 u72 72) u78 78)⟩,⟨(R u29 Z1472 29),Z5218,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2411 109),(R (R Z5627 u39 39) u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R Z6599 u64 64) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z3104 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4470,(R (R Z7817 u64 64) u128 128),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5311,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z5730 u39 39) u103 103),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3452,(R (R Z6855 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z1042,Z4690,Z1042,Z1042⟩,⟨(R Z1868 u108 108),(R Z5409 u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2772,Z5856,Z2772,Z2772⟩,⟨Z3679,(R (R Z7035 u64 64) u128 128),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z7319 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1350,(R Z4857 u72 72),Z1350,Z1350⟩,⟨Z2232,(R (R Z5551 u39 39) u103 103),Z2232,Z2232⟩,⟨(R Z2998 u106 106),Z6256,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z360,Z4319,(R (R Z7611 u64 64) u128 128),Z360⟩,⟨(R u93 Z1496 93),Z5243,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2498 49),Z5653,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R Z3206 u128 128),Z6692,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R (R Z4523 u39 39) u103 103),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1761,(R Z5340 u84 84),Z1761,Z1761⟩,⟨Z2647,(R (R Z5764 u39 39) u103 103),Z2647,Z2647⟩,⟨Z3500,Z6888,Z3500,Z3500⟩⟩,⟨⟨(R Z1118 u24 24),(R Z4769 u72 72),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1943,Z5440,Z1943,Z1943⟩,⟨Z2789,Z5964,Z2789,Z2789⟩,⟨Z3758,Z7099,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,Z7178,(R u65 Z24 65)⟩,⟨(R Z1172 u24 24),(R (R Z4795 u72 72) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2030,Z5477,Z2030,Z2030⟩,⟨Z2846,Z6046,Z2846,Z2846⟩⟩,⟨⟨Z194,Z4206,Z7385,Z194⟩,⟨Z1401,(R Z4894 u72 72),Z1401,Z1401⟩,⟨(R u45 Z2306 45),Z5582,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3035,Z6428,Z3035,Z3035⟩⟩,⟨⟨Z525,Z4374,Z7754,Z525⟩,⟨(R u93 Z1535 93),Z5271,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),(R (R Z5682 u39 39) u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3323,Z6742,Z3323,Z3323⟩⟩,⟨⟨(R Z931 u84 84),Z4612,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u44 Z1823 44),(R Z5363 u84 84),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2682 49),Z5802,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3589,Z6949,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,Z7219,(R u1 Z42 1)⟩,⟨(R u88 Z1236 88),(R Z4816 u72 72),(R u88 Z1236 88),(R u88 Z1236 88)⟩,⟨Z2070,Z5502,Z2070,Z2070⟩,⟨Z2893,Z6115,Z2893,Z2893⟩⟩,⟨⟨(R u14 Z262 14),Z4247,Z7526,(R u14 Z262 14)⟩,⟨(R u28 Z1420 28),(R Z5203 u84 84),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 Z2328 109),Z5607,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u28 Z3061 28),Z6564,(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨Z551,Z4434,(R (R Z7786 u64 64) u128 128),Z551⟩,⟨(R u93 Z1583 93),Z5299,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2555 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3378,Z6813,Z3378,Z3378⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4640 u39 39) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1847,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1847,Z1847⟩,⟨Z2749,(R (R Z5829 u39 39) u103 103),Z2749,Z2749⟩,⟨Z3641,Z7001,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3992 u72 72),(R (R Z7282 u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1307,(R Z4838 u72 72),Z1307,Z1307⟩,⟨(R u44 (R u42 Z2151 42) 44),Z5532,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u42 Z2965 42),Z6198,(R u42 Z2965 42),(R u42 Z2965 42)⟩⟩,⟨⟨Z308,(R (R (R Z4284 u39 39) u84 84) u103 103),(R (R Z7560 u64 64) u128 128),Z308⟩,⟨(R u93 Z1484 93),Z5226,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2424 109),(R (R Z5631 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6628 u64 64) u128 128),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R Z4483 u39 39) u103 103),(R (R Z7842 u64 64) u128 128),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2603 113),Z5743,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3458,(R (R Z6862 u64 64) u128 128),Z3458,Z3458⟩⟩,⟨⟨(R u93 Z1076 93),Z4702,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1879 45),(R Z5415 u84 84),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2776,Z5861,Z2776,Z2776⟩,⟨Z3710,Z7059,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4034 u72 72),Z7353,(R u65 Z127 65)⟩,⟨(R Z1355 u92 92),(R Z4864 u72 72),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2237 u108 108),Z5556,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3006,(R (R Z6290 u64 64) u128 128),Z3006,Z3006⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4332,(R (R Z7622 u64 64) u128 128),(R (R Z378 u16 16) u24 24)⟩,⟨Z1500,Z5247,Z1500,Z1500⟩,⟨(R u113 Z2507 113),Z5660,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3211,Z6704,Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4538,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1787 u39 39),(R (R (R Z5344 u39 39) u84 84) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2652,Z5775,Z2652,Z2652⟩,⟨Z3524,Z6903,Z3524,Z3524⟩⟩,⟨⟨(R u88 Z1124 88),(R Z4773 u72 72),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1951,Z5449,Z1951,Z1951⟩,⟨Z2815,Z5990,Z2815,Z2815⟩,⟨Z3763,Z7131,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,Z7185,(R u65 Z28 65)⟩,⟨(R u88 Z1178 88),(R Z4799 u72 72),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2045,(R (R Z5482 u39 39) u103 103),Z2045,Z2045⟩,⟨(R (R Z2865 u24 24) u64 64),Z6070,(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4222 u39 39) u103 103),(R (R Z7394 u64 64) u128 128),(R u1 Z207 1)⟩,⟨Z1405,(R Z4900 u72 72),Z1405,Z1405⟩,⟨(R u109 Z2315 109),(R (R Z5590 u39 39) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3042,(R (R Z6446 u64 64) u128 128),Z3042,Z3042⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4392 u39 39) u103 103),(R (R Z7762 u64 64) u128 128),(R Z534 u12 12)⟩,⟨(R u29 Z1555 29),(R (R Z5277 u39 39) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),(R (R Z5686 u39 39) u103 103),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3335,(R (R Z6763 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨Z936,(R (R Z4626 u39 39) u103 103),Z936,Z936⟩,⟨Z1828,(R Z5371 u84 84),Z1828,Z1828⟩,⟨(R u113 Z2708 113),Z5807,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3596,Z6956,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,Z7248,(R u65 Z62 65)⟩,⟨(R u88 (R Z1251 u72 72) 88),(R Z4824 u72 72),(R u88 (R Z1251 u72 72) 88),(R u88 (R Z1251 u72 72) 88)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5507,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2916,Z6148,Z2916,Z2916⟩⟩,⟨⟨Z270,(R Z4256 u84 84),Z7534,Z270⟩,⟨(R u28 Z1428 28),(R Z5207 u84 84),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨Z2382,Z5613,Z2382,Z2382⟩,⟨(R u44 (R u28 Z3068 28) 44),Z6572,(R u44 (R u28 Z3068 28) 44),(R u44 (R u28 Z3068 28) 44)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4446,(R (R Z7795 u64 64) u128 128),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1593 93),Z5303,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2575,Z5715,Z2575,Z2575⟩,⟨Z3395,Z6840,Z3395,Z3395⟩⟩,⟨⟨Z993,(R (R Z4646 u39 39) u103 103),Z993,Z993⟩,⟨Z1854,(R (R (R Z5395 u39 39) u84 84) u103 103),Z1854,Z1854⟩,⟨Z2757,(R (R Z5833 u39 39) u103 103),Z2757,Z2757⟩,⟨Z3647,Z7007,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3999 u72 72),Z7307,(R u1 Z99 1)⟩,⟨Z1317,(R Z4843 u72 72),Z1317,Z1317⟩,⟨(R u44 Z2197 44),Z5542,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z2983,Z6218,Z2983,Z2983⟩⟩,⟨⟨(R Z347 u72 72),(R Z4298 u84 84),Z7592,(R Z347 u72 72)⟩,⟨(R u93 Z1488 93),Z5231,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u80 Z2470 80),Z5642,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3158,Z6668,Z3158,Z3158⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4496,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1712,(R Z5330 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2613 113),Z5752,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3464,(R (R Z6873 u64 64) u128 128),Z3464,Z3464⟩⟩,⟨⟨(R u93 Z1088 93),Z4715,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1917 109),Z5425,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2780,Z5867,Z2780,Z2780⟩,⟨Z3729,Z7085,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z139,(R Z4039 u72 72),Z7358,Z139⟩,⟨(R Z1359 u92 92),(R (R (R Z4868 u39 39) u72 72) u103 103),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2241,(R (R Z5563 u39 39) u103 103),Z2241,Z2241⟩,⟨Z3016,Z6366,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4339 u39 39) u103 103),(R (R Z7632 u64 64) u128 128),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),Z5253,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2511 113),(R (R Z5664 u39 39) u103 103),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3235 u64 64),(R (R Z6712 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4560 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1799,(R Z5350 u84 84),Z1799,Z1799⟩,⟨Z2660,Z5782,Z2660,Z2660⟩,⟨Z3533,Z6912,Z3533,Z3533⟩⟩,⟨⟨(R u88 Z1134 88),(R Z4780 u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1962,Z5458,Z1962,Z1962⟩,⟨Z2822,Z5998,Z2822,Z2822⟩,⟨Z3769,Z7139,Z3769,Z3769⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,Z7160,(R u1 Z5 1)⟩,⟨Z1146,(R (R Z4786 u72 72) u84 84),Z1146,Z1146⟩,⟨Z1969,Z5467,Z1969,Z1969⟩,⟨(R Z2836 u103 103),Z6020,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z162 u12 12),(R Z4046 u72 72),Z7365,(R Z162 u12 12)⟩,⟨(R u28 Z1369 28),(R Z4875 u72 72),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u44 Z2250 44),Z5574,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3028,(R (R Z6399 u64 64) u128 128),Z3028,Z3028⟩⟩,⟨⟨Z459,Z4356,Z7739,Z459⟩,⟨(R u29 Z1509 29),Z5258,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2516 113),Z5670,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3260 u128 128),Z6723,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z906,(R (R Z4590 u39 39) u103 103),Z906,Z906⟩,⟨(R Z1814 u103 103),(R (R (R Z5355 u39 39) u84 84) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2671,Z5788,Z2671,Z2671⟩,⟨Z3542,Z6922,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3850,Z7209,Z35⟩,⟨(R u88 Z1183 88),(R Z4804 u72 72),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2050,(R (R Z5487 u39 39) u103 103),Z2050,Z2050⟩,⟨(R u88 Z2873 88),Z6092,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u65 Z233 65),Z4234,Z7492,(R u65 Z233 65)⟩,⟨(R Z1410 u92 92),(R Z5195 u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2320 109),Z5598,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3047,Z6540,Z3047,Z3047⟩⟩,⟨⟨(R u76 Z542 76),Z4408,Z7771,(R u76 Z542 76)⟩,⟨(R u29 Z1566 29),(R (R Z5286 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),Z5699,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3352,Z6793,Z3352,Z3352⟩⟩,⟨⟨Z979,(R (R Z4632 u39 39) u103 103),Z979,Z979⟩,⟨(R u44 Z1833 44),(R Z5380 u84 84),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2731,Z5816,Z2731,Z2731⟩,⟨Z3618,Z6965,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,Z7259,(R u65 Z67 65)⟩,⟨Z1278,(R Z4829 u72 72),Z1278,Z1278⟩,⟨(R u109 Z2121 109),Z5521,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2934 113),(R (R Z6166 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4270 u84 84),(R (R Z7545 u64 64) u128 128),(R Z296 u72 72)⟩,⟨(R u29 Z1468 29),(R (R Z5214 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),Z5622,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R (R Z3101 u92 92) u108 108) u128 128),Z6588,(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R (R Z3101 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4458,(R (R Z7811 u64 64) u128 128),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5308,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2586 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3428,Z6848,Z3428,Z3428⟩⟩,⟨⟨(R u28 Z1004 28),Z4682,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1865 u108 108),(R Z5406 u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2769,Z5853,Z2769,Z2769⟩,⟨Z3670,Z7025,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4017 u39 39) u72 72) u103 103),Z7316,(R u1 Z104 1)⟩,⟨Z1341,(R Z4850 u72 72),Z1341,Z1341⟩,⟨Z2229,Z5548,Z2229,Z2229⟩,⟨(R Z2995 u106 106),Z6238,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R Z352 u103 103),Z4313,Z7602,(R Z352 u103 103)⟩,⟨(R u93 Z1493 93),(R (R Z5239 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2492 49),Z5650,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3201,(R (R Z6686 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4518,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1751,(R Z5337 u84 84),Z1751,Z1751⟩,⟨Z2628,Z5760,Z2628,Z2628⟩,⟨Z3493,(R (R Z6883 u64 64) u128 128),Z3493,Z3493⟩⟩,⟨⟨Z1105,Z4730,Z1105,Z1105⟩,⟨Z1936,Z5433,Z1936,Z1936⟩,⟨Z2785,Z5958,Z2785,Z2785⟩,⟨Z3739,Z7093,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R (R Z7172 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R Z1169 u24 24),(R (R Z4790 u72 72) u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1974,(R (R Z5473 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2840,Z6030,Z2840,Z2840⟩⟩,⟨⟨(R u76 Z176 76),Z4198,Z7375,(R u76 Z176 76)⟩,⟨Z1380,(R (R (R Z4880 u39 39) u72 72) u103 103),Z1380,Z1380⟩,⟨(R u44 (R Z2267 u12 12) 44),Z5578,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3032,Z6414,Z3032,Z3032⟩⟩,⟨⟨(R u76 Z499 76),Z4366,Z7745,(R u76 Z499 76)⟩,⟨(R u93 Z1530 93),Z5267,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2520 113),Z5675,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3319,Z6734,Z3319,Z3319⟩⟩,⟨⟨Z927,Z4604,Z927,Z927⟩,⟨(R u44 Z1820 44),(R Z5360 u84 84),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R Z2678 u84 84),(R (R Z5793 u39 39) u103 103),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3581,Z6930,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,(R (R Z7214 u64 64) u128 128),(R u1 Z39 1)⟩,⟨Z1200,(R Z4811 u72 72),Z1200,Z1200⟩,⟨Z2056,Z5499,Z2056,Z2056⟩,⟨(R u88 Z2882 88),(R (R Z6100 u64 64) u128 128),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u14 Z249 14),Z4241,(R (R Z7500 u64 64) u128 128),(R u14 Z249 14)⟩,⟨(R u28 Z1415 28),(R Z5199 u84 84),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2324 109),Z5604,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3054,Z6554,Z3054,Z3054⟩⟩,⟨⟨(R u76 Z546 76),Z4426,Z7782,(R u76 Z546 76)⟩,⟨(R u93 Z1580 93),(R (R Z5290 u39 39) u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2552 113),Z5705,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3359,(R (R Z6805 u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R Z983 u84 84),(R (R Z4637 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1837,(R Z5386 u84 84),Z1837,Z1837⟩,⟨Z2743,(R (R Z5826 u39 39) u103 103),Z2743,Z2743⟩,⟨Z3633,Z6993,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3986 u72 72) u84 84),(R (R Z7271 u64 64) u128 128),(R u65 Z71 65)⟩,⟨(R u93 Z1292 93),(R Z4835 u72 72),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5527,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨(R u42 Z2958 42),Z6182,(R u42 Z2958 42),(R u42 Z2958 42)⟩⟩,⟨⟨Z300,(R Z4280 u84 84),(R (R Z7556 u64 64) u128 128),Z300⟩,⟨(R u29 Z1474 29),Z5219,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2412 109),(R (R Z5628 u39 39) u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6600 u64 64) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4474,Z7834,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5312,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z5731 u39 39) u103 103),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3454,Z6857,Z3454,Z3454⟩⟩,⟨⟨(R u29 Z1044 29),Z4692,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1869 u108 108),(R Z5410 u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2773,Z5857,Z2773,Z2773⟩,⟨Z3689,Z7037,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4028 u72 72),Z7322,(R u65 Z118 65)⟩,⟨Z1352,(R Z4858 u72 72),Z1352,Z1352⟩,⟨Z2233,Z5553,Z2233,Z2233⟩,⟨Z2999,Z6272,Z2999,Z2999⟩⟩,⟨⟨Z366,Z4322,Z7618,Z366⟩,⟨(R u93 Z1497 93),Z5244,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2502 49),(R (R Z5655 u39 39) u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3207 u128 128),Z6694,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4524 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1762 u106 106),(R Z5341 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,(R (R Z5765 u39 39) u103 103),Z2649,Z2649⟩,⟨Z3503,Z6892,Z3503,Z3503⟩⟩,⟨⟨(R Z1119 u24 24),(R Z4770 u72 72),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R Z1946 u46 46),Z5442,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2792,Z5974,Z2792,Z2792⟩,⟨Z3759,Z7101,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3821,Z7179,(R u65 Z25 65)⟩,⟨(R Z1173 u24 24),(R (R Z4796 u72 72) u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2041,Z5478,Z2041,Z2041⟩,⟨Z2852,Z6062,Z2852,Z2852⟩⟩,⟨⟨(R u1 Z195 1),Z4207,Z7386,(R u1 Z195 1)⟩,⟨Z1402,(R Z4896 u72 72),Z1402,Z1402⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5583,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3037,Z6432,Z3037,Z3037⟩⟩,⟨⟨Z529,Z4378,Z7756,Z529⟩,⟨(R Z1552 u78 78),Z5273,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u49 Z2524 49),(R (R Z5683 u39 39) u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3325,Z6746,Z3325,Z3325⟩⟩,⟨⟨(R Z932 u84 84),Z4616,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1824,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2687 49),Z5803,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3591,Z6950,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,Z7221,(R u1 Z43 1)⟩,⟨(R u88 Z1242 88),(R Z4817 u72 72),(R u88 Z1242 88),(R u88 Z1242 88)⟩,⟨Z2073,Z5503,Z2073,Z2073⟩,⟨(R u49 Z2895 49),Z6130,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z263,Z4250,Z7527,Z263⟩,⟨(R u28 Z1422 28),(R Z5204 u84 84),(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u109 Z2357 109),Z5608,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u44 (R u28 Z3062 28) 44),(R (R Z6566 u64 64) u128 128),(R u44 (R u28 Z3062 28) 44),(R u44 (R u28 Z3062 28) 44)⟩⟩,⟨⟨Z554,Z4435,(R (R Z7790 u64 64) u128 128),Z554⟩,⟨(R u93 Z1590 93),Z5300,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2556 113),Z5712,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3385,Z6815,Z3385,Z3385⟩⟩,⟨⟨Z988,(R (R Z4642 u39 39) u103 103),Z988,Z988⟩,⟨Z1848,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1848,Z1848⟩,⟨Z2750,(R (R Z5830 u39 39) u103 103),Z2750,Z2750⟩,⟨Z3642,Z7003,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3994 u72 72),Z7284,(R u1 Z90 1)⟩,⟨(R u28 Z1309 28),(R Z4839 u72 72),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R (R Z5534 u39 39) u103 103),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z2973,Z6210,Z2973,Z2973⟩⟩,⟨⟨(R Z323 u39 39),(R Z4292 u84 84),(R (R Z7565 u64 64) u128 128),(R Z323 u39 39)⟩,⟨(R u93 Z1485 93),(R (R Z5227 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2435,Z5638,Z2435,Z2435⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6656,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z724,Z4490,(R (R Z7847 u64 64) u128 128),Z724⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5322 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2604 113),Z5748,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,Z6869,Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1077 93),Z4706,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1894 u39 39),(R Z5416 u84 84),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2777,Z5863,Z2777,Z2777⟩,⟨Z3715,Z7066,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4035 u72 72),Z7354,(R u65 Z128 65)⟩,⟨(R Z1356 u92 92),(R Z4865 u72 72),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2238 u108 108),(R (R Z5560 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3009,(R (R Z6292 u64 64) u128 128),Z3009,Z3009⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4334,(R (R Z7626 u64 64) u128 128),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1501 29),Z5249,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),Z5661,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3232 u64 64),(R (R Z6706 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4550,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1788 u39 39),(R Z5347 u84 84),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2653,Z5777,Z2653,Z2653⟩,⟨Z3525,Z6904,Z3525,Z3525⟩⟩,⟨⟨(R u88 Z1125 88),(R Z4774 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1954,Z5454,Z1954,Z1954⟩,⟨Z2817,Z5992,Z2817,Z2817⟩,⟨Z3764,Z7133,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,(R (R Z7187 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u88 Z1179 88),(R Z4800 u72 72),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2046,(R (R Z5483 u39 39) u103 103),Z2046,Z2046⟩,⟨(R (R Z2866 u24 24) u64 64),Z6080,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4223 u39 39) u103 103),Z7395,(R u65 Z221 65)⟩,⟨Z1406,(R Z4901 u72 72),Z1406,Z1406⟩,⟨(R u109 Z2316 109),Z5592,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3043,(R (R Z6448 u64 64) u128 128),Z3043,Z3043⟩⟩,⟨⟨(R Z536 u12 12),Z4401,(R (R Z7765 u64 64) u128 128),(R Z536 u12 12)⟩,⟨(R u29 Z1556 29),Z5279,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),Z5693,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3337,Z6769,Z3337,Z3337⟩⟩,⟨⟨Z941,(R (R Z4627 u39 39) u103 103),Z941,Z941⟩,⟨(R u44 Z1829 44),(R Z5373 u84 84),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2713 113),Z5808,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3613,Z6957,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,Z7249,(R u65 Z63 65)⟩,⟨(R u88 (R (R Z1252 u72 72) u84 84) 88),(R Z4825 u72 72),(R u88 (R (R Z1252 u72 72) u84 84) 88),(R u88 (R (R Z1252 u72 72) u84 84) 88)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5508,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),Z6152,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z283,(R Z4258 u84 84),Z7535,Z283⟩,⟨(R u28 Z1431 28),Z5208,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u45 Z2383 45),Z5614,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u44 (R u28 Z3072 28) 44),Z6578,(R u44 (R u28 Z3072 28) 44),(R u44 (R u28 Z3072 28) 44)⟩⟩,⟨⟨(R u76 Z593 76),Z4448,(R (R Z7796 u64 64) u128 128),(R u76 Z593 76)⟩,⟨(R u93 Z1594 93),Z5304,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2576 49),Z5716,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3399,Z6842,Z3399,Z3399⟩⟩,⟨⟨(R u28 Z997 28),(R (R Z4647 u39 39) u103 103),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1856,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1856,Z1856⟩,⟨Z2762,(R (R Z5834 u39 39) u103 103),Z2762,Z2762⟩,⟨Z3649,Z7010,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4002 u72 72),Z7310,(R u1 Z100 1)⟩,⟨(R u28 Z1321 28),(R Z4846 u72 72),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u44 Z2198 44),(R (R Z5543 u39 39) u103 103),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2985,Z6220,Z2985,Z2985⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4302 u84 84),Z7593,(R (R Z348 u72 72) u103 103)⟩,⟨(R u93 Z1489 93),Z5233,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u80 Z2476 80),Z5643,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z6670 u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4498,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u42 Z1723 42),(R Z5331 u84 84),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2614 113),(R (R Z5753 u39 39) u103 103),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3465,Z6875,Z3465,Z3465⟩⟩,⟨⟨Z1091,Z4718,Z1091,Z1091⟩,⟨(R Z1920 u103 103),Z5426,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2781,Z5868,Z2781,Z2781⟩,⟨Z3730,Z7086,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z141,(R Z4040 u72 72),Z7360,Z141⟩,⟨Z1360,(R Z4871 u72 72),Z1360,Z1360⟩,⟨(R u44 (R u42 Z2243 42) 44),(R (R Z5564 u39 39) u103 103),(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3018,Z6368,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4340 u39 39) u103 103),Z7733,(R u65 Z446 65)⟩,⟨(R u29 Z1505 29),Z5254,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),Z5666,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3237,Z6713,Z3237,Z3237⟩⟩,⟨⟨Z883,Z4565,Z883,Z883⟩,⟨Z1800,(R Z5351 u84 84),Z1800,Z1800⟩,⟨Z2662,Z5784,Z2662,Z2662⟩,⟨Z3534,Z6913,Z3534,Z3534⟩⟩,⟨⟨(R u88 Z1135 88),(R Z4781 u72 72),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1963,Z5459,Z1963,Z1963⟩,⟨Z2828,Z6006,Z2828,Z2828⟩,⟨Z3773,Z7143,Z3773,Z3773⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3799,(R (R Z7162 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z1148,(R (R Z4787 u72 72) u84 84),Z1148,Z1148⟩,⟨Z1971,Z5468,Z1971,Z1971⟩,⟨(R Z2837 u103 103),Z6024,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R Z163 u12 12),(R Z4190 u84 84),Z7367,(R Z163 u12 12)⟩,⟨(R u28 Z1370 28),(R (R (R Z4877 u39 39) u72 72) u103 103),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u44 (R u42 Z2253 42) 44),Z5575,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨Z3029,(R (R Z6400 u64 64) u128 128),Z3029,Z3029⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z4358,(R (R Z7740 u64 64) u128 128),(R u42 (R u14 Z466 14) 42)⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z5260 u39 39) u103 103),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u113 Z2517 113),Z5671,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3261 u128 128),Z6725,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z907,(R (R Z4591 u39 39) u103 103),Z907,Z907⟩,⟨Z1815,(R Z5357 u84 84),Z1815,Z1815⟩,⟨Z2675,(R (R Z5790 u39 39) u103 103),Z2675,Z2675⟩,⟨Z3559,Z6923,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,Z7210,(R u1 Z36 1)⟩,⟨(R u88 Z1184 88),(R (R (R Z4805 u39 39) u72 72) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R Z2051 u39 39),Z5494,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u88 Z2876 88),Z6096,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u65 Z239 65),Z4236,Z7495,(R u65 Z239 65)⟩,⟨(R Z1411 u92 92),(R Z5196 u84 84),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2321 109),Z5599,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3049,Z6546,Z3049,Z3049⟩⟩,⟨⟨(R u76 Z543 76),Z4416,Z7773,(R u76 Z543 76)⟩,⟨(R u29 Z1567 29),(R (R Z5287 u39 39) u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z5700,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3353,Z6800,Z3353,Z3353⟩⟩,⟨⟨Z980,(R (R Z4633 u39 39) u103 103),Z980,Z980⟩,⟨Z1834,(R Z5381 u84 84),Z1834,Z1834⟩,⟨Z2734,(R (R Z5823 u39 39) u103 103),Z2734,Z2734⟩,⟨Z3619,Z6969,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3982 u72 72),(R (R Z7264 u64 64) u128 128),(R u65 Z68 65)⟩,⟨(R u93 Z1281 93),(R (R (R Z4830 u39 39) u72 72) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2122 109),Z5523,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2942,(R (R Z6168 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z4274 u84 84),Z7552,(R (R Z297 u72 72) u78 78)⟩,⟨(R u29 Z1469 29),Z5216,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2398 45),Z5624,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6596,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4462,(R (R Z7814 u64 64) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u88 (R u80 Z1640 80) 88),Z5309,(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,⟨(R u49 Z2587 49),(R (R Z5728 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3430,Z6850,Z3430,Z3430⟩⟩,⟨⟨Z1005,Z4684,Z1005,Z1005⟩,⟨(R Z1866 u108 108),(R Z5407 u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2770,Z5854,Z2770,Z2770⟩,⟨Z3672,(R (R Z7026 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4018 u39 39) u72 72) u103 103),Z7317,(R u65 Z115 65)⟩,⟨Z1342,(R (R (R Z4851 u39 39) u72 72) u103 103),Z1342,Z1342⟩,⟨Z2230,Z5549,Z2230,Z2230⟩,⟨(R Z2996 u106 106),Z6242,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z354,Z4316,(R (R Z7604 u64 64) u128 128),Z354⟩,⟨(R u93 Z1494 93),Z5241,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2495 49),Z5651,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3202,(R (R Z6687 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R Z4521 u39 39) u103 103),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R Z1759 u106 106),(R Z5338 u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2645,(R (R Z5762 u39 39) u103 103),Z2645,Z2645⟩,⟨Z3495,Z6885,Z3495,Z3495⟩⟩,⟨⟨Z1114,Z4732,Z1114,Z1114⟩,⟨Z1937,Z5434,Z1937,Z1937⟩,⟨Z2786,Z5960,Z2786,Z2786⟩,⟨Z3741,(R (R Z7094 u64 64) u128 128),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,Z7174,(R u65 Z22 65)⟩,⟨(R Z1170 u24 24),(R (R (R (R Z4791 u39 39) u72 72) u84 84) u103 103),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1975,Z5475,Z1975,Z1975⟩,⟨Z2841,Z6034,Z2841,Z2841⟩⟩,⟨⟨(R u76 Z182 76),Z4202,(R (R Z7376 u64 64) u128 128),(R u76 Z182 76)⟩,⟨Z1386,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1386,Z1386⟩,⟨(R u45 Z2303 45),Z5579,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3033,Z6416,Z3033,Z3033⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4368,Z7746,(R (R Z510 u78 78) u106 106)⟩,⟨(R u93 Z1531 93),Z5268,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2521 113),Z5677,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3320,Z6735,Z3320,Z3320⟩⟩,⟨⟨Z929,Z4606,Z929,Z929⟩,⟨Z1821,(R Z5361 u84 84),Z1821,Z1821⟩,⟨(R Z2679 u84 84),(R (R Z5794 u39 39) u103 103),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3582,(R (R Z6931 u64 64) u128 128),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z7217,(R u1 Z40 1)⟩,⟨(R u88 Z1229 88),(R Z4812 u72 72),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z2067,Z5500,Z2067,Z2067⟩,⟨(R u88 Z2885 88),Z6102,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u14 Z258 14),Z4242,Z7522,(R u14 Z258 14)⟩,⟨(R u28 Z1417 28),(R (R (R Z5200 u39 39) u84 84) u103 103),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2325 109),Z5605,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u44 Z3055 44),Z6556,(R u44 Z3055 44),(R u44 Z3055 44)⟩⟩,⟨⟨(R u76 Z547 76),Z4430,Z7784,(R u76 Z547 76)⟩,⟨(R u93 Z1581 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2553 113),Z5707,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3372,Z6810,Z3372,Z3372⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4638 u39 39) u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u44 Z1838 44),(R Z5387 u84 84),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2745,(R (R Z5827 u39 39) u103 103),Z2745,Z2745⟩,⟨Z3635,Z6995,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z87,(R (R Z3988 u72 72) u84 84),Z7278,Z87⟩,⟨(R u93 Z1293 93),(R Z4836 u72 72),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u42 Z2146 42),Z5528,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨Z2959,Z6184,Z2959,Z2959⟩⟩,⟨⟨Z302,(R (R (R Z4282 u39 39) u84 84) u103 103),Z7557,Z302⟩,⟨(R u29 Z1477 29),Z5221,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2420 109),(R (R Z5629 u39 39) u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6606,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4478,Z7840,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5317 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2591 49),Z5739,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3455,Z6858,Z3455,Z3455⟩⟩,⟨⟨Z1065,Z4694,Z1065,Z1065⟩,⟨(R Z1870 u108 108),(R Z5411 u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2774,Z5858,Z2774,Z2774⟩,⟨Z3690,Z7039,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4030 u72 72),Z7326,(R u65 Z125 65)⟩,⟨Z1353,(R Z4859 u72 72),Z1353,Z1353⟩,⟨Z2235,Z5554,Z2235,Z2235⟩,⟨Z3000,Z6280,Z3000,Z3000⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4326,Z7620,(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1498 93),Z5245,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),Z5658,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3208 u128 128),Z6696,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4530,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1763 u106 106),(R Z5342 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2650,(R (R Z5766 u39 39) u103 103),Z2650,Z2650⟩,⟨Z3505,Z6895,Z3505,Z3505⟩⟩,⟨⟨(R Z1121 u24 24),(R Z4771 u72 72),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R Z1948 u46 46),Z5443,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2796,Z5978,Z2796,Z2796⟩,⟨Z3761,(R (R Z7106 u64 64) u128 128),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7180,(R u65 Z26 65)⟩,⟨(R u88 Z1175 88),(R (R Z4797 u72 72) u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2043,Z5479,Z2043,Z2043⟩,⟨(R Z2863 u24 24),Z6064,(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u1 Z200 1),Z4210,(R (R Z7387 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1403,(R Z4898 u72 72),Z1403,Z1403⟩,⟨(R u109 Z2313 109),Z5586,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3038,Z6434,Z3038,Z3038⟩⟩,⟨⟨Z530,(R (R Z4390 u39 39) u103 103),(R (R Z7758 u64 64) u128 128),Z530⟩,⟨Z1553,Z5275,Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R (R Z5684 u39 39) u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3327,(R (R Z6747 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R Z933 u84 84),Z4618,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u44 Z1826 44),(R Z5368 u84 84),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2688 49),Z5804,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3594,Z6954,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,Z7222,(R u1 Z44 1)⟩,⟨(R u88 (R (R Z1248 u72 72) u84 84) 88),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u88 (R (R Z1248 u72 72) u84 84) 88),(R u88 (R (R Z1248 u72 72) u84 84) 88)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5504,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u49 Z2901 49),Z6132,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u14 Z264 14),Z4252,(R (R Z7530 u64 64) u128 128),(R u14 Z264 14)⟩,⟨(R u28 Z1424 28),(R Z5205 u84 84),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2358 109),(R (R Z5609 u39 39) u103 103),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u44 Z3066 44),(R (R Z6567 u64 64) u128 128),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z557,(R (R Z4438 u39 39) u103 103),(R (R Z7793 u64 64) u128 128),Z557⟩,⟨(R u93 Z1591 93),Z5301,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2557 113),Z5713,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3392,(R (R Z6817 u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R u28 Z991 28),(R (R Z4643 u39 39) u103 103),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1850,(R (R (R Z5393 u39 39) u84 84) u103 103),Z1850,Z1850⟩,⟨Z2751,(R (R Z5831 u39 39) u103 103),Z2751,Z2751⟩,⟨Z3644,Z7005,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3996 u72 72),(R (R Z7286 u64 64) u128 128),(R u1 Z91 1)⟩,⟨(R u28 Z1310 28),(R Z4840 u72 72),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R (R u42 Z2161 42) u46 46),Z5540,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨Z2976,Z6212,Z2976,Z2976⟩⟩,⟨⟨Z340,(R Z4294 u84 84),Z7589,Z340⟩,⟨(R u93 Z1486 93),Z5229,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u44 Z2440 44),Z5639,(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6660,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4492,(R (R Z7848 u64 64) u128 128),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5324 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2605 113),Z5750,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,Z6871,Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1082 93),Z4708,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z5419,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2778,Z5865,Z2778,Z2778⟩,⟨Z3725,(R (R Z7067 u64 64) u128 128),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4036 u72 72),Z7356,(R u65 Z129 65)⟩,⟨(R Z1357 u92 92),(R Z4866 u72 72),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2239 u108 108),(R (R Z5561 u39 39) u103 103),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3011,Z6350,Z3011,Z3011⟩⟩,⟨⟨(R u1 Z408 1),Z4336,(R (R Z7629 u64 64) u128 128),(R u1 Z408 1)⟩,⟨(R u29 Z1502 29),(R (R Z5250 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),Z5662,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3233 u64 64),(R (R Z6708 u64 64) u128 128),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4556,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R Z5348 u84 84),Z1789,Z1789⟩,⟨Z2654,Z5778,Z2654,Z2654⟩,⟨Z3528,Z6909,Z3528,Z3528⟩⟩,⟨⟨(R u88 Z1132 88),(R Z4775 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1956,Z5455,Z1956,Z1956⟩,⟨Z2818,Z5994,Z2818,Z2818⟩,⟨Z3765,(R (R Z7136 u64 64) u128 128),Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,Z7202,(R u65 Z30 65)⟩,⟨(R u88 Z1180 88),(R Z4801 u72 72),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z2047,(R (R Z5484 u39 39) u103 103),Z2047,Z2047⟩,⟨Z2867,Z6084,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4224 u39 39) u103 103),(R (R Z7396 u64 64) u128 128),(R u65 Z226 65)⟩,⟨(R Z1407 u92 92),(R Z4902 u72 72),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2317 109),Z5593,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3044,Z6534,Z3044,Z3044⟩⟩,⟨⟨(R Z537 u12 12),Z4402,(R (R Z7767 u64 64) u128 128),(R Z537 u12 12)⟩,⟨(R u29 Z1557 29),Z5280,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2529 49),Z5695,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3339,Z6773,Z3339,Z3339⟩⟩,⟨⟨Z959,(R (R Z4628 u39 39) u103 103),Z959,Z959⟩,⟨Z1830,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1830,Z1830⟩,⟨(R u113 Z2719 113),Z5810,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3614,(R (R Z6958 u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z7251,(R u65 Z64 65)⟩,⟨(R u88 (R (R Z1253 u72 72) u84 84) 88),(R Z4826 u72 72),(R u88 (R (R Z1253 u72 72) u84 84) 88),(R u88 (R (R Z1253 u72 72) u84 84) 88)⟩,⟨(R Z2082 u72 72),Z5511,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R u113 Z2927 113),Z6154,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z292,(R Z4260 u84 84),Z7536,Z292⟩,⟨(R u28 (R Z1437 u12 12) 28),Z5209,(R u28 (R Z1437 u12 12) 28),(R u28 (R Z1437 u12 12) 28)⟩,⟨(R u45 Z2385 45),Z5615,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3080,Z6580,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4450,Z7803,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1595 93),Z5305,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2577 49),(R (R Z5717 u39 39) u103 103),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3422,Z6843,Z3422,Z3422⟩⟩,⟨⟨(R u28 Z998 28),(R (R Z4648 u39 39) u103 103),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1857,(R Z5403 u84 84),Z1857,Z1857⟩,⟨Z2763,(R (R Z5835 u39 39) u103 103),Z2763,Z2763⟩,⟨Z3651,Z7014,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4006 u72 72),Z7311,(R u1 Z101 1)⟩,⟨(R u28 Z1322 28),(R Z4847 u72 72),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u44 Z2199 44),Z5545,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z2987,Z6224,Z2987,Z2987⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4306 u84 84),Z7594,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1490 93),Z5234,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5644,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨(R Z3180 u64 64),(R (R Z6672 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u80 Z755 80),Z4502,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u42 Z1729 42),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2615 113),Z5756,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3467,(R (R Z6877 u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z1095,Z4722,Z1095,Z1095⟩,⟨Z1924,Z5427,Z1924,Z1924⟩,⟨Z2782,Z5872,Z2782,Z2782⟩,⟨Z3732,Z7089,Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z147,(R Z4042 u72 72),(R (R Z7361 u64 64) u128 128),Z147⟩,⟨(R u28 Z1362 28),(R Z4872 u72 72),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u44 (R u42 Z2244 42) 44),(R (R Z5565 u39 39) u103 103),(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨Z3020,Z6378,Z3020,Z3020⟩⟩,⟨⟨(R u65 Z447 65),Z4350,Z7735,(R u65 Z447 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5255,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2513 113),Z5667,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3254,Z6714,Z3254,Z3254⟩⟩,⟨⟨Z894,Z4568,Z894,Z894⟩,⟨Z1801,(R Z5352 u84 84),Z1801,Z1801⟩,⟨Z2665,Z5785,Z2665,Z2665⟩,⟨Z3536,Z6915,Z3536,Z3536⟩⟩,⟨⟨(R u88 Z1136 88),(R Z4782 u72 72),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1966,Z5462,Z1966,Z1966⟩,⟨Z2831,Z6008,Z2831,Z2831⟩,⟨Z3793,Z7146,Z3793,Z3793⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3800,(R (R Z7166 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1160,(R (R Z4788 u72 72) u84 84),Z1160,Z1160⟩,⟨Z1972,Z5471,Z1972,Z1972⟩,⟨(R Z2838 u103 103),(R (R Z6026 u64 64) u128 128),(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨Z164,(R Z4192 u84 84),(R (R Z7369 u64 64) u128 128),Z164⟩,⟨Z1374,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1374,Z1374⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5576,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3030,Z6410,Z3030,Z3030⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4362,Z7742,(R u42 (R u14 Z478 14) 42)⟩,⟨(R u93 Z1527 93),Z5265,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2518 113),(R (R Z5672 u39 39) u103 103),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3263,Z6729,Z3263,Z3263⟩⟩,⟨⟨Z908,(R (R Z4592 u39 39) u103 103),Z908,Z908⟩,⟨(R Z1817 u103 103),(R Z5358 u84 84),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R Z2676 u84 84),(R (R Z5791 u39 39) u103 103),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3566,Z6924,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3855,Z7212,(R u1 Z37 1)⟩,⟨Z1186,(R Z4808 u72 72),Z1186,Z1186⟩,⟨(R Z2052 u39 39),Z5495,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2878,(R (R Z6098 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z244,Z4238,Z7496,Z244⟩,⟨Z1412,(R Z5197 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2322 109),(R (R Z5600 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3051,Z6548,Z3051,Z3051⟩⟩,⟨⟨(R u76 Z544 76),Z4418,Z7774,(R u76 Z544 76)⟩,⟨(R u29 Z1568 29),(R (R Z5288 u39 39) u103 103),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2550 113),Z5701,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3355,Z6801,Z3355,Z3355⟩⟩,⟨⟨Z981,(R (R Z4634 u39 39) u103 103),Z981,Z981⟩,⟨(R u44 Z1835 44),(R (R (R Z5382 u39 39) u84 84) u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2736,(R (R Z5824 u39 39) u103 103),Z2736,Z2736⟩,⟨Z3620,(R (R Z6970 u64 64) u128 128),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3983 u72 72),Z7267,(R u65 Z69 65)⟩,⟨(R u93 Z1286 93),(R Z4833 u72 72),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2133 u106 106),(R (R Z5524 u39 39) u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2946,Z6170,Z2946,Z2946⟩⟩,⟨⟨(R Z298 u78 78),(R Z4276 u84 84),Z7554,(R Z298 u78 78)⟩,⟨(R u29 Z1470 29),Z5217,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),(R (R Z5626 u39 39) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R Z6598 u64 64) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128),(R (R (R Z3103 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4466,(R (R Z7816 u64 64) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z5310,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,⟨(R u49 Z2588 49),(R (R Z5729 u39 39) u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3451,Z6854,Z3451,Z3451⟩⟩,⟨⟨(R u28 Z1009 28),Z4686,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1867,(R Z5408 u84 84),Z1867,Z1867⟩,⟨Z2771,Z5855,Z2771,Z2771⟩,⟨Z3675,(R (R Z7030 u64 64) u128 128),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z4019 u39 39) u72 72) u103 103),Z7318,(R u65 Z116 65)⟩,⟨Z1343,(R Z4856 u72 72),Z1343,Z1343⟩,⟨Z2231,Z5550,Z2231,Z2231⟩,⟨(R Z2997 u106 106),Z6254,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z357,Z4318,Z7606,Z357⟩,⟨(R u93 Z1495 93),Z5242,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),Z5652,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3205 u128 128),(R (R Z6688 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R Z4522 u39 39) u103 103),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R Z1760 u106 106),(R Z5339 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2646,(R (R Z5763 u39 39) u103 103),Z2646,Z2646⟩,⟨Z3498,Z6887,Z3498,Z3498⟩⟩,⟨⟨(R Z1116 u24 24),(R (R Z4768 u72 72) u84 84),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1940,(R (R Z5435 u39 39) u103 103),Z1940,Z1940⟩,⟨Z2787,Z5962,Z2787,Z2787⟩,⟨Z3756,Z7097,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,Z7175,(R u65 Z23 65)⟩,⟨(R Z1171 u24 24),(R (R Z4794 u72 72) u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1976,Z5476,Z1976,Z1976⟩,⟨Z2843,Z6036,Z2843,Z2843⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z4203,Z7383,(R (R Z190 u72 72) u84 84)⟩,⟨Z1400,(R (R (R Z4882 u39 39) u72 72) u103 103),Z1400,Z1400⟩,⟨(R u45 Z2304 45),Z5580,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3034,Z6426,Z3034,Z3034⟩⟩,⟨⟨Z512,Z4371,(R (R Z7747 u64 64) u128 128),Z512⟩,⟨(R u93 Z1533 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2522,(R (R Z5681 u39 39) u103 103),Z2522,Z2522⟩,⟨Z3321,Z6740,Z3321,Z3321⟩⟩,⟨⟨(R Z930 u84 84),Z4608,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1822,(R Z5362 u84 84),Z1822,Z1822⟩,⟨(R Z2680 u84 84),(R (R Z5795 u39 39) u103 103),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3585,Z6946,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z7218,(R u1 Z41 1)⟩,⟨(R u88 Z1231 88),(R Z4814 u72 72),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2068,Z5501,Z2068,Z2068⟩,⟨(R Z2887 u128 128),Z6114,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u14 Z261 14),Z4246,Z7525,(R u14 Z261 14)⟩,⟨(R u28 Z1418 28),(R Z5202 u84 84),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2326 109),Z5606,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u44 Z3060 44),Z6560,(R u44 Z3060 44),(R u44 Z3060 44)⟩⟩,⟨⟨(R u76 Z548 76),Z4431,Z7785,(R u76 Z548 76)⟩,⟨(R u93 Z1582 93),Z5298,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2554 113),Z5708,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3375,Z6812,Z3375,Z3375⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4639 u39 39) u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1845,(R Z5389 u84 84),Z1845,Z1845⟩,⟨Z2748,(R (R Z5828 u39 39) u103 103),Z2748,Z2748⟩,⟨Z3639,(R (R Z7000 u64 64) u128 128),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,(R Z3990 u72 72),Z7280,Z88⟩,⟨Z1304,(R Z4837 u72 72),Z1304,Z1304⟩,⟨(R u44 (R u42 Z2150 42) 44),Z5531,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u42 Z2962 42),Z6196,(R u42 Z2962 42),(R u42 Z2962 42)⟩⟩,⟨⟨Z305,(R (R (R Z4283 u39 39) u84 84) u103 103),Z7558,Z305⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5225,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2421 109),(R (R Z5630 u39 39) u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z6627 u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R Z4482 u39 39) u103 103),(R (R Z7841 u64 64) u128 128),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5318 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2602 113),Z5740,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3456,Z6861,Z3456,Z3456⟩⟩,⟨⟨(R u93 Z1070 93),Z4696,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,(R Z5413 u84 84),Z1871,Z1871⟩,⟨Z2775,Z5859,Z2775,Z2775⟩,⟨Z3691,Z7054,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4032 u72 72),(R (R Z7331 u64 64) u128 128),(R u65 Z126 65)⟩,⟨(R Z1354 u92 92),(R (R (R Z4860 u39 39) u72 72) u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2236 u108 108),Z5555,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3005,Z6284,Z3005,Z3005⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4331,Z7621,(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1499 93),Z5246,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),Z5659,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3209,(R (R Z6700 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4534,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1765,(R Z5343 u84 84),Z1765,Z1765⟩,⟨Z2651,(R (R Z5767 u39 39) u103 103),Z2651,Z2651⟩,⟨Z3506,(R (R Z6900 u64 64) u128 128),Z3506,Z3506⟩⟩,⟨⟨(R u88 Z1122 88),(R Z4772 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R Z1950 u46 46),Z5448,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2810 u39 39),Z5980,(R Z2810 u39 39),(R Z2810 u39 39)⟩,⟨Z3762,Z7128,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3824,Z7182,(R u65 Z27 65)⟩,⟨(R u88 Z1177 88),(R (R Z4798 u72 72) u84 84),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z2044,Z5480,Z2044,Z2044⟩,⟨(R (R Z2864 u24 24) u64 64),Z6068,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u1 Z201 1),Z4215,(R (R Z7391 u64 64) u128 128),(R u1 Z201 1)⟩,⟨Z1404,(R Z4899 u72 72),Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z5588,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3041,Z6436,Z3041,Z3041⟩⟩,⟨⟨Z531,(R (R Z4391 u39 39) u103 103),Z7760,Z531⟩,⟨(R u29 Z1554 29),Z5276,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R (R Z5685 u39 39) u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3331,Z6759,Z3331,Z3331⟩⟩,⟨⟨Z934,(R (R Z4625 u39 39) u103 103),Z934,Z934⟩,⟨(R u44 Z1827 44),(R Z5369 u84 84),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2693 49),Z5806,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3595,Z6955,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3878,(R (R Z7226 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u88 (R (R Z1250 u72 72) u84 84) 88),(R Z4822 u72 72),(R u88 (R (R Z1250 u72 72) u84 84) 88),(R u88 (R (R Z1250 u72 72) u84 84) 88)⟩,⟨(R (R Z2079 u72 72) u103 103),Z5505,(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨(R u49 Z2913 49),Z6138,(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4254 u84 84),Z7533,(R u14 Z267 14)⟩,⟨(R u28 Z1426 28),(R Z5206 u84 84),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u109 Z2363 109),Z5611,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u28 Z3067 28),(R (R Z6568 u64 64) u128 128),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z564,(R (R Z4440 u39 39) u103 103),Z7794,Z564⟩,⟨(R u93 Z1592 93),Z5302,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2558 113),Z5714,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3393,Z6839,Z3393,Z3393⟩⟩,⟨⟨Z992,(R (R Z4644 u39 39) u103 103),Z992,Z992⟩,⟨Z1851,(R (R (R Z5394 u39 39) u84 84) u103 103),Z1851,Z1851⟩,⟨Z2754,(R (R Z5832 u39 39) u103 103),Z2754,Z2754⟩,⟨Z3645,Z7006,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3998 u72 72),(R (R Z7291 u64 64) u128 128),(R u1 Z92 1)⟩,⟨(R u28 Z1311 28),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2189,Z5541,Z2189,Z2189⟩,⟨Z2979,Z6216,Z2979,Z2979⟩⟩,⟨⟨Z343,(R Z4296 u84 84),Z7591,Z343⟩,⟨(R u93 Z1487 93),Z5230,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5641,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6664,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4494,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5325 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2612 113),Z5751,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3463,Z6872,Z3463,Z3463⟩⟩,⟨⟨(R u93 Z1083 93),Z4710,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R (R Z5423 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2779,Z5866,Z2779,Z2779⟩,⟨Z3726,Z7082,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4038 u72 72),Z7357,(R u65 Z130 65)⟩,⟨Z1358,(R Z4867 u72 72),Z1358,Z1358⟩,⟨(R Z2240 u108 108),(R (R Z5562 u39 39) u103 103),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3012,Z6362,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4338 u39 39) u103 103),(R (R Z7631 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5252,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2510 113),Z5663,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3234 u64 64),(R (R Z6710 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4559 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1791 u39 39),(R Z5349 u84 84),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2659,Z5781,Z2659,Z2659⟩,⟨Z3531,Z6911,Z3531,Z3531⟩⟩,⟨⟨(R u88 Z1133 88),(R (R (R Z4776 u39 39) u72 72) u103 103),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1957,(R (R Z5456 u39 39) u103 103),Z1957,Z1957⟩,⟨Z2820,Z5996,Z2820,Z2820⟩,⟨Z3767,Z7137,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3832,Z7205,(R u65 Z31 65)⟩,⟨(R u88 Z1181 88),(R Z4802 u72 72),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2048,(R (R Z5485 u39 39) u103 103),Z2048,Z2048⟩,⟨(R u88 Z2870 88),Z6086,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u65 Z227 65),Z4231,(R (R Z7397 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R Z1408 u92 92),(R Z4903 u72 72),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2318 109),Z5594,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3045,Z6536,Z3045,Z3045⟩⟩,⟨⟨(R u76 Z539 76),Z4403,(R (R Z7768 u64 64) u128 128),(R u76 Z539 76)⟩,⟨(R u29 Z1564 29),Z5283,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),Z5697,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3341,Z6774,Z3341,Z3341⟩⟩,⟨⟨Z960,(R (R Z4630 u39 39) u103 103),Z960,Z960⟩,⟨Z1831,(R Z5376 u84 84),Z1831,Z1831⟩,⟨(R u113 Z2720 113),Z5813,(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3615,Z6961,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,Z7252,(R u65 Z65 65)⟩,⟨Z1254,(R Z4827 u72 72),Z1254,Z1254⟩,⟨Z2083,(R (R Z5513 u39 39) u103 103),Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z6156,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4262 u84 84),Z7537,(R (R Z294 u72 72) u78 78)⟩,⟨(R u28 (R Z1438 u12 12) 28),Z5211,(R u28 (R Z1438 u12 12) 28),(R u28 (R Z1438 u12 12) 28)⟩,⟨(R u45 Z2386 45),Z5616,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6584,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4452,Z7805,(R u80 (R u76 Z602 76) 80)⟩,⟨Z1604,Z5306,Z1604,Z1604⟩,⟨(R u49 Z2578 49),Z5719,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3424,Z6846,Z3424,Z3424⟩⟩,⟨⟨Z999,Z4676,Z999,Z999⟩,⟨Z1860,(R Z5404 u84 84),Z1860,Z1860⟩,⟨Z2764,(R (R Z5836 u39 39) u103 103),Z2764,Z2764⟩,⟨Z3665,(R (R Z7015 u64 64) u128 128),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4011 u72 72),Z7314,(R u1 Z102 1)⟩,⟨(R u28 Z1323 28),(R Z4848 u72 72),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2205,Z5546,Z2205,Z2205⟩,⟨Z2990,(R (R Z6230 u64 64) u128 128),Z2990,Z2990⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4308 u84 84),(R (R Z7596 u64 64) u128 128),(R (R Z350 u72 72) u103 103)⟩,⟨(R u93 Z1491 93),Z5237,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2490 49),Z5645,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3181 u46 46) u64 64),Z6676,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u80 Z758 80),Z4506,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1735,(R Z5334 u84 84),Z1735,Z1735⟩,⟨(R u113 Z2616 113),Z5757,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3488,(R (R Z6880 u64 64) u128 128),Z3488,Z3488⟩⟩,⟨⟨Z1101,Z4724,Z1101,Z1101⟩,⟨Z1927,Z5429,Z1927,Z1927⟩,⟨Z2783,Z5954,Z2783,Z2783⟩,⟨Z3733,Z7091,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z153,(R Z4043 u72 72),Z7362,Z153⟩,⟨(R u28 Z1366 28),(R Z4873 u72 72),(R u28 Z1366 28),(R u28 Z1366 28)⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5572,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3023,Z6386,Z3023,Z3023⟩⟩,⟨⟨(R u65 Z452 65),Z4352,Z7736,(R u65 Z452 65)⟩,⟨(R u29 Z1507 29),Z5256,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),Z5668,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R Z3258 u128 128),Z6715,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z904,Z4583,Z904,Z904⟩,⟨(R Z1812 u103 103),(R Z5353 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2666,Z5786,Z2666,Z2666⟩,⟨Z3538,(R (R Z6916 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u88 Z1137 88),(R Z4783 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1967,Z5464,Z1967,Z1967⟩,⟨(R Z2834 u103 103),Z6012,(R Z2834 u103 103),(R Z2834 u103 103)⟩,⟨Z3794,Z7150,Z3794,Z3794⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31533 ok31533)
