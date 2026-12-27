import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s37810 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3309861) (lf 135249326424076) (lf 155653)) (node (lf 6641602578041397330052) (lf 105560633008192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091053) (lf 1008911876090232862) (lf 16980091053) (lf 16980091053)) (node (lf 15034212566) (lf 1130484879457419272) (lf 15034212566) (lf 15034212566))) (node (node (lf 92919001325703) (lf 3408215) (lf 8560226080294565445652) (lf 92919001325703)) (node (lf 8633859947400709554314) (lf 83570400149528) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1035945575395639430) (lf 918826690477129768) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1071941933532561430) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 878297595049787416) (lf 1153049058962374692) (lf 12013707411)) (node (lf 101716973740181) (lf 819740897712521244) (lf 101716973740181) (lf 101716973740181)) (node (lf 8707854109071898132620) (lf 7527136368864564609070) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129722695761) (lf 1130537660848177232) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3825410071) (lf 7516741662) (lf 129755526299716) (lf 3825410071)) (node (lf 4362543145) (lf 918820093407363100) (lf 4362543145) (lf 4362543145)) (node (lf 1098999269653364884) (lf 918834387058524214) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2072701) (lf 8560036922513145774088) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597587) (lf 3522863) (lf 8781388847497343172622) (lf 1597587)) (node (lf 100617059360903) (lf 1008918479804039244) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 116555749425182) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 1130537656016338952) (lf 1876131) (lf 1876131))) (node (node (lf 13624254603) (lf 3514795) (lf 7674593214670058078230) (lf 13624254603)) (node (lf 12684992653) (lf 774702706307989528) (lf 12684992653) (lf 12684992653)) (node (lf 110514274869385) (lf 9297942734051098345516) (lf 110514274869385) (lf 110514274869385)) (node (lf 1049465172316979368) (lf 1130511269750145062) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 99516071190675) (lf 756694358065217564) (lf 108862791794726) (lf 99516071190675)) (node (lf 9002857884217955877012) (lf 8264898035527627112476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 663629) (lf 8265105211006091182126) (lf 663629) (lf 663629)) (node (lf 7852679221) (lf 1130537662458789992) (lf 7852679221) (lf 7852679221))) (node (node (lf 237595) (lf 783720904101576748) (lf 135253218738246) (lf 237595)) (node (lf 864792845495992472) (lf 918826688060915742) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1108007568553951430) (lf 7896125303430559924288) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 25636552814) (lf 1153029265873731592) (lf 25636552814) (lf 25636552814)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 9002947934765865107470) (lf 13221601413)) (node (lf 57727112224777) (lf 123152819290179) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663171) (lf 7379481348182792060968) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 1130534357749841932) (lf 7315693637) (lf 7315693637))) (node (node (lf 112711552966797) (lf 3457393) (lf 135249997512726) (lf 112711552966797)) (node (lf 16040452263) (lf 7084369463003828371480) (lf 16040452263) (lf 16040452263)) (node (lf 876619) (lf 8265006130714777223212) (lf 876619) (lf 876619)) (node (lf 110016824881924623630630988) (lf 1130517868027969592) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7822122132367603810436) (lf 85769423708188) (lf 7674728341350577111096) (lf 7822122132367603810436)) (node (lf 135802102669479) (lf 8264925057125391384604) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556937) (lf 864790092018352180) (lf 123709085556937) (lf 123709085556937)) (node (lf 1135041812513849524) (lf 7231754255613330292744) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10551816850382935736334) (lf 1008913530592428078) (lf 8707908152260916215888) (lf 10551816850382935736334)) (node (lf 1548459) (lf 1135001672419213342) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 918844282663174216) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 9003056017858387312648) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11208302727) (lf 3440973) (lf 1153052356020912142) (lf 11208302727)) (node (lf 128104447385737) (lf 7526974227183351070744) (lf 128104447385737) (lf 128104447385737)) (node (lf 117111747289221) (lf 7896026211044618059816) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892455) (lf 1130533258372415502) (lf 1892455) (lf 1892455))) (node (node (lf 11678113930) (lf 3441021) (lf 1153022670682914852) (lf 11678113930)) (node (lf 12148170899) (lf 7822338305145354944536) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114897932) (lf 963864885774172204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584211051) (lf 1130538759554515012) (lf 7584211051) (lf 7584211051))) (node (node (lf 118207768879251) (lf 105557613084702) (lf 8781695115361749106744) (lf 118207768879251)) (node (lf 31339772813353) (lf 819740901605031964) (lf 31339772813353) (lf 31339772813353)) (node (lf 51132995510293) (lf 963869283820683316) (lf 51132995510293) (lf 51132995510293)) (node (lf 135805928259766) (lf 1153002877594271752) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 794689) (lf 100063074869302) (lf 135255903092846) (lf 794689)) (node (lf 4362575901) (lf 963869282075574302) (lf 4362575901) (lf 4362575901)) (node (lf 8389369941) (lf 9298122895628379537484) (lf 8389369941) (lf 8389369941)) (node (lf 3211543) (lf 90169349013516) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 9003056020057410568204) (lf 1106053)) (node (lf 8412526040113556504708) (lf 1135014321366990912) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592287) (lf 954873077803057182) (lf 4362592287) (lf 4362592287)) (node (lf 141302345474257) (lf 828747552714588168) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 110511187370117) (lf 3539287) (lf 134150351650836) (lf 110511187370117)) (node (lf 11068316684945203691532) (lf 6715371531134182948888) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 40136939708425) (lf 9298113868637915480104) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161895) (lf 1130504672546062372) (lf 7584161895) (lf 7584161895))) (node (node (lf 14161436819) (lf 918823944382414872) (lf 1153056755543883812) (lf 14161436819)) (node (lf 134702322573461) (lf 954848888546902044) (lf 134702322573461) (lf 134702322573461)) (node (lf 5436399631) (lf 9298023799943902789678) (lf 5436399631) (lf 5436399631)) (node (lf 1990771) (lf 16846225512) (lf 1990771) (lf 1990771))) (node (node (lf 31337759285257) (lf 138551552344094) (lf 17181474884) (lf 31337759285257)) (node (lf 106115288719541) (lf 8265105201110486532124) (lf 106115288719541) (lf 106115288719541)) (node (lf 1761367) (lf 8265105215404137693238) (lf 1761367) (lf 1761367)) (node (lf 1711436585126035516) (lf 7231952413996934955016) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 4630585349) (lf 3473717) (lf 7674674275065304383502) (lf 4630585349)) (node (lf 8486285992611741450374) (lf 1135019269370642508) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 17248559295) (lf 1135024762163740702) (lf 17248559295) (lf 17248559295)) (node (lf 1892515) (lf 1130494775330652172) (lf 1892515) (lf 1892515))) (node (node (lf 7453250302387237781643) (lf 3342691) (lf 9076626829067826954262) (lf 7453250302387237781643)) (node (lf 1433647) (lf 7379481339386699038744) (lf 1433647) (lf 1433647)) (node (lf 128107132035269) (lf 7822230229749414133804) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 1130517866820010022) (lf 16040960235) (lf 16040960235))) (node (node (lf 117110136283283) (lf 878301993364799516) (lf 127554489745446) (lf 117110136283283)) (node (lf 31339772698647) (lf 6641602571436743295004) (lf 31339772698647) (lf 31339772698647)) (node (lf 794705) (lf 9298167915131978907694) (lf 794705) (lf 794705)) (node (lf 7852564533) (lf 1130537662727225452) (lf 7852564533) (lf 7852564533))) (node (node (lf 1269899) (lf 918841537910636588) (lf 9076843028238220197958) (lf 1269899)) (node (lf 516157) (lf 92366493253662) (lf 516157) (lf 516157)) (node (lf 1108007568553853078) (lf 7896161332227578953792) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 210014640652350) (lf 8707800026287440527368) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 130851414065166) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 1135030264486920288) (lf 101716168335525) (lf 101716168335525)) (node (lf 55531042054213) (lf 6715425583125804515368) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778560549) (lf 698140415144149006) (lf 6778560549) (lf 6778560549))) (node (node (lf 918828892453707914) (lf 3252619) (lf 6789149506826970382372) (lf 918828892453707914)) (node (lf 8781505959233624260750) (lf 819738702581776408) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1053954476615417994) (lf 8265042159511796252716) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 1071957876786708536) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7822230220957885309060) (lf 1135014318951071772) (lf 108863999754296) (lf 7822230220957885309060)) (node (lf 135801968418967) (lf 7084360458003596869660) (lf 135801968418967) (lf 135801968418967)) (node (lf 15034097864) (lf 8265042163909842763828) (lf 15034097864) (lf 15034097864)) (node (lf 2023543) (lf 6051171642093026263048) (lf 2023543) (lf 2023543))) (node (node (lf 253977) (lf 864790095440904244) (lf 1153051260938453072) (lf 253977)) (node (lf 1564827) (lf 900815587817930782) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 954873079682203720) (lf 1728715) (lf 1728715)) (node (lf 3547567) (lf 1153051256106614792) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 3359055) (lf 1153003977911222292) (lf 13355835527)) (node (lf 128105521160329) (lf 9297861658262689251352) (lf 128105521160329) (lf 128105521160329)) (node (lf 8412670170696942895236) (lf 7379562412976084877352) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927751) (lf 140747891392526) (lf 7449927751) (lf 7449927751))) (node (node (lf 122893) (lf 3359103) (lf 108862657576996) (lf 122893)) (node (lf 8929043885775664726162) (lf 9298077831044803428376) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 130305886871749) (lf 1135001672419770412) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584210991) (lf 1130531063107223622) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782145171) (lf 109964249595934) (lf 1153051259327840312) (lf 118209782145171)) (node (lf 35737953558553) (lf 7896071240443822080028) (lf 35737953558553) (lf 35737953558553)) (node (lf 12544308438262509879316) (lf 1135006070466281524) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7986913385) (lf 9076473698983914684424) (lf 7986913385) (lf 7986913385))) (node (node (lf 1351843) (lf 900827140743299136) (lf 17181884534) (lf 1351843)) (node (lf 8389107765) (lf 864791188308672542) (lf 8389107765) (lf 8389107765)) (node (lf 8389369885) (lf 8265105231896812109908) (lf 8389369885) (lf 8389369885)) (node (lf 3440925) (lf 8560117989505461846028) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597573) (lf 3391789) (lf 1153052355886694412) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 109962102440008) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 516151) (lf 1135017065582231582) (lf 516151) (lf 516151)) (node (lf 1153045214564942032) (lf 1130517864806744072) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 900803497552822404) (lf 3473755) (lf 9003056024455457079316) (lf 900803497552822404)) (node (lf 11068532865973856010252) (lf 756688307798474776) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 57729796874309) (lf 1008898683024703528) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 16845668388) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 29139004497941) (lf 1008913529116033048) (lf 8707691956389057855526) (lf 29139004497941)) (node (lf 134702591025301) (lf 1134992876326076444) (lf 134702591025301) (lf 134702591025301)) (node (lf 1504262754050588742) (lf 9298059828740921819182) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 16443662515) (lf 16846274670) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715094462601) (lf 918826688060915747) (lf 1153056757691367492) (lf 101715094462601)) (node (lf 106115288719513) (lf 9298167905236374257692) (lf 106115288719513) (lf 106115288719513)) (node (lf 1540278906820018198) (lf 1135007169977909302) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 141304224653501) (lf 8707691939896383438856) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 9002839848374808018958) (lf 4630683653)) (node (lf 31338833174565) (lf 116559172206676) (lf 31338833174565) (lf 31338833174565)) (node (lf 17248559289) (lf 6641602578033813061672) (lf 17248559289) (lf 17248559289)) (node (lf 1990851) (lf 1130512367516958732) (lf 1990851) (lf 1990851))) (node (node (lf 5167751181) (lf 3178861) (lf 114359276273686) (lf 5167751181)) (node (lf 11142328842320922066958) (lf 783709905562746904) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1044949476249747652) (lf 9297969755648862617644) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9224444023324234301610) (lf 1130531060959739942) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516071190661) (lf 900805692213452828) (lf 8707908129171172032550) (lf 99516071190661)) (node (lf 93696104730989123407855638) (lf 7527046286976412385308) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5436448841) (lf 8264961099116549947444) (lf 5436448841) (lf 5436448841)) (node (lf 139104664576181) (lf 1130538762373087342) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121506572181645) (lf 1008913530458210348) (lf 1153055658313941062) (lf 121506572181645)) (node (lf 516147) (lf 819749693805658142) (lf 516147) (lf 516147)) (node (lf 761883) (lf 8265105220901695832128) (lf 761883) (lf 761883)) (node (lf 17248813248) (lf 127552476479496) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 8707908115977032499214) (lf 2617319431)) (node (lf 15637749927) (lf 702645106767003672) (lf 15637749927) (lf 15637749927)) (node (lf 97926681115941660810297348) (lf 7822230227550390878248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241445) (lf 828747553117241358) (lf 15638241445) (lf 15638241445))) (node (node (lf 122891) (lf 3449251) (lf 9002758795676143108132) (lf 122891)) (node (lf 12953428137) (lf 8265006119719660945432) (lf 12953428137) (lf 12953428137)) (node (lf 59928820162629) (lf 8265060173910305767468) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104127393965) (lf 1130512371275055172) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 47830836387863) (lf 107213926793246) (lf 9002947957855609290808) (lf 47830836387863)) (node (lf 7010591510958326464662) (lf 8264952078723155656732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14430150867) (lf 8265060178308352278580) (lf 14430150867) (lf 14430150867)) (node (lf 974935) (lf 8707502788712033533960) (lf 974935) (lf 974935))) (node (node (lf 6510092319) (lf 1008905279020490804) (lf 129757942218856) (lf 6510092319)) (node (lf 2056371) (lf 1008901980485435422) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 9298167929425630068808) (lf 1663131) (lf 1663131)) (node (lf 3293449) (lf 78074720927756) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7305658333200028598407) (lf 3539279) (lf 7674674278363839266836) (lf 7305658333200028598407)) (node (lf 3154468875) (lf 810731499300306968) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821732469624815622) (lf 7822320299542938452008) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 1130512368053829652) (lf 16040927463) (lf 16040927463))) (node (node (lf 663567) (lf 3473791) (lf 129753378816036) (lf 663567)) (node (lf 64325255864357) (lf 9298122867041077215256) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724033677) (lf 7822230230848925761582) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 1130538759688732742) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870386017198226) (lf 116559171977246) (lf 1153056756886061112) (lf 963870386017198226)) (node (lf 3825655833) (lf 7527172387765978988572) (lf 3825655833) (lf 3825655833)) (node (lf 134704470319301) (lf 8265006136212335362102) (lf 134704470319301) (lf 134704470319301)) (node (lf 206716105818216) (lf 90169080578056) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1351717) (lf 954868685058244672) (lf 1153056760107286632) (lf 1351717)) (node (lf 12953559221) (lf 963870381587218462) (lf 12953559221) (lf 12953559221)) (node (lf 15101304989) (lf 9298167936022699835476) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 108861046964236) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3522861) (lf 9076473702282449567758) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 954875276826345507) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 112157702848542) (lf 12953575607) (lf 12953575607)) (node (lf 1892581) (lf 1130531058946473992) (lf 1892581) (lf 1892581))) (node (node (lf 1138699) (lf 3408225) (lf 6789140491931134230550) (lf 1138699)) (node (lf 130303739125901) (lf 7379472332187444281368) (lf 130303739125901) (lf 130303739125901)) (node (lf 12101424440460528091144) (lf 7527055302971760164908) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 128108474212521) (lf 1130534359360454692) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 83417800140907063963435012) (lf 1134996726496591896) (lf 1153022670817132582) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 7084306414808068325404) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1712209) (lf 9298077843139431333934) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 2097403) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101165338640532) (lf 1008913530189774888) (lf 127556637229126) (lf 101165338640532)) (node (lf 101716973658265) (lf 810740295393411102) (lf 101716973658265) (lf 101716973658265)) (node (lf 135804116164759) (lf 8265042170506912530496) (lf 135804116164759) (lf 135804116164759)) (node (lf 9445872513900345000124) (lf 1153022668803866632) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 11074084997) (lf 3391803) (lf 108861181181966) (lf 11074084997)) (node (lf 57728185999399) (lf 117658683834454) (lf 57728185999399) (lf 57728185999399)) (node (lf 614467) (lf 7895981175048344272936) (lf 614467) (lf 614467)) (node (lf 7315726437) (lf 1044920335097200652) (lf 7315726437) (lf 7315726437))) (node (node (lf 112710479093899) (lf 3285391) (lf 1153035863883120662) (lf 112710479093899)) (node (lf 11745452175) (lf 7379508360984463310872) (lf 11745452175) (lf 11745452175)) (node (lf 1044949476249747592) (lf 819749697698054188) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727060930637) (lf 1130537658029604902) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 117108525670533) (lf 1008895937198424092) (lf 9003074048749571244070) (lf 117108525670533)) (node (lf 105015777091751) (lf 774704905331245084) (lf 105015777091751) (lf 105015777091751)) (node (lf 62128917192777) (lf 7527136372163099492404) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104664330421) (lf 140753998102555) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 990895282651873420) (lf 819750800632234030) (lf 130855843250256) (lf 990895282651873420)) (node (lf 417819) (lf 954857684640038942) (lf 417819) (lf 417819)) (node (lf 1810643) (lf 9298167925027583557696) (lf 1810643) (lf 1810643)) (node (lf 3195139) (lf 135249057988616) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3457353) (lf 9003074035555431710734) (lf 2617434119)) (node (lf 11342749833) (lf 6641530511643681980440) (lf 11342749833) (lf 11342749833)) (node (lf 112713432342661) (lf 7084369471799921393704) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 10403037198) (lf 16443547845) (lf 16443547845))) (node (node (lf 3154370575) (lf 3219847) (lf 8707691955289546227748) (lf 3154370575)) (node (lf 12886311080) (lf 7822320290746845429784) (lf 12886311080) (lf 12886311080)) (node (lf 100344827939109294114947140) (lf 8265096202707324796972) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1135037413930401964) (lf 1130531062973005892) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 47832447049751) (lf 98960543219742) (lf 134152767569976) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 7379517370382741323804) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14430134419) (lf 8265096207105371308084) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 81372987424776) (lf 7986667575) (lf 7986667575))) (node (node (lf 794653) (lf 1135006073083625524) (lf 17181769832) (lf 794653)) (node (lf 9224227824150015983770) (lf 864790088797028382) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 954875278705459276) (lf 6510321741) (lf 6510321741)) (node (lf 3440913) (lf 81373255860236) (lf 3440913) (lf 3440913)))) (node (node (node (lf 4899151881) (lf 3473749) (lf 107762072190996) (lf 4899151881)) (node (lf 15772000427) (lf 918817891967811608) (lf 15772000427) (lf 15772000427)) (node (lf 1035945575462789314) (lf 9298059825442386935848) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16577847527) (lf 1130534358286712852) (lf 16577847527) (lf 16577847527))) (node (node (lf 663561) (lf 89620398456856) (lf 8707908128071660404772) (lf 663561)) (node (lf 93091568025198314593337364) (lf 756690501989810204) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886822541) (lf 8264961095818015064110) (lf 130305886822541) (lf 130305886822541)) (node (lf 131407344877742) (lf 1044949473161969744) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 1677910037) (lf 123156241842206) (lf 114362363281476) (lf 1677910037)) (node (lf 31339638497305) (lf 9298059818845317169180) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510330671253) (lf 900819988549009462) (lf 121510330671253) (lf 121510330671253)) (node (lf 206715971502136) (lf 1153011673687425032) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 88255274414891845003001860) (lf 1008911880586788928) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685058221) (lf 900825483422728222) (lf 12685058221) (lf 12685058221)) (node (lf 16980353229) (lf 1135024762163953750) (lf 16980353229) (lf 16980353229)) (node (lf 3178789) (lf 127552744914956) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155655) (lf 3162407) (lf 17181016076) (lf 155655)) (node (lf 8412526040113757855906) (lf 107215269527616) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16980091037) (lf 105560632983582) (lf 16980091037) (lf 16980091037)) (node (lf 1843297) (lf 738675560167014408) (lf 1843297) (lf 1843297))) (node (node (lf 110511187370119) (lf 3424599) (lf 9002947938064399990804) (lf 110511187370119)) (node (lf 1417261) (lf 1134990677302820888) (lf 1417261) (lf 1417261)) (node (lf 1646665) (lf 9298077839840896450600) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 747687708499165220) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 810737553325326360) (lf 1153051257985663012) (lf 14161191059)) (node (lf 134702591025331) (lf 864776894657314844) (lf 134702591025331) (lf 134702591025331)) (node (lf 8707854107422429315212) (lf 7822284274044454305838) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792662171728) (lf 1130538760359821392) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 31337759301641) (lf 13087146014) (lf 130855037943876) (lf 31337759301641)) (node (lf 4362543129) (lf 9298077833243826683932) (lf 4362543129) (lf 4362543129)) (node (lf 1098995421161226388) (lf 8265096208204882935862) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1711436585663037532) (lf 8707610875103090622472) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 7158066364012550996100) (lf 3375413) (lf 9076536752677232869390) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 112157702848579) (lf 127005875364007) (lf 127005875364007)) (node (lf 1441187619047702584) (lf 1135023662652096542) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1925351) (lf 140754333794312) (lf 1925351) (lf 1925351))) (node (node (lf 11476787339) (lf 3162467) (lf 91269531746326) (lf 11476787339)) (node (lf 15906218125) (lf 9297933715856727310360) (lf 15906218125) (lf 15906218125)) (node (lf 128107132035271) (lf 7084360466799689891884) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541313192) (lf 891803996086911014) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 117108257235091) (lf 774708756574732316) (lf 8560181054193896308774) (lf 117108257235091)) (node (lf 9002857885867424645268) (lf 756690506821730332) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7583965257) (lf 963865985285799982) (lf 7583965257) (lf 7583965257)) (node (lf 8389566565) (lf 1130538761970434152) (lf 8389566565) (lf 8389566565))) (node (node (lf 253979) (lf 864785697394393132) (lf 17181491270) (lf 253979)) (node (lf 833265998702641304) (lf 954855485616750622) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 999917328870719638) (lf 8265060184905422045248) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 210014640652350) (lf 108860778528776) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 9076734911060837531662) (lf 11074183301)) (node (lf 57728185999369) (lf 123158389456992) (lf 57728185999369) (lf 57728185999369)) (node (lf 1728707) (lf 8264925063722461151272) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1130537656284774412) (lf 7315693605) (lf 7315693605))) (node (node (lf 774704907278172292) (lf 3482023) (lf 17181098006) (lf 774704907278172292)) (node (lf 16040452239) (lf 7379517368183718068248) (lf 16040452239) (lf 16040452239)) (node (lf 15772262603) (lf 864785693971841068) (lf 15772262603) (lf 15772262603)) (node (lf 110016382146554406048989228) (lf 16845832248) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 7822230220957885309074) (lf 107212853608476) (lf 107764488110136) (lf 7822230220957885309074)) (node (lf 135802102669463) (lf 783712104586002460) (lf 135802102669463) (lf 135802102669463)) (node (lf 123159329734856) (lf 9298023803242437673012) (lf 123159329734856) (lf 123159329734856)) (node (lf 1103514964915290292) (lf 7674476113383164837896) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 2080612377) (lf 107214061568046) (lf 8781695128555888640080) (lf 2080612377)) (node (lf 2056381) (lf 810743593928343582) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 9298077857433082495048) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 9076842994153359736840) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13355786375) (lf 3457357) (lf 1153055654555844622) (lf 13355786375)) (node (lf 12416524425) (lf 7895909108658213191704) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172896167502018) (lf 8264961092519480180776) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 1071941932995690510) (lf 7449944167) (lf 7449944167))) (node (node (lf 11678113926) (lf 3473789) (lf 7305793448880598712356) (lf 11678113926)) (node (lf 16308936883) (lf 7896125281440327368728) (lf 16308936883) (lf 16308936883)) (node (lf 114912724082885) (lf 9298122878036193493036) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856929839) (lf 13288824902) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 100615582834823) (lf 107215269134366) (lf 9003056044246666379320) (lf 100615582834823)) (node (lf 31339772813337) (lf 7379562406379015110684) (lf 31339772813337) (lf 31339772813337)) (node (lf 64327135043605) (lf 9298122882434240004148) (lf 64327135043605) (lf 64327135043605)) (node (lf 135805928128694) (lf 6789077433839769534472) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 303139) (lf 1135007172595253302) (lf 17181818990) (lf 303139)) (node (lf 8389140541) (lf 1008905279020367902) (lf 8389140541) (lf 8389140541)) (node (lf 6241820701) (lf 1008918474234003532) (lf 6241820701) (lf 6241820701)) (node (lf 3277079) (lf 91268860657676) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 9003074034455920082956) (lf 1138821)) (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 532543) (lf 963880277192015902) (lf 532543) (lf 532543)) (node (lf 1153045214564942032) (lf 1130504670667014152) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 110512261111941) (lf 3359067) (lf 135249863294996) (lf 110512261111941)) (node (lf 11068532865973856059428) (lf 7084306412609045069848) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 57729796874311) (lf 8265105207707556298792) (lf 57729796874311) (lf 57729796874311)) (node (lf 7584161893) (lf 891802896575283236) (lf 7584161893) (lf 7584161893))) (node (node (lf 7748434236364146507923) (lf 918817891968114712) (lf 7674674288259443916838) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 963856087935860764) (lf 103916265447573) (lf 103916265447573)) (node (lf 7449747471) (lf 7896107279136445759534) (lf 7449747471) (lf 7449747471)) (node (lf 7986913395) (lf 15838961772) (lf 7986913395) (lf 7986913395))) (node (node (lf 3825410057) (lf 774711505823563816) (lf 8707908145663846449220) (lf 3825410057)) (node (lf 101717107974313) (lf 963856089681149980) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426781003799) (lf 963870383332311094) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020088509751603462204) (lf 7674674271766769500168) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 2483134469) (lf 3522869) (lf 101164599672846) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 963886874261880899) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559225) (lf 123152819290142) (lf 12953559225) (lf 12953559225)) (node (lf 1990891) (lf 828747552983023628) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3178857) (lf 107762206408726) (lf 1155085)) (node (lf 61026049777679) (lf 7527055291976643887128) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912455598217) (lf 7896017206044386557996) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726091) (lf 11141341222) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321931657349) (lf 864780749122306076) (lf 129753513033766) (lf 86321931657349)) (node (lf 65424767508519) (lf 6715389547731715719196) (lf 65424767508519) (lf 65424767508519)) (node (lf 925777) (lf 1135002771931398190) (lf 925777) (lf 925777)) (node (lf 7852433461) (lf 140754334613612) (lf 7852433461) (lf 7852433461))) (node (node (lf 1286173) (lf 954857684640227372) (lf 1153049061244076102) (lf 1286173)) (node (lf 499763) (lf 1134999473395925022) (lf 499763) (lf 499763)) (node (lf 9076798001593970114710) (lf 8265096213702441074752) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304224555201) (lf 9002947931467330224136) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1105927) (lf 3178821) (lf 134149948997646) (lf 1105927)) (node (lf 92919941079177) (lf 138549404860528) (lf 92919941079177) (lf 92919941079177)) (node (lf 46734143692805) (lf 7084360464600666636328) (lf 46734143692805) (lf 46734143692805)) (node (lf 15906709733) (lf 738675560569667598) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 3375481) (lf 91270471270436) (lf 7527046286980775231620)) (node (lf 11745468585) (lf 7379562404179991855128) (lf 11745468585) (lf 11745468585)) (node (lf 1679437) (lf 900814490990870572) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 1130534360702631992) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1237015) (lf 92369915805726) (lf 1153030368606601272) (lf 1237015)) (node (lf 105015642742935) (lf 7379508363183486566428) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159329734856) (lf 900818889037381684) (lf 123159329734856) (lf 123159329734856)) (node (lf 974963) (lf 6789041405042750504968) (lf 974963) (lf 974963))) (node (node (lf 4362330137) (lf 954862087988478004) (lf 1153052360450097232) (lf 4362330137)) (node (lf 2056383) (lf 918829986595848222) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 9298113886230101524552) (lf 2056403) (lf 2056403)) (node (lf 3383707) (lf 1153052355618258952) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 3408207) (lf 90169885884436) (lf 11208417415)) (node (lf 8560118005452542083208) (lf 756688302966554648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8412670172895966150788) (lf 7822284270745919422504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 1130494775867523092) (lf 7449927719) (lf 7449927719))) (node (node (lf 5435940877) (lf 3383707) (lf 1153030367264423972) (lf 5435940877)) (node (lf 1482805) (lf 954846691403137048) (lf 1482805) (lf 1482805)) (node (lf 112713566560397) (lf 6715425586424339398702) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 1130533262130511942) (lf 7584210991) (lf 7584210991))) (node (node (lf 118209782145159) (lf 112161125400606) (lf 9003083065844430651448) (lf 118209782145159)) (node (lf 4362543159) (lf 8265006121918684200988) (lf 4362543159) (lf 4362543159)) (node (lf 12544308434414017740820) (lf 7379562420672666271798) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986913337) (lf 1153003977105915912) (lf 7986913337) (lf 7986913337))) (node (node (lf 1368227) (lf 918839888039215168) (lf 9003074085033454960744) (lf 1368227)) (node (lf 4094009373) (lf 900819985864507422) (lf 4094009373) (lf 4094009373)) (node (lf 15101305045) (lf 963886876006727764) (lf 15101305045) (lf 15101305045)) (node (lf 3490077) (lf 1153022669072302092) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 1153056753933271052) (lf 1138823)) (node (lf 88859811120685952419553314) (lf 109958679560259) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 4228243487) (lf 954875276826345502) (lf 4228243487) (lf 4228243487)) (node (lf 140752589668560) (lf 10402988040) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 900812293645844612) (lf 3490139) (lf 9076843000750429503508) (lf 900812293645844612)) (node (lf 11611234469) (lf 9297915701458217795608) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 9298167911833444024360) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 1044925283906158628) (lf 7047028777) (lf 7047028777))) (node (node (lf 46731190542357) (lf 89620399128600) (lf 8781478932684030279718) (lf 46731190542357)) (node (lf 103915996881045) (lf 6346436651858344083484) (lf 103915996881045) (lf 103915996881045)) (node (lf 1504246260973486094) (lf 7822338317239982850094) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 16577880275) (lf 16846323828) (lf 16577880275) (lf 16577880275))) (node (node (lf 101715094446217) (lf 918841537642201128) (lf 114362497499206) (lf 101715094446217)) (node (lf 101717107875993) (lf 1134992876326748188) (lf 101717107875993) (lf 101717107875993)) (node (lf 1540295949585891350) (lf 7527172407557188288576) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 139104664527037) (lf 8781478916191355863048) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 9076626824669780443150) (lf 4630814725)) (node (lf 22542605918217) (lf 116555749425219) (lf 22542605918217) (lf 22542605918217)) (node (lf 1153027620231151800) (lf 7379472340983537303592) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990819) (lf 1130517865075179532) (lf 1990819) (lf 1990819))) (node (node (lf 42334217805837) (lf 3244397) (lf 8560226081394077073430) (lf 42334217805837)) (node (lf 11142328850567594852366) (lf 9297942723055982067736) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 936859236700815496) (lf 7379517379178834346028) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1941613) (lf 1130533259983028262) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 918820090991370268) (lf 8781695105466144456742) (lf 117108257235077)) (node (lf 101717107957927) (lf 7822194192156302082076) (lf 101717107957927) (lf 101717107957927)) (node (lf 62128917192781) (lf 819754095744565300) (lf 62128917192781) (lf 62128917192781)) (node (lf 134706483601589) (lf 140753461166107) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 846763051944411276) (lf 94565516730412) (lf 1153056757825585222) (lf 846763051944411276)) (node (lf 516139) (lf 864785690750451742) (lf 516139) (lf 516139)) (node (lf 680011) (lf 963875880890449984) (lf 680011) (lf 680011)) (node (lf 141304157438144) (lf 129751499767816) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 4764803079) (lf 3162439) (lf 8781695092272004923406) (lf 4764803079)) (node (lf 101716168335497) (lf 6198808653873847435288) (lf 101716168335497) (lf 101716168335497)) (node (lf 97926681115943859833552900) (lf 7896017203845363302440) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1130511268139532302) (lf 16443613413) (lf 16443613413))) (node (node (lf 3154370575) (lf 3506553) (lf 1153012775078117412) (lf 3154370575)) (node (lf 11678351528) (lf 864774698855563288) (lf 11678351528) (lf 11678351528)) (node (lf 44535388872717) (lf 918828889500385324) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598604) (lf 1130517868833275972) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 47832447000599) (lf 95668450738206) (lf 127555697705016) (lf 47832447000599)) (node (lf 9076653869361651925158) (lf 810733702350274588) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16309199059) (lf 918833287546896436) (lf 16309199059) (lf 16309199059)) (node (lf 974903) (lf 8781289765007005958152) (lf 974903) (lf 974903))) (node (node (lf 237593) (lf 1008913530995081268) (lf 130857453863016) (lf 237593)) (node (lf 1400987) (lf 95665028186142) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 1135017065582559304) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244301) (lf 8707502790911056789516) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3375445) (lf 101165002326036) (lf 1122313)) (node (lf 7181033515) (lf 819738698689265688) (lf 7181033515) (lf 7181033515)) (node (lf 127008023060679) (lf 7896107275837910876200) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577798375) (lf 1130517865612050452) (lf 16577798375) (lf 16577798375))) (node (node (lf 106505) (lf 3506559) (lf 134151425392676) (lf 106505)) (node (lf 64324987297813) (lf 1008889886931681304) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306155323533) (lf 8264952088618760306734) (lf 130306155323533) (lf 130306155323533)) (node (lf 131407344877742) (lf 140754334302278) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 963870386017198214) (lf 116553870237726) (lf 108864805060676) (lf 963870386017198214)) (node (lf 35737953542185) (lf 7896107269240841109532) (lf 35737953542185) (lf 35737953542185)) (node (lf 117112149942421) (lf 864791191529979958) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693418338862825528) (lf 8560027915313891016712) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 29140078370853) (lf 954868679756505152) (lf 1153052362329145452) (lf 29140078370853)) (node (lf 12953559213) (lf 1008906378532012062) (lf 12953559213) (lf 12953559213)) (node (lf 14832804045) (lf 1135023662652325972) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 114358605185036) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204363) (lf 3359023) (lf 6789140487533087719438) (lf 1204363)) (node (lf 100617059377319) (lf 954875276826345539) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953575599) (lf 1135019264605519902) (lf 12953575599) (lf 12953575599)) (node (lf 1925349) (lf 1130533257969762312) (lf 1925349) (lf 1925349))) (node (node (lf 1006739467) (lf 3440993) (lf 7674584207470803320854) (lf 1006739467)) (node (lf 12684992677) (lf 7527046284777389129752) (lf 12684992677) (lf 12684992677)) (node (lf 12101532526851584983048) (lf 7822203208151649861676) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 128108541542600) (lf 140754334023716) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 83418980840616371656237074) (lf 89620666892316) (lf 7305793449980110340134) (lf 83418980840616371656237074)) (node (lf 9002857885867424759972) (lf 7379454319987958022172) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5436448841) (lf 8265096203806836424750) (lf 5436448841) (lf 5436448841)) (node (lf 2007157) (lf 1130533264412213352) (lf 2007157) (lf 2007157))) (node (node (lf 828746454143238280) (lf 107213658914856) (lf 129755660517446) (lf 828746454143238280)) (node (lf 106115288604825) (lf 819747494782369822) (lf 106115288604825) (lf 106115288604825)) (node (lf 135804653068487) (lf 900825486107148352) (lf 135804653068487) (lf 135804653068487)) (node (lf 9445872513899808129212) (lf 7674728314962298044424) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 13221568645) (lf 3473723) (lf 114358739402766) (lf 13221568645)) (node (lf 57727112241161) (lf 117655261069379) (lf 57727112241161) (lf 57727112241161)) (node (lf 680003) (lf 8264916056523206393896) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1130531059214909452) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552835723) (lf 3375473) (lf 127553416003606) (lf 112711552835723)) (node (lf 16040452267) (lf 7527082313574408159256) (lf 16040452267) (lf 16040452267)) (node (lf 1044949476249731208) (lf 7379562415175108132908) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727060930605) (lf 140754334040102) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117110136348821) (lf 1008892084880957468) (lf 1153051258119880742) (lf 117110136348821)) (node (lf 105015777091735) (lf 9297933718055750565916) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510223433) (lf 7822284277342989189172) (lf 6510223433) (lf 6510223433)) (node (lf 134705544077493) (lf 140754334695542) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 8117414155484147122316) (lf 864786796906020910) (lf 134154378182736) (lf 8117414155484147122316)) (node (lf 11584834534455200006170) (lf 963864884028997662) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1810635) (lf 1135012667536048192) (lf 1810635) (lf 1810635)) (node (lf 3219847) (lf 17180983304) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4765048839) (lf 3490121) (lf 1153051256509267982) (lf 4765048839)) (node (lf 15637749925) (lf 6715317487938654404632) (lf 15637749925) (lf 15637749925)) (node (lf 125908377215173) (lf 7379517376979811090472) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547813) (lf 16845488142) (lf 16443547813) (lf 16443547813))) (node (node (lf 95667109314694) (lf 3375485) (lf 8781478931584518651940) (lf 95667109314694)) (node (lf 1466419) (lf 8265042148516679974936) (lf 1466419) (lf 1466419)) (node (lf 100344237589254090412032012) (lf 954857686519414828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9298226494919463764140) (lf 1130533261996294212) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 84023517438318590189256710) (lf 100060054863902) (lf 135252279214136) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 7822239228152575868956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8929188018558074372242) (lf 954862084565925940) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 135805995245751) (lf 8559955857719852957704) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6510092317) (lf 1135014320561684532) (lf 134156257230956) (lf 6510092317)) (node (lf 1548349) (lf 900818886352863262) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 9298113888429124780108) (lf 8389402717) (lf 8389402717)) (node (lf 3457297) (lf 8559955859918876213260) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4899282953) (lf 3490133) (lf 8560172037099036901396) (lf 4899282953)) (node (lf 11745452171) (lf 954846689523646488) (lf 11745452171) (lf 11745452171)) (node (lf 963880284776317062) (lf 7822338313941447966760) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040911047) (lf 1130537656821645332) (lf 16040911047) (lf 16040911047))) (node (node (lf 1225023080049508360) (lf 83567380250648) (lf 8781695104366632828964) (lf 1225023080049508360)) (node (lf 93091568025196665124454420) (lf 774704900767727644) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 8707854109071898132676) (lf 819750797209681966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856946281) (lf 1130531063778312272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 13745439023113) (lf 123151745310750) (lf 8560226106682844512324) (lf 13745439023113)) (node (lf 3825639465) (lf 7822338307344378200092) (lf 3825639465) (lf 3825639465)) (node (lf 134704470204565) (lf 9298059833138968330294) (lf 134704470204565) (lf 134704470204565)) (node (lf 2072827) (lf 6789149491433807593480) (lf 2072827) (lf 2072827))) (node (node (lf 88255274414894044026257412) (lf 1008911876090257472) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12685058205) (lf 918839882200645662) (lf 12685058205) (lf 12685058205)) (node (lf 14832738461) (lf 1135030259722092640) (lf 14832738461) (lf 14832738461)) (node (lf 3195173) (lf 129751768203276) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 155659) (lf 3211559) (lf 8707908114877520871436) (lf 155659)) (node (lf 8412490009117514285188) (lf 1135012670153392192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1564735) (lf 1135012667535654942) (lf 1564735) (lf 1564735)) (node (lf 193520556802128) (lf 747682759421771784) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 110512261111943) (lf 3473751) (lf 127553281785876) (lf 110512261111943)) (node (lf 59926403964965) (lf 6346436649659320827928) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 8265096200508301541416) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266164902) (lf 1130494776941264932) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 864780748853870616) (lf 1153052357497307172) (lf 12013723795)) (node (lf 99517816152213) (lf 900805692213149724) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707854109071898083468) (lf 7896071250339426730030) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657386792662138960) (lf 15570108443) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1677893641) (lf 138549404860446) (lf 134153572876356) (lf 1677893641)) (node (lf 3825541145) (lf 954848890426392604) (lf 3825541145) (lf 3825541145)) (node (lf 9003002017000365523092) (lf 954863184077553718) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1711436585663037500) (lf 9002758780282980319240) (lf 1711436585663037500) (lf 1711436585663037500)))) (node (node (node (lf 1409359877) (lf 3391797) (lf 91268994875406) (lf 1409359877)) (node (lf 6715398561535624495238) (lf 112163273179212) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953575609) (lf 1008923970718318622) (lf 12953575609) (lf 12953575609)) (node (lf 1990887) (lf 698136016963354636) (lf 1990887) (lf 1990887))) (node (node (lf 13624270987) (lf 3195235) (lf 101165136543766) (lf 13624270987)) (node (lf 130303739076749) (lf 6641611576436974796824) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 7379508371979579588652) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108407095464) (lf 1130512369261789222) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 99516339626131) (lf 783715955829489692) (lf 114360350015526) (lf 99516339626131)) (node (lf 1499191) (lf 9297915703657241051164) (lf 1499191) (lf 1499191)) (node (lf 663625) (lf 9298122879135705120814) (lf 663625) (lf 663625)) (node (lf 8389566549) (lf 140754334580840) (lf 8389566549) (lf 8389566549))) (node (node (lf 1286299) (lf 900814488306475052) (lf 8781695123058330501190) (lf 1286299)) (node (lf 864792845495894168) (lf 963862685005709342) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1108007568553951382) (lf 918839884616663104) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 25636552766) (lf 1153030365385375752) (lf 25636552766) (lf 25636552766)))) (node (node (node (lf 13221666949) (lf 3408193) (lf 127552879132686) (lf 13221666949)) (node (lf 10920940896786378424328) (lf 1135030262339436640) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1613893) (lf 783718701655769128) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1130538755796418572) (lf 7852564549) (lf 7852564549))) (node (node (lf 918820095354028164) (lf 3506545) (lf 8707908120375079010326) (lf 918820095354028164)) (node (lf 96218744414351) (lf 7896026202248525037592) (lf 96218744414351) (lf 96218744414351)) (node (lf 13758980235) (lf 7822320301741961707564) (lf 13758980235) (lf 13758980235)) (node (lf 110016824868412175078228012) (lf 1130531062167699512) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7822230218758660702340) (lf 1134996726765027356) (lf 8560172056890246201400) (lf 7822230218758660702340)) (node (lf 100617327796375) (lf 9297942725255005323292) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027423944) (lf 7822320306140008218676) (lf 14027423944) (lf 14027423944)) (node (lf 9298262528114529304756) (lf 8707493781512778776584) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 253981) (lf 1135002774548742190) (lf 9003056057440805912656) (lf 253981)) (node (lf 1564851) (lf 819750793317302302) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 7896161336625625464904) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 1153049057083326472) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134610055) (lf 3490125) (lf 6789077440436839301140) (lf 10134610055)) (node (lf 15637881001) (lf 8264843990133075312664) (lf 15637881001) (lf 15637881001)) (node (lf 7822338331541218279556) (lf 819747498674798632) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274567) (lf 1130534357884059662) (lf 7047274567) (lf 7047274567))) (node (node (lf 95667109314694) (lf 3506557) (lf 107763145932836) (lf 95667109314694)) (node (lf 12282388627) (lf 8265060162915189489688) (lf 12282388627) (lf 12282388627)) (node (lf 130306155323595) (lf 1008900882047959084) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129856897071) (lf 16845946950) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 118207768879239) (lf 109962102112286) (lf 1153049060304551992) (lf 118207768879239)) (node (lf 3825655861) (lf 7527136358968959959068) (lf 3825655861) (lf 3825655861)) (node (lf 12544308438262509879364) (lf 1008905280094470196) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1112522164304265398) (lf 82472499068936) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 319523) (lf 900825489529700416) (lf 135256305746036) (lf 319523)) (node (lf 4094074925) (lf 98963563118622) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 9298167931624653324364) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 7674674273965792755724) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 1153051256375050252) (lf 1204357)) (node (lf 30239724216359) (lf 963880277192015939) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228309039) (lf 1008916274136809502) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095056) (lf 1130511267736879112) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 110512261243017) (lf 3391835) (lf 17181081620) (lf 110512261243017)) (node (lf 11068532857727317475340) (lf 7379454317788934766616) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535120453641) (lf 963862686750916648) (lf 44535120453641) (lf 44535120453641)) (node (lf 7584161865) (lf 1130512369127571492) (lf 7584161865) (lf 7584161865))) (node (node (lf 1220629) (lf 963853888912908312) (lf 101166210285606) (lf 1220629)) (node (lf 101716973625493) (lf 1008892084880654364) (lf 101716973625493) (lf 101716973625493)) (node (lf 5033746447) (lf 8265042160611307880494) (lf 5033746447) (lf 5033746447)) (node (lf 16577896691) (lf 16846258284) (lf 16577896691) (lf 16577896691))) (node (node (lf 84122774184073) (lf 783718705078321192) (lf 9003056050843736145988) (lf 84122774184073)) (node (lf 101717107974297) (lf 9298122869240100470812) (lf 101717107974297) (lf 101717107974297)) (node (lf 65426780905495) (lf 1008906379606097974) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304224719085) (lf 101164197019656) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 8560117990604973473806) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 1008922871206674499) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 141300197728441) (lf 1135030259721961502) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925315) (lf 1130504670935449612) (lf 1925315) (lf 1925315))) (node (node (lf 3020136461) (lf 3211625) (lf 7674737329858134196246) (lf 3020136461)) (node (lf 11142112669538808283150) (lf 7895990173451506008088) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 128106595131529) (lf 8264952087519248678956) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726059) (lf 16845684774) (lf 15906726059) (lf 15906726059))) (node (node (lf 99516339658901) (lf 864776894858919964) (lf 135251071254566) (lf 99516339658901)) (node (lf 65424633159703) (lf 7084324429206577840156) (lf 65424633159703) (lf 65424633159703)) (node (lf 53331750395977) (lf 7084369478396991160372) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727329169461) (lf 1130537662861443182) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946329101) (lf 963864884029186092) (lf 9003074066341757288518) (lf 1946329101)) (node (lf 499755) (lf 783720896249823262) (lf 499755) (lf 499755)) (node (lf 761939) (lf 954868681635692608) (lf 761939) (lf 761939)) (node (lf 17249042656) (lf 9076734907762302648328) (lf 17249042656) (lf 17249042656)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 135249460641806) (lf 1006706695)) (node (lf 12416524455) (lf 138546787516483) (lf 12416524455) (lf 12416524455)) (node (lf 46734412128261) (lf 7379508369780556333096) (lf 46734412128261) (lf 46734412128261)) (node (lf 16443580645) (lf 747682759824424974) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828892453707908) (lf 3408249) (lf 8560036937906308562980) (lf 918828892453707908)) (node (lf 12953444525) (lf 7527136356769936703512) (lf 12953444525) (lf 12953444525)) (node (lf 59928551710789) (lf 9298059827641410191404) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 1130537659237564472) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47830433718291) (lf 94568939094046) (lf 114361557975096) (lf 47830433718291)) (node (lf 135802505322663) (lf 7527082315773431414812) (lf 135802505322663) (lf 135802505322663)) (node (lf 1728595) (lf 9298059832039456702516) (lf 1728595) (lf 1728595)) (node (lf 7986896983) (lf 78074452492296) (lf 7986896983) (lf 7986896983))) (node (node (lf 532511) (lf 954870335466537012) (lf 1153055658985029712) (lf 532511)) (node (lf 1466539) (lf 954858784151683102) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 9298122893429356281928) (lf 1728667) (lf 1728667)) (node (lf 3178761) (lf 1153055654153191432) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3457359) (lf 91269397528596) (lf 13355901063)) (node (lf 1400875) (lf 774702701744472088) (lf 1400875) (lf 1400875)) (node (lf 1630279) (lf 864783494948585512) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 1130504671472320532) (lf 7986798631) (lf 7986798631))) (node (node (lf 122889) (lf 3408255) (lf 114360215797796) (lf 122889)) (node (lf 31339638579237) (lf 8265105198911463276568) (lf 31339638579237) (lf 31339638579237)) (node (lf 130305886871693) (lf 7084360467899201519662) (lf 130305886871693) (lf 130305886871693)) (node (lf 909359) (lf 1130534361642156102) (lf 909359) (lf 909359))) (node (node (lf 819738705199775878) (lf 112155286855710) (lf 1153052358839484472) (lf 819738705199775878)) (node (lf 31339772715033) (lf 864776897878818844) (lf 31339772715033) (lf 31339772715033)) (node (lf 102762974726246480931749908) (lf 7527136373262611120182) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7986815033) (lf 6125057697579801018376) (lf 7986815033) (lf 7986815033))) (node (node (lf 1400995) (lf 918839882200670272) (lf 1153052362060709992) (lf 1400995)) (node (lf 8389107757) (lf 918834384642424862) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 9298122900026426048596) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 107761535320076) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 7674521152677973508110) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 109964249923656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 516143) (lf 963882476215304222) (lf 516143) (lf 516143)) (node (lf 140752589652176) (lf 16845438984) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 900812294652502150) (lf 3318163) (lf 1153051256911921172) (lf 900812294652502150)) (node (lf 11611234445) (lf 6715389545532692463640) (lf 11611234445) (lf 11611234445)) (node (lf 57729259970569) (lf 1134999473396514856) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 1130533259848810532) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 46732801155093) (lf 83570400452632) (lf 9002839861568947552294) (lf 46732801155093)) (node (lf 134702859460757) (lf 6641584557038233780252) (lf 134702859460757) (lf 134702859460757)) (node (lf 1504262754050588686) (lf 8265060175009817395246) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 16577880243) (lf 16846340214) (lf 16577880243) (lf 16577880243))) (node (node (lf 828746454143238280) (lf 963862685005930536) (lf 8560226107782356140102) (lf 828746454143238280)) (node (lf 106115288703145) (lf 774711497837576222) (lf 106115288703145) (lf 106115288703145)) (node (lf 135804116164807) (lf 7822320312737077985344) (lf 135804116164807) (lf 135804116164807)) (node (lf 9445872513900345131228) (lf 9002839845076273135624) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 9463472261) (lf 3277113) (lf 107761669537806) (lf 9463472261)) (node (lf 57727112241189) (lf 1135023665269669972) (lf 57727112241189) (lf 57727112241189)) (node (lf 565315) (lf 7527046293573482151976) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 10403020812) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 81000834017453136196747268) (lf 3309933) (lf 8781587010278994346006) (lf 81000834017453136196747268)) (node (lf 11142328850567594819598) (lf 6715425574329711493144) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8560226109437932765320) (lf 7822239236948668891180) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930667) (lf 1071947981182058534) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 117110136316053) (lf 918841536836894748) (lf 9003056034351061729318) (lf 117110136316053)) (node (lf 101717107957911) (lf 7895981168451274506268) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510223437) (lf 9297978767246163886132) (lf 6510223437) (lf 6510223437)) (node (lf 139104664461525) (lf 140754334629998) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 990878240020267148) (lf 107213927350316) (lf 127557308317776) (lf 990878240020267148)) (node (lf 516123) (lf 900814488306286622) (lf 516123) (lf 516123)) (node (lf 1558296054108602394) (lf 9298122889031309770816) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3162371) (lf 130851011411976) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543626759) (lf 3293511) (lf 9003056021156922195982) (lf 1543626759)) (node (lf 128104447402121) (lf 6346382606463792283672) (lf 128104447402121) (lf 128104447402121)) (node (lf 117111747322053) (lf 8264952085320225423400) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676933) (lf 1130512367651176462) (lf 15906676933) (lf 15906676933))) (node (node (lf 253967) (lf 3539321) (lf 101166076067876) (lf 253967)) (node (lf 12886327468) (lf 9298023787849274884120) (lf 12886327468) (lf 12886327468)) (node (lf 59928820162573) (lf 9298077842039919706156) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598572) (lf 13154607172) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 47830836371475) (lf 107214061027358) (lf 129754720993336) (lf 47830836371475)) (node (lf 9076653869361651925142) (lf 9297969746852769595420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14295916691) (lf 9298077846437966217268) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 9076437670186895654920) (lf 7986667575) (lf 7986667575))) (node (node (lf 6509797401) (lf 98966986162228) (lf 134155988795496) (lf 6509797401)) (node (lf 2056363) (lf 1135002771930857502) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 7896161338824648720460) (lf 1810525) (lf 1810525)) (node (lf 3375377) (lf 8781289767206029213708) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4899020805) (lf 3391829) (lf 8707691946493453205524) (lf 4899020805)) (node (lf 11745468587) (lf 864774695634059288) (lf 11745468587) (lf 11745468587)) (node (lf 118210990497927) (lf 8265042157312772997160) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257863) (lf 16845537300) (lf 15638257863) (lf 15638257863))) (node (node (lf 5435924489) (lf 3539327) (lf 135250937036836) (lf 5435924489)) (node (lf 93089501971846011145191444) (lf 9298167903037351002136) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 130306960629957) (lf 9297969756748374245422) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040935598) (lf 13959913552) (lf 16040935598) (lf 16040935598))) (node (node (lf 963870385950048390) (lf 116561319460894) (lf 9002902928456405270596) (lf 963870385950048390)) (node (lf 35737953542169) (lf 8265042150715703230492) (lf 35737953542169) (lf 35737953542169)) (node (lf 134704470319253) (lf 9298023804341949300790) (lf 134704470319253) (lf 134704470319253)) (node (lf 206716105818168) (lf 8707601867903835865096) (lf 206716105818168) (lf 206716105818168))) (node (node (lf 88253503491431971867082756) (lf 963875884313002048) (lf 1153055660864077932) (lf 88253503491431971867082756)) (node (lf 12953559197) (lf 100063074762782) (lf 12953559197) (lf 12953559197)) (node (lf 16980353237) (lf 1008923971792142422) (lf 16980353237) (lf 16980353237)) (node (lf 3490079) (lf 8560226075896518934540) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3408175) (lf 90169483231246) (lf 1335435)) (node (lf 96218610196615) (lf 1008918477656555596) (lf 96218610196615) (lf 96218610196615)) (node (lf 12819292335) (lf 963886874261880862) (lf 12819292335) (lf 12819292335)) (node (lf 1990885) (lf 1071941932593037320) (lf 1990885) (lf 1990885))) (node (node (lf 9597722763) (lf 3473761) (lf 90170020102166) (lf 9597722763)) (node (lf 11611185293) (lf 7895981166252251250712) (lf 11611185293) (lf 11611185293)) (node (lf 114912455614661) (lf 8264925065921484406828) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542568) (lf 828753601303609382) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 83418980840616371656237060) (lf 85766403506204) (lf 107763280150566) (lf 83418980840616371656237060)) (node (lf 9002857885867424759956) (lf 7527028272577902870556) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510223437) (lf 954858786031042606) (lf 6510223437) (lf 6510223437)) (node (lf 8389566579) (lf 1071984265065775208) (lf 8389566579) (lf 8389566579))) (node (node (lf 101165338640520) (lf 1134999476013858856) (lf 130855172161606) (lf 101165338640520)) (node (lf 7084382990303170461848) (lf 864783491727163422) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 122609976533143) (lf 9298059838636526469184) (lf 122609976533143) (lf 122609976533143)) (node (lf 9335178535360133824700) (lf 107761266884616) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 10000375941) (lf 3506491) (lf 8560226076996030562318) (lf 10000375941)) (node (lf 31338833158153) (lf 1135024762163740739) (lf 31338833158153) (lf 31338833158153)) (node (lf 1614019) (lf 774711502401011752) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1130533258238197772) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 3408241) (lf 129752439291926) (lf 95118293049477)) (node (lf 12819226791) (lf 8264952076524132401176) (lf 12819226791) (lf 12819226791)) (node (lf 1663051) (lf 7527136367765052981292) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 1130511270958104632) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117110136283269) (lf 1008913529384468508) (lf 1153056755678101542) (lf 117110136283269)) (node (lf 135802505339063) (lf 7379481341585722294300) (lf 135802505339063) (lf 135802505339063)) (node (lf 7583965257) (lf 7896071253637961613364) (lf 7583965257) (lf 7583965257)) (node (lf 1135041812513980628) (lf 5460866824533992112136) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 2080563215) (lf 1008901984982138926) (lf 135253889826896) (lf 2080563215)) (node (lf 1564861) (lf 1008900880973791262) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 7822338331533634011208) (lf 2056413) (lf 2056413)) (node (lf 3260675) (lf 8707908112678497615880) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9597689991) (lf 3375437) (lf 9003083042754686468110) (lf 9597689991)) (node (lf 101716168319113) (lf 7084252369413516525592) (lf 101716168319113) (lf 101716168319113)) (node (lf 117111478853765) (lf 7527091329569755938856) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 1044920335231418382) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597698182) (lf 3391869) (lf 9002839860469435924516) (lf 9597698182)) (node (lf 3691421747) (lf 900803495874592792) (lf 3691421747) (lf 3691421747)) (node (lf 100344827885064449117683724) (lf 9298113870836938735660) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135037413527748780) (lf 1130534361507938372) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 84023517546404981246148614) (lf 105557411520542) (lf 17181376568) (lf 84023517546404981246148614)) (node (lf 1515577) (lf 7896026204447548293148) (lf 1515577) (lf 1515577)) (node (lf 1744981) (lf 9298113875234985246772) (lf 1744981) (lf 1744981)) (node (lf 135805189939383) (lf 8707529810309797806088) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 532505) (lf 864791194952532022) (lf 135255768875116) (lf 532505)) (node (lf 4362575925) (lf 918833285130780702) (lf 4362575925) (lf 4362575925)) (node (lf 6510321693) (lf 8265105227498765598796) (lf 6510321693) (lf 6510321693)) (node (lf 3522833) (lf 82472767504396) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 108861583835156) (lf 40134926082057)) (node (lf 15772016811) (lf 963853888912605208) (lf 15772016811) (lf 15772016811)) (node (lf 1035937878814244998) (lf 7896125290236420390952) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911015) (lf 891797948437413910) (lf 16040911015) (lf 16040911015))) (node (node (lf 1543675923) (lf 107212584501272) (lf 9003056033251550101540) (lf 1543675923)) (node (lf 93091568025198314593222676) (lf 783712100156686364) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8117504253868195217548) (lf 9297978763947629002798) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856946257) (lf 1130533262801600592) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 31337759301653) (lf 123158389325854) (lf 8707800059272789360708) (lf 31337759301653)) (node (lf 3825639449) (lf 7896125283639350624284) (lf 3825639449) (lf 3825639449)) (node (lf 1098999269653364932) (lf 7822338321638029361206) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056435) (lf 7674593206973476683784) (lf 2056435) (lf 2056435))) (node (node (lf 99517413531813) (lf 1008913531800387648) (lf 99517413531813) (lf 99517413531813)) (node (lf 16980091061) (lf 954868679756480542) (lf 16980091061) (lf 16980091061)) (node (lf 16980353181) (lf 1130480481410842632) (lf 16980353181) (lf 16980353181)) (node (lf 3227941) (lf 130851279847436) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260711) (lf 8781695091172493295628) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 1135012667535679552) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362592311) (lf 918844280247222302) (lf 4362592311) (lf 4362592311)) (node (lf 141302345490641) (lf 1130494775062216712) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 92919001325701) (lf 3490135) (lf 129752305074196) (lf 92919001325701)) (node (lf 59926403915789) (lf 6641584554839210524696) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729259987013) (lf 954855487496159272) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908841) (lf 828752501791981604) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 864774695835664408) (lf 1153055656032239652) (lf 14161207443)) (node (lf 134702322573477) (lf 918820090991067164) (lf 134702322573477) (lf 134702322573477)) (node (lf 7449747527) (lf 8265006131814288850990) (lf 7449747527) (lf 7449747527)) (node (lf 1657386792527921232) (lf 15570526312) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 3825410069) (lf 138546787147806) (lf 135253084520516) (lf 3825410069)) (node (lf 94298575369917379513745432) (lf 9298113862040845713436) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1098999269653250196) (lf 9298113876334496874550) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1711436585662906428) (lf 1153012773199069192) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 2483101701) (lf 3424565) (lf 8781397854696597929998) (lf 2483101701)) (node (lf 8486322024707362447522) (lf 1135019264605519939) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 141300197744825) (lf 117655261069342) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892547) (lf 1130484879725854732) (lf 1892547) (lf 1892547))) (node (node (lf 13624500363) (lf 3309923) (lf 8560117995003019984918) (lf 13624500363)) (node (lf 8707709974640019669132) (lf 7084333434206809341976) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147913) (lf 7527082324569524437036) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 936839992360697894) (lf 7449976939) (lf 7449976939))) (node (node (lf 117108525670547) (lf 819740898585133084) (lf 8560226090190170095654) (lf 117108525670547)) (node (lf 34638441930791) (lf 6420241642551826022428) (lf 34638441930791) (lf 34638441930791)) (node (lf 7584096337) (lf 1008901981559586862) (lf 7584096337) (lf 7584096337)) (node (lf 8389566517) (lf 1130534364192292972) (lf 8389566517) (lf 8389566517))) (node (node (lf 1269907) (lf 900827139401121836) (lf 9003056051943247773766) (lf 1269907)) (node (lf 864792845361676440) (lf 1008898681950502942) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1108003719927611542) (lf 9298077853035035983936) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 25636487230) (lf 114358336749576) (lf 25636487230) (lf 25636487230)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 129751902421006) (lf 13221798021)) (node (lf 11342766245) (lf 1135030259721961539) (lf 11342766245) (lf 11342766245)) (node (lf 46734412161093) (lf 9297942731852075089960) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564517) (lf 140754333827084) (lf 7852564517) (lf 7852564517))) (node (node (lf 918828891447050372) (lf 3539313) (lf 8781695096670051434518) (lf 918828891447050372)) (node (lf 131403384938639) (lf 8264961083723387158552) (lf 131403384938639) (lf 131403384938639)) (node (lf 15772246155) (lf 7896107278036934131756) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639757) (lf 1130533261190987832) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 7822230220957683957892) (lf 1134992876326379548) (lf 1153029269094957112) (lf 7822230220957683957892)) (node (lf 135801968418983) (lf 6715425576528734748700) (lf 135801968418983) (lf 135801968418983)) (node (lf 15034097868) (lf 7896107282434980642868) (lf 15034097868) (lf 15034097868)) (node (lf 1135041811574325428) (lf 8781280757807751200776) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 4362330141) (lf 819754099167117364) (lf 9003074071839315427408) (lf 4362330141)) (node (lf 1564843) (lf 864786790262095902) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 8265096218100487585864) (lf 1826971) (lf 1826971)) (node (lf 3514795) (lf 8781713103371979554824) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208351879) (lf 3539277) (lf 82473304375316) (lf 11208351879)) (node (lf 15637749897) (lf 702645112269930520) (lf 15637749897) (lf 15637749897)) (node (lf 8412634141899923931268) (lf 9297978760649094119464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047274535) (lf 1130537656418992142) (lf 7047274535) (lf 7047274535))) (node (node (lf 1006739465) (lf 3539325) (lf 1153029267752779812) (lf 1006739465)) (node (lf 16308953267) (lf 918817894384107544) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082829) (lf 9298167914032467279916) (lf 114912724082829) (lf 114912724082829)) (node (lf 925807) (lf 1044943975603830854) (lf 925807) (lf 925807))) (node (node (lf 118209782161559) (lf 109955995164702) (lf 9003074058645175894072) (lf 118209782161559)) (node (lf 35737953558569) (lf 7822284264148849655836) (lf 35737953558569) (lf 35737953558569)) (node (lf 12544200348022960848916) (lf 9298167918430513791028) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 135805122822326) (lf 8559964864919107715080) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 352291) (lf 900825483422752832) (lf 17181868148) (lf 352291)) (node (lf 4094074909) (lf 1135006070465789982) (lf 4094074909) (lf 4094074909)) (node (lf 6241755165) (lf 1135019264605814860) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 101164465455116) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 9076870017950147264524) (lf 1335429)) (node (lf 30239321546759) (lf 109958679560227) (lf 30239321546759) (lf 30239321546759)) (node (lf 4228309023) (lf 109958679560222) (lf 4228309023) (lf 4228309023)) (node (lf 140752589668572) (lf 1130512367248523272) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 756688309476966532) (lf 3440987) (lf 8781695095570539806740) (lf 756688309476966532)) (node (lf 11068532865973856059404) (lf 8264898033328603856920) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 57729259986953) (lf 9298122875837170237480) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161833) (lf 11007123492) (lf 7584161833) (lf 7584161833))) (node (node (lf 46731190509587) (lf 1008889885857701912) (lf 8560118003799113007142) (lf 46731190509587)) (node (lf 134702591025317) (lf 85769423405084) (lf 134702591025317) (lf 134702591025317)) (node (lf 7449665551) (lf 900815590502498350) (lf 7449665551) (lf 7449665551)) (node (lf 16443662547) (lf 15973179502) (lf 16443662547) (lf 16443662547))) (node (node (lf 101715094462613) (lf 819747502097350696) (lf 1153055658179723332) (lf 101715094462613)) (node (lf 106115288719529) (lf 1008892085954936860) (lf 106115288719529) (lf 106115288719529)) (node (lf 1540295949585891398) (lf 9298167919530025418806) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 141304224719037) (lf 8560117987306438590472) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 8781478919489890746382) (lf 2483200005)) (node (lf 1384489) (lf 1008922877850550356) (lf 1384489) (lf 1384489)) (node (lf 17248559293) (lf 138546787516446) (lf 17248559293) (lf 17248559293)) (node (lf 1925283) (lf 1130511268005314572) (lf 1925283) (lf 1925283))) (node (node (lf 5167620109) (lf 3309929) (lf 108861718052886) (lf 5167620109)) (node (lf 11142328850567594852390) (lf 8264925054926368129048) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 128107132035209) (lf 810742498443296812) (lf 128107132035209) (lf 128107132035209)) (node (lf 15772246187) (lf 1044926383417786406) (lf 15772246187) (lf 15772246187))) (node (node (lf 117108525703317) (lf 878307490923020316) (lf 17181229094) (lf 117108525703317)) (node (lf 93696104730989123407855654) (lf 7379472334386467536924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 62127843418185) (lf 7379517383576880857140) (lf 62127843418185) (lf 62127843418185)) (node (lf 139104664576213) (lf 1108016360619688046) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 85837127663780156267462668) (lf 1008900880973979692) (lf 1153052359779008582) (lf 85837127663780156267462668)) (node (lf 499739) (lf 810742494416699422) (lf 499739) (lf 499739)) (node (lf 761931) (lf 9298113881832055013440) (lf 761931) (lf 761931)) (node (lf 17249042624) (lf 1153035862943596552) (lf 17249042624) (lf 17249042624)))) (node (node (node (lf 1543577607) (lf 3227973) (lf 17181032462) (lf 1543577607)) (node (lf 11342766217) (lf 138551552344176) (lf 11342766217) (lf 11342766217)) (node (lf 97926681079912863791333380) (lf 7527082322370501181480) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241477) (lf 1130494775464869902) (lf 15638241477) (lf 15638241477))) (node (node (lf 1171471) (lf 3424633) (lf 8707610890496253411364) (lf 1171471)) (node (lf 12953444521) (lf 7896071238244798824472) (lf 12953444521) (lf 12953444521)) (node (lf 59928551710733) (lf 7822338316140471222316) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127590573) (lf 140754334187576) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 30238650343447) (lf 94562496643102) (lf 8560226100085774745656) (lf 30238650343447)) (node (lf 135801968320663) (lf 7822230220953321111580) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167571) (lf 7822338320538517733428) (lf 5839167571) (lf 5839167571)) (node (lf 7986896951) (lf 8559928836122088685576) (lf 7986896951) (lf 7986896951))) (node (node (lf 794655) (lf 963869282075697204) (lf 1153056758496673872) (lf 794655)) (node (lf 1466523) (lf 963865983540641822) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 1008916275210747976) (lf 2056395) (lf 2056395)) (node (lf 3211529) (lf 6789041407241773760524) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3490127) (lf 8560036929110215540756) (lf 13356032135)) (node (lf 3154485291) (lf 783709901133430808) (lf 3154485291) (lf 3154485291)) (node (lf 5839069255) (lf 7527172394363048755240) (lf 5839069255) (lf 5839069255)) (node (lf 6912794663) (lf 1130511268542185492) (lf 6912794663) (lf 6912794663))) (node (node (lf 5435940873) (lf 3441023) (lf 127554355527716) (lf 5435940873)) (node (lf 31339638464533) (lf 963853890657894424) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323589) (lf 7379508373079091216430) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040935654) (lf 1130537660177088582) (lf 16040935654) (lf 16040935654))) (node (node (lf 963853893275631750) (lf 112163272884254) (lf 1153055657374416952) (lf 963853893275631750)) (node (lf 3825655849) (lf 9298023790048298139676) (lf 3825655849) (lf 3825655849)) (node (lf 12544308438262509764628) (lf 7822284278442500816950) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7852597305) (lf 6789140484234552836104) (lf 7852597305) (lf 7852597305))) (node (node (lf 1466531) (lf 918841539252813888) (lf 1153055660595642472) (lf 1466531)) (node (lf 8389107741) (lf 954863182198259742) (lf 8389107741) (lf 8389107741)) (node (lf 16980386013) (lf 1008922872280514644) (lf 16980386013) (lf 16980386013)) (node (lf 3359007) (lf 8560172032700990390284) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3506477) (lf 82472901722126) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 1135017070347386952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 516127) (lf 1008918473160097822) (lf 516127) (lf 516127)) (node (lf 106994141370981130044981282) (lf 1044920334828765192) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900812294652502148) (lf 3375457) (lf 1153055654958497812) (lf 900812294652502148)) (node (lf 15906218155) (lf 7084324427007554584600) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874249) (lf 7379481350381815316524) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 1071946881670430756) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 46732801187861) (lf 107212585173016) (lf 9076626837863919976486) (lf 46732801187861)) (node (lf 134702322458773) (lf 6715371533333206204444) (lf 134702322458773) (lf 134702322458773)) (node (lf 1504262754050555918) (lf 918829989012013102) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16309182643) (lf 2097307) (lf 16309182643) (lf 16309182643))) (node (node (lf 84122707067016) (lf 1008898681950724136) (lf 8707800060372300988486) (lf 84122707067016)) (node (lf 106115288703129) (lf 783718697226534942) (lf 106115288703129) (lf 106115288703129)) (node (lf 118211661586583) (lf 7896107289032050409536) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445872513900345131196) (lf 9076626821371245559816) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 10000343173) (lf 3359035) (lf 8781532962685419290638) (lf 10000343173)) (node (lf 31338833174537) (lf 1135023667417153620) (lf 31338833174537) (lf 31338833174537)) (node (lf 581699) (lf 7822194198753371848744) (lf 581699) (lf 581699)) (node (lf 1876069) (lf 16845471756) (lf 1876069) (lf 1876069))) (node (node (lf 95118293049483) (lf 3342701) (lf 9076734915458884042774) (lf 95118293049483)) (node (lf 11745452199) (lf 7084360455804573614104) (lf 11745452199) (lf 11745452199)) (node (lf 1044945627757707400) (lf 8264961094718503436332) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68726792478765) (lf 1130534359494672422) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 99516339626117) (lf 963856087936163868) (lf 1153049059096592422) (lf 99516339626117)) (node (lf 135802102669491) (lf 8264916049926136627228) (lf 135802102669491) (lf 135802102669491)) (node (lf 7583965261) (lf 7379562419573154644020) (lf 7583965261) (lf 7583965261)) (node (lf 139104664461493) (lf 1130538762775740532) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 990895282651873428) (lf 1135001675037114412) (lf 129756331606096) (lf 990895282651873428)) (node (lf 417835) (lf 918828887084204062) (lf 417835) (lf 417835)) (node (lf 1827037) (lf 1008911877164236864) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 134149546344456) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 9076842997451894620174) (lf 2617368583)) (node (lf 12416524453) (lf 6420169582758764707864) (lf 12416524453) (lf 12416524453)) (node (lf 125907840344261) (lf 9297969753449839362088) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 1130517865209397262) (lf 15906676901) (lf 15906676901))) (node (node (lf 385039) (lf 3187075) (lf 8560118002699601379364) (lf 385039)) (node (lf 12886327464) (lf 7527172385566955733016) (lf 12886327464) (lf 12886327464)) (node (lf 59928551661581) (lf 7896161321232462676012) (lf 59928551661581) (lf 59928551661581)) (node (lf 1067481769849749676) (lf 16845930564) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 47830836371463) (lf 98966985670686) (lf 130854232637496) (lf 47830836371463)) (node (lf 9076626847213796245654) (lf 7084369465202851627036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16309215443) (lf 7896161325630509187124) (lf 16309215443) (lf 16309215443)) (node (lf 7986896951) (lf 6789068426640514777096) (lf 7986896951) (lf 7986896951))) (node (node (lf 532509) (lf 98963563241524) (lf 135255500439656) (lf 532509)) (node (lf 2056347) (lf 819754091852234782) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 8265096220299510841420) (lf 6510321749) (lf 6510321749)) (node (lf 3408145) (lf 6789068428839538032652) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2751668233) (lf 3424597) (lf 1153022669609173012) (lf 2751668233)) (node (lf 11611234443) (lf 900803493189894168) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044231) (lf 900812291967615016) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257831) (lf 1130533258775068692) (lf 15638257831) (lf 15638257831))) (node (node (lf 663565) (lf 702645109250031640) (lf 17181212708) (lf 663565)) (node (lf 93091568025198314593337380) (lf 1134990677303492632) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121509793800333) (lf 7379517380278345973806) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040902830) (lf 16846028880) (lf 16040902830) (lf 16040902830))) (node (node (lf 1253401) (lf 117653516083230) (lf 1153030369411907652) (lf 1253401)) (node (lf 4362543157) (lf 900805694897848348) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206597) (lf 7822320307239519846454) (lf 134705007206597) (lf 134705007206597)) (node (lf 206716105719864) (lf 9002749773083725561864) (lf 206716105719864) (lf 206716105719864))) (node (node (lf 88255274378863047984037892) (lf 963875879145463872) (lf 1153056760509939822) (lf 88255274378863047984037892)) (node (lf 16980123837) (lf 1135007169977434142) (lf 16980123837) (lf 16980123837)) (node (lf 14832803997) (lf 9298167937122211463254) (lf 14832803997) (lf 14832803997)) (node (lf 3522847) (lf 8707800028486463782924) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597579) (lf 3457327) (lf 8560027918612425900046) (lf 1597579)) (node (lf 100616656707719) (lf 1008918473160097859) (lf 100616656707719) (lf 100616656707719)) (node (lf 105565935550638) (lf 1008922871206674462) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876163) (lf 1130534357481406472) (lf 1876163) (lf 1876163))) (node (node (lf 11476770955) (lf 3490145) (lf 6789149499130388987926) (lf 11476770955)) (node (lf 15906218149) (lf 8264916047727113371672) (lf 15906218149) (lf 15906218149)) (node (lf 128106595147973) (lf 783720900679024684) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 1130504672680280102) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 86321931657363) (lf 107212852936732) (lf 7674737338654227218470) (lf 86321931657363)) (node (lf 9002839869819446395028) (lf 7895963154052764991516) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7583965261) (lf 9298113871936450363438) (lf 7583965261) (lf 7583965261)) (node (lf 7852679253) (lf 1130534363923857512) (lf 7852679253) (lf 7852679253))) (node (node (lf 101165338624136) (lf 1135014319756378152) (lf 134153707094086) (lf 101165338624136)) (node (lf 864792845495992488) (lf 900812289282998302) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 135804116066455) (lf 7822338327135587500096) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986864191) (lf 8707745983091911983112) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 11074117765) (lf 3522875) (lf 8781587005880947834894) (lf 11074117765)) (node (lf 57728185999397) (lf 123156241973344) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630403) (lf 9297933724652820332584) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1071941932861472780) (lf 7852630117) (lf 7852630117))) (node (node (lf 112710479093893) (lf 3441009) (lf 130851950936086) (lf 112710479093893)) (node (lf 11745419407) (lf 810731503327019032) (lf 11745419407) (lf 11745419407)) (node (lf 630859) (lf 7896071249239915102252) (lf 630859) (lf 630859)) (node (lf 68726792233005) (lf 1130512370469748792) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 6641530511650192507012) (lf 89620667564060) (lf 7305793459875714990136) (lf 6641530511650192507012)) (node (lf 101717107859607) (lf 7895990175650529263644) (lf 101717107859607) (lf 101717107859607)) (node (lf 7584096337) (lf 8265006135112823734324) (lf 7584096337) (lf 7584096337)) (node (lf 1135041812513980596) (lf 6789032397843495747592) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 4228112399) (lf 1008901980485607470) (lf 17181573200) (lf 4228112399)) (node (lf 1548467) (lf 94565516541982) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 8265060189303468556360) (lf 1810587) (lf 1810587)) (node (lf 3293443) (lf 8781695088973470040072) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10134560903) (lf 3391821) (lf 9076870019049658892302) (lf 10134560903)) (node (lf 128105521160357) (lf 7379400274593406222360) (lf 128105521160357) (lf 128105521160357)) (node (lf 125908377247941) (lf 7822239234749645635624) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 1130531059349127182) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95667109314694) (lf 3416479) (lf 9076626836764408348708) (lf 95667109314694)) (node (lf 12282405043) (lf 9298059816646293913624) (lf 12282405043) (lf 12282405043)) (node (lf 100344827939109294114947084) (lf 8265105209906579554348) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 1130537660042870852) (lf 1957999) (lf 1957999))) (node (node (lf 100615582834835) (lf 105564055535646) (lf 8707908139066776682552) (lf 100615582834835)) (node (lf 35737953558581) (lf 8264961085922410414108) (lf 35737953558581) (lf 35737953558581)) (node (lf 46734814781461) (lf 8265105214304626065460) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805928259798) (lf 9002677715489687502856) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 794649) (lf 100066497790006) (lf 17181802604) (lf 794649)) (node (lf 4362575917) (lf 954862082686615582) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 963882477960216652) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 6789140486433576091660) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 114359142055956) (lf 79791760605869319544422404)) (node (lf 15771984011) (lf 1008889885857398808) (lf 15771984011) (lf 15771984011)) (node (lf 8486466154191170060422) (lf 8265060171711282511912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 16845553686) (lf 16577781959) (lf 16577781959))) (node (node (lf 10134659219) (lf 783715955561054232) (lf 9076843009546522525732) (lf 10134659219)) (node (lf 101716973740197) (lf 810733698323562524) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707800064226900869260) (lf 7379562416274619760686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856913489) (lf 1130534362313244752) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677910025) (lf 10939662366) (lf 127556503011396) (lf 1677910025)) (node (lf 35737953443865) (lf 8265060165114212745244) (lf 35737953443865) (lf 35737953443865)) (node (lf 990909030104334484) (lf 8265060179407863906358) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2056427) (lf 91268592222216) (lf 2056427) (lf 2056427))) (node (node (lf 125906229436549) (lf 105564055928896) (lf 125906229436549) (lf 125906229436549)) (node (lf 12684992669) (lf 963875879145439262) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1130481580922486792) (lf 15101321431) (lf 15101321431)) (node (lf 3260709) (lf 134149814779916) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p37810 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ac43447df91721f7a459c8c9116548e6386873ca40337ec3688ce4905717b427e47c98f9220aa8ffc77b0f35213646c884c94271a0c1154a0f91662324427487f91d621fa3e2c7c510d922c646f88109147483444c48879142221a40fc7c311051c260d287088fd317ec3e5c3f503711ede2fd91fe8e47209c46887e88e1317f4451468b909a236445644c1835203721f0c5410a320f8426587230bda13043d580e309821edc26586e9082a035c3d388e911e21f2c3e288bb11b6207c43687050e060acc28b85150d1e1a2434583ad04e616bc38487870ede10c48ab47b79a221edc3739203192e47fc59e843105a23104351868f253648e48b044c18f5e038c26584c09147100c0dc44c18f6e1304205841519fd1ede06b80d51791130637387a711d21f2c45d87030e0a1a2c344868f11e21f14436881f0f02145c28a84c10e12492c67f4709886e0ad415981e500b609bc36288b10f6e200c42988a3042e11c430b83250ea61624384876323c11c8e68780d7082a1bb43d388e911e21f2c3e288db103e21b428b85150b5e130439192491b351c8e5098a0f0f56374c15a82b30cde0eb413787870f121c8c38e86c30c2e480445847d58e4e0fa43c343e18a82181c2f687d50f564a0c1f08b77034a47fc1fa927b0372139c6658b7707ea47ec0d28dd314220b3c2188c7724de352c100837b0e4e07cc86e8e890ba615d43878740a4df31dc5bb91fb025a2b7404b838500ee3e321f0c5ed0a820f843ea87ab250649bc1f882cf08620b3435182eb0a321b9c955817724a2105c3d388e90f9622ec382868f249a2c6a955c6e70a324aac16f92ad0d1e4a6c3a483530582474a956ca8d03922e7a955c6e70a324ab458d8c7918b630cc54681a524f606e435d920306e24aaa956c5190d1e4a6c8a98753070a2b0a937c5410faa1eac28c92ad059e0b34937837b1a9a3294373920301aa2f6a956c5410faa1eac28c82cf08620b3435191530d1e49ba955c09709e603b47c852a981aa480a953c6a90da94a963a9929aa4df31e46198c4d0dce1c9c1f486bb24de1e12951d28d0e054a8641388d111c14a7e33c92990ec14a76339869a8d4b18643b046a38d461864352529b8d1e4a42941c7d50f56150494152998c4a18ac37752978c32186c37752958cf21d82949c8e90d1e1f2c45d87048f83237435d87c1117a1c1a948c6e7246a4a3e382928d91d223ac45d528b8dce4a22942c7cb11d21e9a941d283038a303a941c5190dce4a1494482cd25054a2693086bb11c64a1e38188c18f8a2302942c1c5182149861f59260a50707145da526f91b623743e587c111d222f43d38705082e1a3c5cf52658f4a496690388daa4a723b490689e8a46b1b9c3d049e987ce49ba3eac5410c0e17b43d787d503ae494a4f2c6e724691f563bd851924b227944f48d9b16c6499437381a5080606e48fd927b0156139c05c84f30ba61e7438785750206156c0118bf90392105c56587a7025a059447488f10e861f2c3e286190fa94966924925923fe07740e68bb524a24a06373840b07be0ddc91ad2350f4d49fe1ad927d879a0b2293dc0bf037149e60f681ef07b149de26285d2a4eb1dec20086d10f3949ce3478704a4e30174049800b01b949be2f487270f0d1f9e46f87e6a4ab4954211526d908a209646f8824a4d7110422185d2a4d30b7417c52678a9e15a2932c0d517f1483e9078706a4af1aec92b52638d760a3a930c5e924bf1aec3c4525d85be496e13a83f907b149660e68b04a4af0ddc39384230f0a49569068844a4a707145fc520387da1aec38188bb117a1f2c3e0886911ba480a928cb0514ee2f6c927c3fb249b04b48fd524b839a2f22924c1cd181d491e3e5887f0b2549160dc81b507f60512921c2dd066149061c9819ca47f17a43c3523d826a067a91dc64d0d3548e62f483ef0eda1dac382920f0f0d48de32c84688def1fe437ac8d71005038e37a86230ded0386070801301c50f861e583c9077a150430385ed0a3210a41f081c9038a073456589e516c627a40db80d5037247ec05584e7017202fc279811f025a174c0118d9b13d210141e583bd0f5e1b9c3ce87a70e1e1d0c47488f10ab618643e587c502ca1f563ea88bb10da03ec382851700e61a3c236819d18d216a41c9876087c317b42a08429080a0ef41f0841d17f2303c5e481d703ba1bac5828a770f4e47fc8fd812d11d22ed45ed87cb07be0ddc421842287c315041f08c0ea46b23d421188478f92211a1f0c54107c22faa410c7c910410f862a0842907c210145fc836b0846210c3e588e9246148ce37487530f4548c637387530f4148763db88a30c2d0f862f68541243a2c141f08bf8a45f230c478521d877a48741ef8bf8a43b47fc65d81dd07ba4872916c393010248ae0b1819ca4531e9c913c2b3244b23c4911c8c3103d488637387a6a43f1bac3d3521da3fe47ec54c812d1949486e20d87aea4331bac1378703242f0acc45d881b91d6206a90ac0ff0045484e2a88580a4231c0c3c4920f917a483646f88dca417017406e47ef91d61fba904c8f30feb22843fa520791d623a2902c8e911e21f2c3e288db10da480e3c485af0a29480646b88a2a3ff069406087eb87fe06e23e3c7c70fd547f6315861b080617f48fd81b70f3a04b43a141b7834a04bc0db51fb834a06da8fcc08d033d) (ReplayFast.packedGroup 6 0x2a9c05180cd09f21bfe52c80f10dfe414c37e90508dff1c0482340a3814603dc37f44e18be217b49b680cd0cb213849c58fcf01e23f92270c0e901ee4e1c81e43278f3612b4255808b011a01cc13184e1064d07de84d90152166428485681e30c7a07dc02d86951156235c40180d704291f7642f88df10d51f5e97280f125be479482b44e195a20b3c9a7844514b64e3c05593910a5613840e780d326fe2b9407d86bd0fba1374424886689c34e4453c8a7f14da176435e87d709c14e460e481df182e4dfc29b86bd09ba1f5e42f88df0fae035c07d538fa71a07240ef8bd0a71b2abc9c4c1cf14dd486606b86eb207d296e9a784f901c614ac52cd1b9236a1bec8db43278c2a06949c440a39fe646d477b914d224a43b4074903b01be006c05183d9064e41fc9be9386864f06b40c382ef14b2295c52a82df050e296c1939218a6fb0c2409f4811a6fa204237fcff90e021bfc7fd8ffd0caa4a9a9c5cfff0ede3fe29c4c1b90bf64dbc88f80f71ff23f9c07b876f1ffd447e9c391b483ef1994333911e8057078c015828703ed4e1e8dd876f22994e163869294a70703fc0a25381813a036a3b3c09d018d1d8e3b186250ecd4dfe54f81c917791e6e168879aa6fb237c4765361a6c22bcc0ec8a66a6c3074c0ef8b8ea6bf049c9b1534fa5624c0657981cf15014ac60e481df185508b6340822c954f4c040e98a67038a2a023cdc08d0f360ffc9ab479b89564d7c3cd843d010a022c046937d0b6e17142e3935703724d443db936f26c24ac493c934f154d4ac60458085011a12ac3cd935f26fa16dc9ab85c703724d843db936f26a217141e28aa785960a8c131879d06364dfc55381c917b22fec6028bc72562300a553ca7515a62b3455386e90a6e034c81f537f83ba07345418a6f150229e41f19378a6fb18342f89356a6f71ba498253798dd24dde29b9304a6eb037c13b809d054d4d7e0468ad0a563148437683e926091e6e255843d010a022c046935f0c5e186c16893750f3606943db83ff08d617dc0dc91fb016e4ac29bac43d26da18349ab85c70f6e0ffc3f580b723f64ac4235536d887a17ac2f6846aa6c302dc9b04615a5fe4db2309c6150b6e184a9afc2d126bd4dce47a883f8776212441f537191de20be468882ea6df10f432c846b0bee15ec8fd536da6d629940e28a7ea6d707240e98b0ca6c3197421e87b708d64d849b1c5f723f54d7e21e8085011602349af9357034a1edc1ff91fb037202dc16593630046049c23593698c321bc29b1c6290de14d8621e865d25ba049c2354ad1a6c22b440f081cf14e92b469b08a7f039a2b429b0c1c903be0774600535f887a022c046935f26c211ac30c9362a6cf1d843af834f0b454d961a185a2a6c70b2c37853618f6e17b43cd535f8bee17ac3cd535d834a06e29adc41b0de11e6e3cd935983c2077c0ec8a5ca6af4d5c0ee81cd03ae29429abd35714ba071453a53578392074c5815355813a03129a9c1a9034a03129a8c09d01b94d3e05b91fb0202008a9a6c1ed04ee008a9a5c6710ddd4d261958216a68f005c31a5345858219f437951e5a3ca1dbc8ad53438cf61bba9a0c43700b611c2161c2c301c54cfe16f83d8a67b1dac8a9533b808a050299cc1eb0cfa18d299bc6f5115523a647488eb10e54cd600a801b01b94cce3928e7aa6631594997c8e110ef234443b4b85970a0714610532d8e2e0f62995c6350efa1c4c2e95329971e071461553278ce21a72467c8e10eea1f0e3e188cea64b176c3c1444f886a113a429c8d710a54c8e0f181f6a643017c0485065830a05fc0c59064a63f0fa43c2531d8ce21a6a98bc77d262d4c6e21a863b0922113a98cc29707b14c5e38785d2a62b0bbc31e802f03f14c4e39c8798a62303fc0a0530f897e176426d40c98192002c066530d8be6115427e530b8e6a1cbc31a53098ea21e82983c3ed0d7e1e2226ec4dd0b5e1382982c5e50d724842981c81f0fe54c0653381c9161d4bfe0ef81d9039e29423cdc79b14ca075c568479b83a607745b5425d8bf21e6a0a4c77b0f321e6c38686530c69050e0a1800d0291025e0f480390cb60c3c12e8206812b025c00480948f9f011423247bb8f9e1ee600387bb0f714bf605084e7018d12060368480a5f7481c44b4481887e167c33f8480a5f3193c23152f783d6093419f822aa5eb128c35152f38ae215dc2e952f183d619dc1288228858b028c16280daa5df193434e52ed85ce0f62975c43f094619d423f52e9a2521db489652e785be0d4a972d14d236a1db48de52e385060b52970d04d25bf41143b6902a906b22e441a52dd887a07a40238022a5b715442e952d98caa13d423552d789de151296ace651cc6174a969c65d008e119a428c89510a11fee46c87faa5a30d7c54352cf89464b3633a92c6a59704041ec40a9835202a215ec2bd056e0f62964c0a501b911ee21f847aa58f10fc23e52c1887e4b02962c3070cb61c443a2522f803605b2436d22f10d94b0e35486eea5831a0c23e52bf8d0208aa95ec1eb04594aee082816ca57303fc0b652b78a8218323f5c5f10fd54ad61ff81b6a56704e4958c12700454abe091813300454ab6315873e836f17dc0db52ab8be615fa941c67f24df10fc240524b887e1a0c24047e9834a1fa2924c1eb0d0608b2464c5ed0a8213f23e9c8c90fa51f2e0d287ca90d3)) (q (ReplayFast.packedGroup 6 0x223c2da488d912216d2445c88b0b6920f644985b4907722342da43bb907a0eea41cc83b07751ef641c83ba800f1ef400347b58f6a001a3dfc7bf000d517631586d4a81b0694a06545b8cf611e29e9c05b27a50c8e21f8322a72f07a49cb402b8c8600aa12ec77b04b94c5611f93148f9f10f43e752d9887a4b6297cc43d25f14bde03592f6858b019c16247eb834a1faa085c1a702151c663be8718850307b4140422983d608a2113c1eb044d132622084c8836706940d941b5834a06d20ddc1a5037508260f48208840f07a4103420383d2080a102c1e9040908960f5822488cb10f4232446b887a11aa358c77f0d611e663bd87988f2f1dec3cb47958ef61e5223fc43f08fd0ba60f782e88ab7110c2ad420183d208023cec77b0f3948fe1f7923e88cf10f42334463887a118a1a7c06b069d508e33f9422a7ff019c9ff524980de4922969c43d25a549d62fc9274a8b313c42335457879a0f1c1a95455857e037aa29c5510b4151461278092a89f0c241ec544d84c6023aa25c06324dd512633d92c6a88f018c960544580c2093c04753f98caa4fe2a21c2d724b60b6292ec41d24b92106030825327cd202e420880aa883098c21883a6a81308e4a04543f8b721682a1ec4c50a010cce19983d8a8730174a1c543b8cf21d7a9e7c325279d4cde99b8694a873023c95fc00b01bd0d3e0f5834f257d50de0f583410d02089a115c1eb045608a419982bc8dbb17ec36e53e783d64f9aa1ac89910eb237c43a5317a62e174c083855aa49701bc92554338206174a9cad3c70ebd15e62bc9394a8630794155821488a310d4228421783ca085aa04c1e50cce5022a17c3fd07b150b633c9390845b01ac0f5834f04594f8632993e0942707ac50948838b6a220c468888e94270cfc50953e78d024f9aa15c6810ebd50a635585d2a84f1e3436953f78b364fdaa12c80b0c2e21044545423887e01b42cf847e9173016445c542184ce1a7a23ec43f00c611f2a0fc01b01c920de475883707754fa633a93e8a83b19cc350861d0ec10ae615c80e0a837099c04a541984ce1a8aa0bc32927a5505601b8090a8271c343b05411887e19d4253847ca81f07ac5094587806e023a2c1c5830b72161a234c43d08d150362fb81b4a81717242e185a0a8130ca410b53f9887a01049fc540786220e9a185c30b06020f62336c1e50cd9501635386c2a8070cdc19e82a082bb03f40ae540184ca1a8a9ffc2bf25e14ff6313862900454f369e68854a7f7006c00680c2a7f313e423344f789ee13ac2e953e98c9e4fa29fbc5950ba54fd60b3819ca6331e343d748d9868e0d341ec48a591b2229430b47938da61b5c3c99318a7e719cc34e53f183d608aa9f7c675093e193c350534983ca0144336c66d26914fb635486d6a7d7486c1ec53e9893e1a6a9f3c34104554f9633886f2a7c716a436953e18e1a1e3439e53df8b3a174a9eec27d07b14f6e0f2866d065a085a9ecc70d0ebd4f5e33b93d584a21a729e9c1e50cde085a9e8c26301294f3e2c4876285430a8414a83d8a79b225440453cb8b8613ea9e4c679252a4f1e31586f88b5318ac39e45a78b4e17042d453c580de4b029e1c5510b4948de21e92368fa301fc1acc8950fa10d5e1ab83c506b14f0602a81bd02b54c560f19314a77f1cf41718740a77307949dc53bd801a00240b653bb801205ba9dcc66700b2085a23cc43f08f122e60f280fd02fa0ca410b815d100e1f8e45c87e2864701a423e431f86460efc18f53b78bd64ed62ff860c942701bc50953b3825e17dc2c053b18a821d1a9d7c4a90c9e1a6a9d6d3ab1a860fb465153ab87c60f741ef8cb082e700d40478013018d05c60b9801502e14ea60f4803f04014e9e1bc836106e62b029d2c38507022ada9d1c0ff027d1d1e2f5860c8e831d1c30e87408dbb006c05c92448db31b7430d86d8a74315042f68504a73f179405893070d7e0a3c9cec8e3102b230c40a539b8e4e1cac6d75361836a03fc922479b8a56148457340a3811a12ac3cd80a326c2184c217935708064e1e3d78612a6c32b441fb83f5085e4d8240cc84910314d869b0938701e246fa9ccc26f05654e5e32e8208a72b15cc2e95387a70e074c0ef8b91166e4e4e373852b2405237613786e90566237446f881ca7231aa437852198a7e176c90c5387a70e076457a8a9f251714ac945538794ca2954534853f0dce480a9b7c09d01854d7e386873ea15b1c3432c873e95a717bc3d74a5b867a0cdc1ec432781623fda0dcd0ad15a6073454040a389560c9c3cd84a1095a0214045808d04c6096412780a326ae06942f881b923f618342ff93510fae296c16a52198d764842482d219120a073447c5219839207744af50ad8392077460150a1883a0d4252dca5b0cb215ec85087630e1a10743a1830906a1428697280f125c1426e319802294b7447c0788867900640aa3ebc0ff02dd028e309822f059e10a407080a28dff4e2c7f344e18c32033630d86f08147184c3d584e10c1a038c2e285c70bfe028c0dc80cd23f507de2959218819b033493c86ff03ee187430c86590ebe1f5a0fbc43d0906219c22a80b9004603fc080812506a21d1c3b181f725ca03c496f903290cf10f49b7846b26be05bc0fb886701e240aa433d387229d07de40180f103ee06040de8a80900741143b7904a819b195427c86dc8147) (q (ReplayFast.packedGroup 6 0x14ac3824ad7826a0c7246bc8d715ad56963a991c98d1e1dca7cac6e92545372e30e953c91af17c41f991fb025a54c409587b7036e0b44166829d11ae36f62a2861299df352c6e98dc90e5a31dc35187412a7647bc8b791070482064c7e648d78f5610c4351874119de372463b953b1a1e374c392916321ba034c120823520623e5446b911499df1eac3a08cef1a9b1d046a68dcb18f235161bd872b0d1e458a677c41719de034c37487a711da23c4906922305660eb46de87250e4e35126dec7850f0e1ae42f08dbc99df33bc620868f0e4e0dec8b14ad787e6072456e82cd155207140e7841314be2b6c3db95310be22b5c15186e923921eac3d38adf11da179435c920d2b49472656e8ad70a6e47fc56f86b90a8a4722ad2c7d50f062ae4392957d15b1568e47295a191221812acfc7532b3b55ccab1559b8bc21f52accc3110e81565e03692b8ab2b1ae4951d2a30f4d564e0e681dd14ed564660786b9180d563e20a84171791563633f84788b170364376851510d621c43e2883b0fee23c40e0858b0f51562e4368510ab1312fcac255878dda1e9a932c75124c931163768c44ab0b1e9c4368514ab0717843928786ab0312fc26f557f8e4a48faabec13b23f555ee3a991f6aaf31bb45a155778d7e2e4aabad2590f0d55ce3ba95718f8623baab7d2592ac555b641e88f2aad721dc2b255698be251eaab3c7590f495596903956388221d4c3d255618b8215f2aafc5ff0c1d5576a7684d8aab70f942ef80b32ab3045c0d755578bd6183aaaac4110ea649943ea4821904221c2aa9c88711e5554633f847caa9f2194472554d8cb6080aaa5c8e10f861de2aa4d045037a42eaaa3c4c90ba555162c0857d2a870114a0b5541835a41e2a9fc6530e7e54f631586d2aa7731dc1bd8d4aaa73010c1005537882e07043d2814b0e920d52a9ac7c50a2554ce3288202aa6317c43e5552f8be24d72a96c06d08f554ae20c8391086554a620e83330591549e0c687d6aa4b1944a91c039040951a62539468a62f16e42ba9316836300f40a381a50362174aa90d223056548560329214aa3f19bc10a542f8e861cf416f942eaa3b222c439856caa370404174541f80ca507c0ba54838ac6520aa8cc7c51119545e15480e0858f019c16355158c561d0aa89c2d10411544641b880f051d4f1e31293c6aa1f00fc102550d88520f62a85c2ef03e9542625194e8aa0f0aa416a54f58cba53d212fc04304bd541638882e8867f01ac19f93f0aa07010c32d8317040d540602084648b3b167493754ff8cba011c23554fd805201faa7dc1030ab553e6315861b0e85284e15f82d28493092450954f784ae0c3c10354f5808e11a2a79c2ab0a0953c632784a911bd51be022946e91bf010446f54ef89be53b6431888c84bf097c32894eb861a081a323c2f10c8d53a603692cca9cf1bd437682148c8f191c0fc54e589861ac2a71c2df06a953863418228a9bf0a4c1ec54dd80620bbc0fc54db80b20ca410b54d990ee16d2a6bc65b040d535616f841d06a9534e2db85a4a9a3186496354cf826a484aa66c1610215532e3288204a99317ac2bf94c78b8218329efc59727bd531632e8206a98700ec2558092a983197410254bf853a0812a5ec05f0322023aa5dc039040152e63fd81f8a96f018c2538092a823018ca0854b5857e0382a59c03b095a024aa58c12d07f64dae2fd91fa8a0b199c11d821489ff13fc2dd8504858f0b1c9b55479a8f24272a31d46328b152be1ec8299853252b6356949ca9570b7c18c54a98d0208a2a53c27d0c6952961f8831aa9471e3c3a054a18af611aaa4fc6230da5527604f8280a93717042bf5499a52e4c9aa4bc671292151d6a3a901ca92b17eca3d531b89a24c6aa49c2a905a55246325869ca91f10c416c540980b25022a46c035011d522e20d8432a91317ac2bf54878bda13eaa42c129021551660169458a90719142285481807651fe3278466a8fb19cc350545180c25142a3dc3f523f551e62c690f4a1bf1d4486f54778ce64f62a3ac0f121d951ce2e1860ca8e3093c030937ca8df15ec91b546d973e0dbc5f5546b80c611eaa34c0632679519e26280a89d1b3a2c74685d2a4ff107493f546586de0dec5eb54638d16517aa30d45f0c7600c4456884d08a1517e31d8694a79b4f349e9545989a64c6aa0bc65508cd4f5694b931ca73f4a64a1d53958be206d29bec2c126d719f41145367838a2dd29b0c68308fd4cf633a847e8f27194c3c95317a4d64c5a989c68126cd08ae126822aa61f06949b05245834a491293dc6792729498e1f6939ea3fb1dfc8fe48eb87da498a46fc43d28b1235e033945091a300d4a2648c38c964f52454c05b282d229e080937c91431da499e489f83be4daa44ac77b2625224e28e930e909317ec93d41fb83c607ea0fac1e303e907e60f181f8835f06840d74453886a114a0e0c1a3038108660f28218842307941084471886e11c210ac1e50429084e0f282129067212441947f790921fda3f6c8490fd920f6450883c9123228444f487b914221ea437c8a110dd2196450886490b7228442d47bf912a1efa42ac89510a9218e461886290b3230c42c47db91861f6a413c8d1104d2036468880c9077237c41d47bd91be1ef242fc8df10bd222e475888a905b23ac41647b591ae1ed230bc8a90c2d223e45386168b6b) (ReplayFast.packedGroup 6 0x303c35985f90f321ba43d388ed2c2e1ef405581a12c4957560ea959317f20fdc12e85f90f321c6c35982c52baa0b145da8bc90dda09bcac7959317f2582cb13843308322fac3a987a311da23c445892232bf603a41595627ab262fe41ae838f17d61d4cab987a2ac17303c5e486ed173e1a8c34780e323d957565fc8c0f07ee1e6438d8bb5083610cc1678b9f0d461a3caea88252c1629dc04a80771f89575645e95bf2ab7146430941d5ab26301c0ea8c0d2bfa2fe2605c2912c260bf20eac1d511321764aea41d5858a2ed4b13959317f2217c0ea87ab181a303c2ec86bd0a6656023f3c26f051d0756ac98bf907ee075435991ff0bde17f460681d91609075645887e7058a2ed4b13959317f20fdcafd8c0b0f3217bc2fe85f5181a2c1460481d52ab629dc1cb8bda98170b145da959317f20fdc45896272bf6209438d960b14ee302c2f785fd181a07545824c0b858a2ed4b13959317f20fdc60596171819589e05580b32c4b1c2458256178e362094458959317f20b145da95fb06ba582c53b81d5160a47ec08683112c0a2f6a605c71b104a22c43f383f70f56585c6058b050166179c0d795fb2c1629dc088811317b62254604560b86ba54ac1cb839b17d62f6c5cf82dd03e60bdaafdc4330836582c1474c0b87ee585c3d5871b10ea217c38491fb01560434afd8c090bbe15a42ef85b30a9e137c60585192c0d57ee8fd810d025e55f453b8bdb06fa5812ac9c2c52b26075c0bb81e1160a30342f8925106ee57eab11c6bf0bca1e2ab10c40323fd587e295961d8d76239ab0dc5e5260d57ee5da83df2bf5586620181b6ac2f1af4607561587be5814422842307660ec414782f92c27209c409560591622094b025611912215bc2688604ac1f4e74148560d87620be2b05c26f179158262a78592ac0f17fc3085605851e0edc17c55e18ca64fb2473c40b2bc1235e2118843240e571a162c2c52b260b1446b817711ce075c0f08b05181a17c492883dd06ba57ee20589e5181d25a63e488d492cb21dc2b448e791ae239c6088401058a303c0bb896912ca075c0f08b05181a4ad42f895db181249448fd83dd06ee1cac086840b0846210c42292071036209417c83b705b60b745f581632bbe2f2437482af0f46082c3a48356abbf088485055918e82479a473c8d702ee0b141f181d703c22c1460683ff0f6e4ad42f88c07181249448fd85e50e4a0ddc3ea810d11ce570c42383b1084513863a8840b0f490b1646b9591160a0b140ec8c0c858b235cac88b0517f20fcc1628c110f5617bc60791ff0d661b4460384e117d654ac0e98a7689c30b345e486e92b1e1d4c3d188f1118214dc38142c791961dda162c8d717f2303c1668bc90dd20b445cf9591160a074c53b878107e61a8c34795df086210a4afd8beb058a0b1cb0182df05ce2f6c393837b22c6138439f560386a20d4c0b3927a858f3c7c78e916122660dec1188bdb21f60b7ca6f42c591ae2fe416882cd173e2f2460786e90d461a3c21895fb17d610a4ac88b0503a629dc1f982c706f62f6c16f96031e3e3c7415083d9200e0b140749052ac074df4a38922a858f45841639471205a03b47c755fb864a08341b7910f2bae4582aefcbc9173e54ac5f5946d0ea608348b291f1286e44daac8c8d717f2577c53b95910be2077c606559191ae577c53b81df181a57ecac85601aaa6164aac8c2cd1792303c37483f30f6e301c29b958f2b2256e46085591981e564495155fb87e61edc60387ab1822303cac885e52bf61e0c3ea872517b657feabe8c08abf714dc47188c12b7e0b445cf55df8f6e301c1f9896912ca4ad460485df2bbe2f6cafd8c110e1217f405e80b723f6043408f80232bfa303429a8c0f0a961cac302889910ea15a42a78c0b02ca56f45cf86a30d1e46d2afec7ab1b7957ee3db8c07256a30242ef896512d2577c5ed872d07d21e1c47188c105a22e7c60795910a6e56faaefc3f3072e04b40cf81b3033200d405b805f0126008c0fe82e10631575629a860491af072446b81cd15963664aea83ff0be247ec08687b71b264ad46ca85df082e577cae78d972bf3153cafbc7510ad223a43d255f5882e571aaf9c8db240e57c620b9220abdf0b7c18e55ed8f8a1452af5c65508d157a641e88e4abcf1f2443e525587c649543c355e585ba578e39695c2a49b17c492655e18dce4a8a9b8d54f09b10cc63ac833126e21e92aefd2b523f63654096872b1a6d576e2f895daabbb1a3cae855db8fd647ec01e80b7023e008a6ccc1cf1b31570e1f495c28fe7103c0ac875503820cc441787f2abb3196423355d78cfa089aaeac1c516c5574e2f891faaba31d4c3d295710ee5573e2ff95cd8a8a1832ae5c87b11a557262aa810a8fdb1fb443e55c78ea21e92ae2c657040d570e17c88272b8323843c355bf8d1e1c1aadec39b01020672addd20f0f054d9e0e79366ab731c242fe95b3854647faacac12d06392dd629b959491af0b34ad988d716e956de0fe831a96eb0b4420b81c5039e2dd463a8d0d0f6e1a3c3748dbf0f4e14dc94755b58aa2168aad9c8d72b610cbe106832eab63073c6e755af85ba1d4c106832f105e2c6e477956291af235c58d8b3d838a2dda58dc41724422cf43748b1a967b0b340e28b3cab5b07145bc55ab897e1452ad4d4730a012c6e47888c105a2071458d95a78d1e)))) (q (q (ReplayFast.packedGroup 6 0x10249d58b2f16ee2d2c92b8b7899670b745acc0d50fe52cf60e281cd16c50eee0888b5907760fd459e43bb822207141dd8b5916ed325e06986ed19652b7e16e87f2905b20b441148298bde2b7a3f7c6ed244e1ea21ddc2c502221fbc5ac95b1077606dc2f8953123f604ac0968201105210c46638cee905317c48fd812d025608040869531015606dc6658c772a7637246a583e50e5607cc93490dd10521d0440a8d1115bd20e634082268777332c1dd8838942309bc9314839ab62352c1f881c5249a2dda1ddd5b10776105c3d58dd3142228541f2839b034610a421782cf1a1e07141378b771572498c0d281b70be254c46bc8dc11b9247ec42480b92b36047c01188db02c6087c41b82db06a10eeead883e503460b3c68781c501a6104c1378b7707ea06dc2f895312a5637248fd80ab1af2043416e9511106e0eec41c86b310461fd49118b7303820ab46e983290e5a0be25b8c55902152d663f78111058a2d649b383f516e2073c6648dd10bfa1c248fd812d192e0b3c6868ca5882609bc06986e91949325e6a48cc92752325a697c41b05a534463598290992f31d40f986a306f61a3c64b910099ef07cc1bd868f192f10c486b4b71a6ce0fd40db81cf1992371c35d83ed2b06238c40a88c116e2343413787e724c602ac3f48dbe96e314acadf82cf18e92d6608887ef058a325c5ac8cf716e1342e01b809299ef0b1408887ef192e0fb435d81111823105c06a852b18212dc66628b712b5933161fb87ab2a552dc61c883f5036e17c48fd952b025a1eac5b882cf0d4635325b8c4171a22548413786e901a6489a5acc111058a1fbc64b8b71038a2d641fa81b70be254c48fd8d77015604b46978cc5198e35ea666c0d30fce0acc40d880e998f1eac5b98c7315b933161f286bb0bc21e24471881505221f9c0f98cf7059e316a5b8c6e716e131ce279861296e30b1408887ef192e331406a8b7096e70fdc8ff4b71838a2dc4476951496e348345b985ff18e617542f885ed0bde2de49838b7098e7105c307860d0f561464a8a92a311e21aec4608dc296e748344128bb51a162dcc1fa81b70be247ec6e2810d025a351c1f282dd18e61eacac18dcc98e70f9420d8433059e0d7463981f305e9331608882c50fde325c13780d31967105c652c2b3244623c4a8a4c97838a2cbc1fa81b70be247ec662812d194a105c666952b2b2632cc20d8c9701a61ba45da955f198d2ed620b8759176933363d58ccd2be6566aac9d52b086632cc1ae839b18661cacaee558f87e20e5c219556591e257c28f6c68f23d954de3938774a0a343140de905092cb25944705521a6c63442a8ac4170f4d370e28c83e10e061af46e1548b92d21de29b1c413243d49a61f281f306f60bf2902c85f10ea137c2d9856898231b9c9029220981f04b40d94c098d7214cc9514bf98cae08125f5c0d910430acc410851495bb1eac3cc91ff14bf194ca8a86d68fdf04441628add14be07243f74adf8f5647fa56dc5e50f112b66458828e95731d4c16e93730f492a6608187130ab51fbe3f781cf15b51fbe54c83f50be254c43f78adf0f5647fc3098aa989e615123f7d53101560fd42f883ed0d762ae447188150fce1fbc5544ac38e2a546a55cc7852b061c9c56c957d15711fbe20d86bb07da236c47187ef240e2054460956305222b0c1678a8d03e656fc55c80f107120b7ca9b4a5f94be04425e4c7752ae21e925dac1590f522e7e90481c095bb2b740e4811096370f9416e836103e60bd4b098290960b195c1014a5f8392071452f41118222303a17bc2f72aca208a0eac5eb2abd04461628bb503aa3044ac98bf917920d740888bdb07120e545f58b9f0ea61a3c58d87c30eed29de218955e82230d7435d83ed0e4e1e1447088e3104e2054a368b9f07360e3c53b8beb24d204340888115160a30241fa9362a8db07cc1459251876e0bda603c3f508652f260ea8c1117922e7c1628bb50d760fb4ac98bf924a22f6c1f88c070f1249842ea85e12bfe2c12603d59317f20b145e48bb503aa30445cf925117b60fc41f688e111ca1f0c3e38c07160a17a40568c0d035e07c40868319063e0b7c38d8beb28da5692603c8e3102a236c903959317f20b145da81d51822301c475942d87664882928c6bb07da07cc6068b0524a2238c40a8291180f02ac05887e9180d4946393931e981b1aec1f69261015a583a5e4d59317f20b3c1628bb5179209bc0ea8c110d76563c37487a707d74a8c47880f12a410756ac98bf9058a2ed41fb81d507ca0fac5ed8b050bfa4944a458395059e2f240ef8c0d0f5647fc21986ed08322fac1b8875322da50b48b8548b858a2ed40ea83eb160a0f945ed85fd2b262fe41fb91fb29165754606548b87ee1eac3cc83112916582aaeac2c5176a07541f58b0507ca17f40ef925083ab564c5fc81d50bf257543d58c0d03be585c0ea959317f257543d58c0d03be29dc60785f907ee0b14b1382cf1792563c37481d90a7e1e9c58288f3036e224460496298bae1812b13c2eb181e0fdc5da8b9f0d460dec34781f30862435cb12c2032bf7196c32b879cabab564c5fc83f703aa575460681df14ee54ac5f585f92bf6585e0ec9250abf70754ac98bf907ee303c2fc87990e36104416e83652bf657445e4868f059e2e7aafdc2c5176a09bcaea8c0d03aa564c5fc83f704ba) (ReplayFast.packedGroup 6 0x2002726c64929b938e631d844e8cfb00fc74343c99e160f2433e4e0588621eba1e4ce051c720f2475582331d1d0f2672686df1c7208bc14f961300120f4c1e484c12bfd393611794971e1d38e63258677254138ae02196128d3f011cb09467d9e161a7c33e8e131e0e08ec755467d9e1619f41179613007e1a7cad28e259c4a384a33ec67d1c0b1a7c709467d8d3e380c7028e3900de3b9c0338e2b0a1e19f4a904e398d3e380c70281a51d1a38ac07380ef1c723be4725c2a309e60322702c2411d1d380e7028e031c2d38ae72e82411c9519f633e82c12721389607680f31c4938167028eaf04663a4a702c23b04823a0a701ce05046a380a34fc22f1c9a0444715869f03d60184a0692c128d939260b381988d3f19dc34f4e2b9c9a38ac117962d1c9239f43518e809c9b38ac117962d1c92171c2df8e511cfa3a04257860d1c9a08c48769617010613040788e4a9c9b16fc2e3860d1d4e585c04184c101e23932728c5c70b7e394421f84a52bda183404496169ca308bcb168e2b28e2018474688c31ca13a360d494549ca3394411f8e5d1dce143c78e4e518ba2171c2df85cd1d1a392c2878e969c5739240d48e2b24163942751c18d011d38ae72481a5035203a471580350546030a74ed49705913a1e32b82a5040924be0d2892e9d033a4c1188eae9cfb39f411f82391d0539f674382351d39392611785c70b9a589c0c88e491cfa07ac9f3940d0b4a230c740936128da0442740c1eb034e06940d4808902f6008c9f88391125f24bc4b181d7123d24be0e281cd125d230e33b88c29cfb589c0c8822f0b8e173473e8e810c96129c9b394689d03392473e843f27fa3a0249cc939038a25e2745c4a1012539f672484c11c92589c1178e7d0c961a8c044817b0d3939f6b13822f1cfa0224b098e81ac423a3a73ece49034e06a4088946d244e4b74b1094749c93589c0418111045e589c0c8808300ba01840318e490012064c2df85cd2a7651b474595eb012e1602724c5c70b9a168c1e483cf0c96525ca3e835b1c9239f47268ea30a1e3ad273ecee30b8e17442df85cd1cfa3cbc96a832d0b1a06f45f84e7d8a1e3962724ce491cfa143c740562d8072584ab15c64b0dad589e2e385bf2c4e06949ab56278862183cb0bc1a50c293a2eb1396172c5614247458ea2ac57397411a8e4cac4f171c2e885bf0b9a43b474685091c95588678382351d55585e75382351df13a2e77382351d15584e14f8bf8ac231254088560f8dee4c8ab05c489022157fe16482d2abef00d404955ed834e06a40f5806f0045577624f931cabab00d406255a5857e56929fec1a703524ff2a7bd4f7040e56c61868580ab5b18e411d8694ab4b06a403380e4ab2717a41f78788aa77489c031946ca9c301bca7055219d2e090478e53cf8dea214c9e993cf08e11a7e325869e917319bc45c546d9daa3c1c2438ee2a44f195401d84ab244d511e25786a2a7cb1aa49f2540d834e06a421e803b00454ff60f4803900454eae33b869ca6cf51f42d2419b82ce066a983c6e725a94ab695686d4a54308bc34e5263834e06940218140a4af1694937524d86821d8284dc1a7035218c484d522789de119a0bdc1a703524ff20aec32b1891013e027817b02b922562fa83fd11290eee0f083ba9ba70c3c1014dd18caa194c2be4dcd8e1200f467f4dc98aa215fa39bc5d92b011cc639887370c691fce13780d70fe5371e31286190e852b2e25d84b30cea49ba3f9c4150dda48a2148c65928de11a405f81ba851b0a441d6828c877707640e78b0282231fcc08842c5843e0d5a088c3bb058a04440e48aca9b8b1c9c8fa4d9988061e625cfc417173d0b161dd8111058a07346cc4dc38bfa588267fc5fd19fd36769df83189b3704b418f4d979eea43e411d90ce85fb4a8417e4d9591c2209c934487b8bb221ecb084cef8cb6082265dc5fd19dd303e097940c967b0fec60744098bb2568c98342c588120eec08882c5167a1fcc65d4d4d8a9e222a664c6bb182132ee65d8d111a6e0f9420b8cc91b3a1c9c6ca88db240e558c3d28d6b0e921d446a68d969b2b1e1435d8d9a999334442f8840319fe06dc0868cc9276a365c6ca854f0ea234dc395841701aa57dc3d28d9b0b5e23c429586e72bd936fe37391f699931c242018cc90a89364e10d83569af717c43074d798e920d4a6bbc165033935360b385a7033a511c1ab4d4b8d7a352628f88e69a8f1d44b04440982220eec2048b3d1a2317c49274cef825a33fa204c3bb02220b1467784089a1f1cac2ef95f899df07346774cff880647ea58dc0ab1635331e2018cc70e1133be69b85ef06ba2cf420191fb036e04ac6ca872b19de4ed46cb87511b3655ccaf84cef9b36100c3848cc91b2614642f784170e5647ec08680ab034a32ec1f2877b06ba1d9c06386bd013e4a8c7ca96050dbe33fc47695290f4a1d4c6b54cc987c2331e279825c88130d7420483930fe60eec1628cbb1a6e36746348d9b16f31c9c1f686bb0f0a23844718827102a51b23f9c1cd022110261dd8111058a07342048cbb1a6e35ac16e840f1b36367435d83ed0be20d740d1839f0e4e4c7c46d88e111c620dc41388c104da09bc17c938719fe043428c91fb0e060ef436f8b4b019e1fcc6cb8b778bfe2d8e3d7860e969709341644409881234dc6ce8d6b16c617a4aaa4409838e)) (q (ReplayFast.packedGroup 6 0x535ab90c4a50b455c7e295929aad231d4cb48571d82ea065a7f2cfe51f16039c814571b88164882743ce8706415c660048140ae2f0ff4b5f879cae2b0ff400887312e270c74021831aae23004c00480c6ae1f14acb80570d803e0044061570b99ca32dcb828c3aae130ff439c97078bea1e72b82c68f29015c0e01a9450a403480465b8c3b0d1e0dbca4057018ea64a42952c52b25494aae230813d25555bfe2f985030b921612b7ec6e70a561aec95156f987f65be2b7dd6dd00720c62b7cc12d2a1e2cf2b7bc68f2deb1c94a40554f89ba553cb0d56f38c4a1a7292fd25f1bc55bc60318092abff189c33c95ff00455bbe35f8de28b2716b42c956ed8d765bae20896b6add309ec05c9466adcf1544b72c45525555b8e32986d4adc320cc46a41ff83fe0c7a3b2c6810ec95b7e1f686bb11d64e743c256dd86325b0c10256db80ba4d42b6cc6570da95b5e3ac87a8a7bb1dfc9ee48c79032231ab5bc6e72d6d5b562a885f308aa15f2954c52b25515b4e325869d2da3188c36a55b98efa56e296dc5f325b55a8eb518d98ace70834b3956cf8e1a1a9439e56cdaaa6163ab65c6bd2d415b261058350ad8f1aec3748f26943b28745108022ac031d649cb854f02a65802a87d6c32a1e0c62b62d20d2b055b0e18c865b0639208620a80d70dda148425f8820ad83217c43a84db0b6615923c5c3ed051e4e743c55641a68e5902b5fc31b0cae58daa38d471078a563ab5ec71b0f095aee01b8140ad731ba420a96b78a564a8ab5ac657254d530613784150dd248a4374826f2982481c90f54c18d76203c45d94c0a50b105494256b3a40e561e20a9586ad63017404756ad8dd21054b5656af882a1ba415956ad8566488c478921ead5717cc27d54c191d603ac381534787da4d1c9ce94c0ad5319fc3b04f818eaa153c0ac85929ef71a043b047bb8f7601fa7b6cf7b1eda08fc7c056a78b6e15fab52c5cb0b7a15fa7a5c0f51e955a8e1888cfead4314dc7ca56698d0e09aaa46d48d006a59a2b4fc5fd19fe0c443ce569d8a425622b4dc5fd0e120a8c3ce5699815216ec3ce5697853a0c62b4ac1632bbd48ce20692329fd702bc7f55693878a10cab3ac6732cea1d828b8c75322e15a463a88d88ad1f0b7c1a8568d87f204dc05e81b2ad17023ca46803703655a269039396ad0f1cf418d568580be05b2b35c03501213e1eb358f86ad0722cc3614f499e923d2c11f8f4e9c473b3c79282431c454afe02e92bf01255a0629e967f8d1a1c12b3ed3bd00be023ab3dc55b0ba559e63fa88f31e5d59de20a95c6aceb187434e56738dda1e8c4789223249159c68ae90c303063eeab37c061295159b603093f0acd3004c06252498dda59a241cc8392492089403585a6acd73de411a8fc4acd3035c15a565bacb6363ab33c3e30f0d59963748702acc717443585661826a0c7ab2fc38d1c911b8e29b8ddc84e709cc37182b2acbb0f1c153565b9926083469456598b72168ab2bd56318c5595602e8065032d594e3468706aca309ec1ec411d82ca046e23a85a680030474000811aac9f16e42e48502ac9b0f1418c42798efe09e41ec564b80ba024ab24c6bb04de0a2ab10d6211a4d588e0609622ac8f067cb22c19900be024ab21c07b0d260912b20d4b11b4508a60358228ac7f1cf418e4a0f941e1b0a092c125026e008ab13c0af2c4d549e2f99526ac7b158ca30562181a630aa92fcadb19a2497cb10563b879a0f041e994a6ac730f341e0831aac6f0c6c18e8043040958d651f8a430c6958ce35d8cd0ac6314acadf4daba3ca36aab17c5e50d7e02c4b0d962d91c6589e4319520ac4717ec0dd56219bae586c66c42818986131414055ff84f60b22aeed1fb2bba4d72a53d279294e0f62af6c03f2995577601e80c6abb74d748fd803d0ecd57467288635003e037aadcc2e307b156de21f84b0ab5b0f6493c82790c69537e04784b485ff0fe417f94deab4b010423555958dee07e2abec7130c69512e25d944b0961559e0308224aa770edc157552788aa13eaa92cc851876497e2f0925eaa431484ac0551f8aa615f2a60c6bf2981542e13c94e4aa0b14ac38154bf807e52fa8f2c3fb23c953ce35c8537241e2b6e35c8adaa9bb0a9c13a82d6a98302c414754a1825a0fec0dd548387f647ea7cac4151f294c5e2e49316a9031044ae8547d8cce56b2a31c49128c51b7600586dc85231964148521f882a487aa3ac64f2bb91cde28e873696f30dec5bc547187f65652a2ac4012b714f9e1fc95b6805f00bca8553e380a253ca9cbc4112acd3a9e0318ea6a723016ca8f4dd38cb6374a9b3c0312905167633d859ca6c3017ca93534787da588a8f2c5f72af945668f287690eda4562424c1a510914cde1fa81b6854b195c1524eab86123aaa749c6591d254c8e02394c090530fdc4144d998bfa366296ec2612a494b562569480a58301bc9b052a1808e4e5a928d2510511482e9ae8dcd018d04e609c81ba9e5f105c3d24f0f84364282148c4630bf60a4271bc3ff2bb538d671b8e350ba53be61fd81b69dcf0f8cac14eaf8da2097227ac03904b2584a152c03f054a0822274c4e909ea174a755c1012a09141602885049d4f1294afb4e93808a5282747c65327c53a3600492c69d0f095c18e4e83a66e0852072c06501c93a0613293f29cfb00cc32493229ca300649a347d18fa2) (q (ReplayFast.packedGroup 6 0xab615682b31b72073461642b385660ab415a8b6b0f6e203c0e683e3182e1b9c9bb480f856a0ab45b587b7056630046d184170a6e5d2440747458ca61d1215ac2ad05660ad40e6840b2dfa2ef2606c5fb02565e125bac15f1e1d2dae5b581d7039a2c325b5cb6b038a3002407c6e72b110ad666082b50d761b9c29583b30e06480c45e80e905db22c447542b5adfa3302159c2ad1b6e073461542ad85660fcc16682b506ba0ab469484152c9a54ac1cd83971b1e324cad78d66855b0ad415982cd055a2dd48b687b72a4a0e6c1cb82ed07d235fc679947118a90bb6606925f05da1ba41069377101e305aa92d6212ea254928b6c615168223741cd83970dd25cec106880f22da2c325bac3912c42185437484150f6e2dd4a92cc1703922b92912d5710eed0d86393948085db5e4468a42b585660b341f982ad08660b4420c82b5185a34a4b2d86e9101d0ad61f98433083210141e282d1059a0bb41b082b50f6e35fc912947119e604b4b4b8b3ca8e31ba4106880f2ea2305a912cc432ea231fa6bfccf92ea235fa15ad73b168223741b782b4901f034ca8a922505610d8616682d107e610cc202841905da0fa440787b7266e303416e925f06c20ad468d8d150bc21cb435c95c322d2043415181b2a4bf310c9bc8c7e981b33e49bc8d7e901f5cec5a088dd06c20ad610682b485db5884bca8615158e1ba410687b7056a0db45ba8ae4856b0ad4aeb911885670ab4b7682b306ba0e6c1c8839705da30b46498d8f1ace07143478b9129024cdcbb642edae160fb41769337101e2de469896f71ab1203eb2b92592a490bb6b9d8b792f350aceb7682ad05da339c61681c5082e2e441fa952b0866106c69486e904de034c159922311e25d32176d6ed055a0bb45de81c5082e2cdc1fa93370866336420d8c9d0dd2034c90f88ed11e24834911959b056632b41d694b126ee497a176d6ed055a0bb4407841b2b1e10cc5f183f52f31203e35d83ed2f3a0fd421983c5101e33cc0968b3d28e20c6405596bd03e25e4a46ecb5f038a2fca176c2ed055a1aec17588dd05a6106c21983f52e7607ccbc58c0d06c22d7a46ec2ed055a0fb4b7682cf2e725e7499b88dd101e346cab7959a91bb2fcc67c975b01a62372bcec3ed101e2d02176d6ed083254acac783f505da5e6e5f19799838a2d42176d6ed2a560fd415682ed16f25ceabc9d39d05195cee59081c5174d0bb6b76952b07ea0ab435d82cf05da2d065e881c516815c2e65687272e155bb6156937f2c9a5cecbc997952f322b1c9bf96ed2c995e661c48b792f2f2f8c0e48abcaf2b2a3c0e48ba6af270fb440782cf2c415cee1f6861507ea10cc20d880f2c41593657a81c9185958865e881c9155d2b1e5f981c9158d543e295875125212b6656c88bca68f5bac17b52a7951e074c5905285957a074c5a8480f8dd21aec942880f11761f9c07b870285db105495382ed2e754a9e15a92a722d120de54f81d3166d208e5a081d3155d0bde5af81d3158d0ab615682f707e60b349a7952b2652208c6b28397025a2cf4ac7829d2c99208e6938c910f16363240ec16500ba06723c5c361082a56ba17bc2ad192237ec672934f26520fd4a958d8d05ee35941cb812d167a563c1e2950e85ef4cdc6f783ed03e61cb41b082dd05ed0ab61688dfb19ca4ca41fa934f07364cdc167952b1bde349cb108d8d2e7230ac2f0826f055a359459e9471296202ac38d96330f150ab60d1826f07da1cb416e9347106e5e046f188230fe220742fd81c1055a47ec194977cac470ffcb1157918d1e53ca09cc5f707fe02f409c516daade45b2b6bc4112dad5e3e64881f319c95bfeaa68b0527524a84a9c96feaf1b1c946ac4d2f9a5e10cabc5d169160a43823cbd54d160a1e5abc4c0ab0e111e1635d8784af0f0f7417c5785817e06d2a12c1e5284a084abc1d7112cd54cae33f932aaf0309bc1f287bc8f0b1c9c3c2577f8dda5d52bbec10d05f15dee1b182f88c0318042e9577999fe37340a2564988320e3c21942ed8d760fb490682ed26d316c43c452a7a54e1aa49b442ed84de0fb445887bd05da5922b77d6331bca339c35e8dfaac675bbc35c9632addf5bbc6724eaf88023ababbbc40107b15dd6460967eaee719643a146e58cae1b4a06dc01d002e036a344c6e50d121c12bb8c7550ee95b261db82db2d920ab245bc80b116d5dbe30d873eaedb1cac6f8576b8e221cfabb4c03d027d5d9e38b855905d15d961738352aec7129404857618c5218bc377575f80360034062575d80360312badcd8f2b36360abacc71b05f55d5e1f48adaaeab12fc29085148e47045c39157538dda1b9c69357518d725a82198c15306615d3e1728354ae9b34a46c792331bf55d2e2958510ae93035460057478d661c6c3ce47298ec61a12390c6b316e5185e39087290c2d5d1608b872b05f15d0e33a8634ae83153c2b3573f8e1a371c3b0482184de2082b9ec6b30d7a09745bf573b91da487ab9cc415082233e2b9bc21b24fd3c3e1728f0eae6b082c1575733876e0bb4144433188220cc2956c6532559589eb1388e2ae631944103516d93d22f8a15ac6e922d90ac615a83b305615cbe93289e8ae5b193434e86250e7d407e11e901eabc717a408b95e2ae57186439f5729820a0ba2a62c04729895c9e326873e8e471c8c17c5725801a00540475723807e) (ReplayFast.packedGroup 6 0x5c6600a9718af970fc4bd08432987f1af461f57c98afa170430757c78f561e62909c5eb242550a66e886d30efe50a2198c2dd06612b5e16f838d15ad1e1e39285e50a9e58a444b889910ea48342b287870f060ebc266888aaf8b230444e49e588162792be1c35f08455f0633a8478af7f0f741bb88d6a9cb1b1ca7257bd8d9a1cd43ce57bb8c061ec4757537384de4dcc90f4965ab361cb44b24c0b882e0702600cc0b1801080e1008203001218649f8569b88025a6a36ec1a50db95566207955896eb0e4c5ba459d80da1672bdcc02721d92b762f78adca4a30f94928560587ca581255cc4111571162e20b858aaf6f3e742488fb0af6b0c6ca378318af670fb43c357b1a72e2fa2065c0130012032aa66c12129995ebeab18bf0a08719642354f5581f203c47aa4fad9f5a03b482157ad80d61f5a23fc06d08fd5eae009800901855ea63418634a21f17f467f83172f4513e627c910eaf4f0d3c2d057a584fe1ac2bc2d77f1f3a5e147d857a387fa1e72bd0c3c5077a0c6abcfc01b001a031abcec10302815e6e2fe879c9feb42040d68ff4af33003417081292db952162aa9484af2f12548bc579587f20a7418b81b2af1b04948fd577faefe45fc2449198af175dfc7ce9785890e3e8abbfc48f092a45caa66c55929995df60b3968eaef74b4c23187cf0cb20c7abb6c5fd0e12027490546dba4720c6a2d4c6530b521b6abadd6370c4a1cf2ba6c64d0ca20c6ab76d6ed08c95d263278468ad3f0ff4b4f573da14a456c196910cae771d54860573983b2073c57c570b87fa1cc43ce56f783be073c53556ed87f604dc02081b2ad7b0504b6e567b85c20f44171967aad2f17ec27d56878afe160439d8466ace707a40f5826aa3f30e6409a91f8acb702bc57d548585c25212a66c2e12999595e09a813d011d56b61fc95acac9b1ccc2c0563fa32646d42478fa6ac433a4c18d55a58caa118a887c6552b4936761fc8d9c864300dc19050c980c600e40494f73816202b45834f6d9ee64334864823504823db2866cf73048608e47b650c99ede08ec8644f739ee64334118823d1ed9433688782331f1d3dce86b90cd046e3dca085c2e10242042aaf0c6250c321cf2aebc1e903de18cc3109686aba328445d955c38bb617642eb8ddaab5f180c5685589863a1c34b61963eaafb00540048146aab305640e0553b8a5e594a46bc40b11ad5496318861f0e8520463f38811243d20b641682f88b27164c3ea55119b3257846e1428b91620a2aa56c72b29011c862df8721079151c62fa930b0f310336993867101994f2638d977ca6ff0b74bc05347839a2f8a953c16304420d5a942d3a92a7206ca92fc347057948060db8742a39f196c39f5171a2e25db46b351718e4e5e322fbc5f726b945b606d95d0a03f01940b74f4992fa07344fe4f39817a04ac0d9483f869220fa799c72d022e3d7a787c03526a9368e005800901b935fe01c808e999b49acabe85d298173d24121901e9803406c81682411e912c6eaa68b050f292b1e34790d691bb1a3c1bd90d6907f041440948379b6e075c5c748138e2a0ba21f5c5471fed0ab606b977e84bb0ab44098dc30d66097420581cd2d6e30aa12ec2ad04ba515440942f787ce0faa12ec2ad10260bdc6db8cc1080609746008823882e5ada409c2f716d50fae2f1955884bb1acc35e825d1b450bde15683f716360bdca9583eb059a5ce4a2a82cd05a20fdca958b4111ba5cec3748753246623bc478882f24460cbe106836f2a760cba3cbc2252ace01ac0ca43eb855a0fdc17b952b16361e043cb81a51b32370c99b8dcd19fe1c2465d871b0ca633bc75583eb08360b3c9ee84330dae371c1ae8193240213e427994130d3a12ec088853d21da204c698970518a9204e0f991cf0ea6318a1f5c2ad0f2e1c246cc83f705ee54ac67f8eab1b8606943bd94ad07b2109415683f705ee54acb9c87970e1202ac6e186b31b3232ec99b8b1b1026371ca098823195a0fac679482386ca45c2409ccb719f234c45f986e904de0f946664797855a0fdc17b952b163623744098823106e106c16784332b1e5cec3cb979b03e61d4c34791012212440c3258e80906f0fdc40988232a5623745a083eb84de1ba420883ea90471accb9e86bd04ba071460b4813966e07145de42f7855a0bdca2a86148f3f1accb5b42f7855a2c6c6bf835d05ee36646e18cff0e125a8c38d86b3021a02ac3cf82cf26fe5e5cbca81f318151e7e38480ab19fe04346e186b31b321c6c6bf96a32c424dfcbcb841510262b1c1c782d285ef0ab458d83f7106e0bdc1678823268e0fdc41b8823254e35fc1c492850f2e1a3c0f9910122065adca4b864b220a3a043cf910890471accb9e86bd04ba074c57242f7855a20dc58d8d7f05a6208c1c783950dd2105413782f7250a1d4c91982dd07ca23d441f8f3327923ce26bfc3f70866101420c841b2c42185456386e91b865154359937f04de0fae1f59232902709bc16e83e52a221f9c0d1881314fe209cbbd4b1b855a0fdc9a7952b1b1a10446bf839b072e32443a98b1b059a59cc6934b1b9aca32441fb934f2a56363467293291b8633fc38486b3021a2c6a6bfc3f72a563634219841b265230ac6938dc328aa1c2465d81a30d6633940558d6504de0f9416e951098170f94605480f87be279215ac4170d725ada159c39305ad))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0a713c6410cca1a54456884d263638b47194c718c7e5ff43bf877b18e21b9477e4c71b042097c08696a50c7e11b477482571c4e1a1c2588c710ac63c4a713c25f021a5a9431f97fd08da3ba412b8e271c86158c63884b1189a39da713c25709a631ec2b18f291e5a525c790425f84ae16f42e58e272a0615f412f53338cca1c04a2f4e4384ae3ca433e8e429cf70a740b9425f84ae389ca81863f2ffa11b4774877b04be3c0499998331c6639ec25a98009cf7095ca818f010ef660d473d8efcb06b1944c0c583384ae18fc33e97ed1df96006638872518f15fb631f97fd08da3ba412b877b297e0a7432884b518f231bc35f8c32a667097c71380430c7e5ff412b93331c660a74b61c20102e604b4064533384be18fcbfe8e27189a3bf412b95031e021dec73dc4d71cf3320c3928c7a9c5b00b4c004c4d8efe1dec372425f9c4e097c26884d31c5a313273bc65104ae52fc71e4e2d8086095c32894bf04ae584c71e4c4d89a6134412b9503189a38b412b95030cfa3b1cbf68f1a9c5b38b4721876f1c75313612b95030c7e11b4774877b29d60c3432b8f291cee313212fc63f2ffa095c12f8c7a9cef60d425a425f9c4e095c31f97fd0ef6320c2f089931dd231bc236877f0efa17141e583d10b9607a4258865104be18d433b867306a6168462e872518fa1044afc4e278c7e5ff412b8e731c4e5a9473c8c7b04ae1dec64191cf2665389e12b84d109a639dc33e8e269cf318fcbfe8e732d861df43bd873d0c7e39cc2368ee904ae1dfc3be83c30ef60f440f48e7b063a31341038011007218d425a85070ce239e2b61c257078616f43bd83d10b96195c32d96c31cee39ec2c284d118f6320c3968c4e8e17095cc1a463f8c7e60cc38598378ede3b0ac12c6ed27215fce12b85cf0b8a16f42e5829f304949363be8681249918febf9863f08da3ba412b877d0b8a172c7848ed71e2a19948e78f13306e39d4a7586190ebe4d943b0583788da1df42e585c526263ab402d936710961bd442993410b124e7c3b18f11064a1bb410c4c4d98f231c43968c4cb06b00e418681932e4a0512c12cf0d297e6092c19cf133043196cc1058319d7a3b62bf9c70b2fe6607e3b4981eb05f1dec3d657f3afe61c2a762ceb10e920f2c1e88ec506a608dc1958c64b05b1dfc9a254eb808653aac14c76930423c4ac11c3e10f591c2e784863fb046194412b829f264e1a749d586731e226084786863f0e163c5231fc6410c7e3b7a385c6a70cc210dc3bd8ead1e2607943858f19114a60a43d7582b8dce3c42c14c431100a3b0c9a4c2372691609626b8e34988331dc3748c40b04738542579822b043095c3be877b2a065a9439e58198efe1dec3694ee9b04a3ba2bfec2570b9e16f427e867d09f556c67728e15091a3bda774d8212b626064bfe8ee8b0436064ad88e15091e3b92ad8d81904ae00e4ad89731298a6084bfa8ee8b043606412b95b1298a00e4b9882013042017414e9829090e397c0748e3ab0535fd476c5827b03a4b4aad8c48304ae0254c10817705d60f2c02f806104ae0f44c1395b106ba0d447568e7f065208e4a048b9b100e20d40e68386ab63606424185bd0b965fd476194f5012e56c2c13cf09304b120cc11c2570d45608601c848304ae024ac0ec2570b9e16f434f97d70a016066c0a98191dae60743b497f3303f473c789581d8b8a10fc0f485bd0efe173c1eb865d30374cac78a4ebd8eda1da475e91cf1dbd1b0e35386fb0d856066c0a84950906385412b90c8b02f1dbc76058159e12604e0f486512e8558f69e78ec29cdb3b1475e8ecd1cda1c04b1e581180524c6abd4c77f0efa10fcbd44257848e095a3e6c77d2855095e12b87ccad531df4b54580f9c42473e3be877b239d3bc63be877b1de21da477791cf861e473abffc77d0ebe1d842c4832527991f363e697feb01b0b443d753cda79a4d02ba1c77f0efa10fcba1580b8996601601f829d0ecd1f363e68ec30efa1dec3b78f130cb61cf48e783172d495fae3bf85cf07ae17142de8ee11da210fc99547cd9d865facc0287cd279f1dbc78947cd8f9a15ecc0547cd9d5a601c24780532fde1984117876d1cea3c54012807f279e1f32c05c65d30131df43bd873cb00f062473a4f2d8a0e3cb2c02c2591c29600e3b691dcafd73b0c77285c50cba07a421e85bd0efe173c1eb932b2fd5600626b844eafff096c784429f8efe1dec14f56d98efe4d0a14fc29f2db153f624a94fcaffb3c242478e14aff7385477284891dad5fe62d1876296d70eec5b54f3b9d9e1db479d57f7afd63b0abfacee5090e3b5abf9c76d1d855fc630c875eafdf1dfc3be81e9087a197431a57ed8ede3ca2bf5c76d1e295fa6a7a854129fd1bde37b8e7caf8f0fdcbe3425380c2094c04957c98bd65f22bf3c65924255f961fa81b2afc70c349d44e838cce3a0abf0c3a706a95f7e014864108a15c8e1879722afbb166cac657db9f760624846509785de0bc484b57d98dee22a2bebc29d264557b614e95eca84312bca1053418cde4d02beac66924395f4e876915120e30bcc83841fb806607eabc7d78f1ac93df61188f7cafa3336c35f8dd8af9f076458757ab8bfe56d2533d7ab2bed02ce5738aa10166299a7bad7cf1eea3e441188f82af9f5f3c11e8237219d5f3e86c823322215f362f9857ca2d345a488182312275) (ReplayFast.packedGroup 6 0x1df4a028eed0ce2289431a425f809a025c12f8e0f0cc603dc71846638072013428c97fd04ae16f437c425f84be198cc10843f0efe173c1eb85c50b7a07a47868f130cae1da4c0d466384be013428c97fd189a3c6a12fc25f1c2a3c2476b806304ae198c9be8f108cc7198c02685192ffa03c407b8e65300a3902331c04d09a21c04756804d0a325ff412b866304723202331c1e90efa1dfc21f867b0c6a196c02685192ffa16f42e5857d0cc63c4c2b18dd88cc73b0c3858e7484bf013412b86a70dfa097c70c8e0d0c72198c26886b51bfa518ca2c884b109e22cc360850b1bfe1adc70382bf29c11ade706843503ca08e490e8e0b0e3a603a35ac04d0a325ff4c02850b1bfd097e76b825f0cb6172c2de857d009a134428c97fd0dfa1dec6f38dd90e4a3c4a12fcf090072095c102829d012e07a412f803904ae081414185c5087e07a42de877f0b9e0f5c9958639009a134436188b510a25164c148e44809b0134282463f8ef63812026c04d3029142602f8ea2809b0134282c0971dc9092611d80511d05013602696d91e21013677b8249009a1424331829f0df63854282884d0c7e0a7c31c80971dd207a476182430d2a22ac37a86b51dbe196cbd497eb26923a8235acee9005238e4789865b2fe518fe77b8249306d141633186fb0c723ba4456869504863b0a124c04d0a120a7c37d86391dd2095c31f88ad1156213437a91cf049214147068e211c5a4d9c6fe86b51c0114168e7884d053e18e477482570a0a4f8c7508eb91c5a4d9c7148e6b0d6b0a74bf14505853e1b7c42685050cc61a9c31c8ee90d6e079411d8051042e0c9435a46b79d42393c7168069270238a2282c6391dd20f541e582a9059214147508e2d005238a4c058e388d6b213414f86391dd2607c8e796a91dc23cdc21a97df0e3e229231fc29f1dd2607c78a924d1d5a51f470a404d8a120a7c37d8639012e3ba47688e0f009a18fc42688ad28fa3a949268ef08c7f3ba412b8e2d1c620a74b9193a91dde0c349b38e70809b00a433186fb0c723ba475f824328be22b4457884d06b238b471c8e310996601472a804d031653f2284c0971dca095c284424984ae17142e58683281e01bc124834124ad16169a58eec853f0a7c7864509894a432212fcebd2fd5025e12b863f2ffa142462686e5012e38cc01f8205300a395c28792971dfd025e31f97fd04be1ad428487571df6025c7808c4d0dca3bf433284371dd2095c2c29539061a605a2c2c63b1c5a214426b8f010b7a1dec2e58e730b0a158c6678a191bb61adc38e888e8dcb0a0c35a863f0a121d5c77d863b1dd23bf43728eff0d4e1bec14e8e3309ae283c71646e58a1218fc372829d1c651b96284863f0eae3bec12f846d04ae1dfc9a28ea90476384437280e91cad025e31d8ee904ae1dfc32d8c4d297e3bf471984d71c5a213c459885305061b0c77f93451d5208ec11c809690a7196c12b82051ba600e476082431c21025e70880971d811d5e31f97fd0ca2606432885090d6a18fc77482570efe1df40f48efd0eae3bfc33486a7132218d433986771e063aa442995ed1c65214e0f28641086e38b44258853243a1d349a049918a1218fc77e87571dfe1a9c35a86410ca23ba412b801129960a0ca5f8e3309ae38b442786e72d051d5e3bf934a8a131dfc4c8934b0d6a1d5c26884d30c7e5ff46268e3d300a1424730475793221d5c16185091cbd1d5e31f97fd08da3ba43ab8991305a18fcbfe8c4d04be1dec3808eb31e5608e47028ec69323141c78847578962370237cc29d1cf6080492780c88dcb00e402e84b101251ad631f8ed30a0e142476e82c31ca51a2e37c8edc84bf097c12b86b51c5e19f476d868b1cde010c31f97fd053a5b0cbf646b584be1ad476c82570d1639bc021863f1da65ff4b098edb09aa390a35ac25f0c7e5ff43bf877b0ca21ad43698eda8d1718fc12f97fd0efe1dec34586e51db51a2e31f825f1da65ff477482570ef61a2c63c8c6f0d7e1354619829d1c5d1a2e12f86b51db21994774863f1da611b425a868b0c32196c3ab8ee113225ffc75049919dbe3b6408688410ede39b23abc25f0d6a60c2345c6b504be3b643458ebd1dc11a2e12f863f1da61dfc3be81e90eae18d433c868a8eaf18fc12f8ed32ffa095c4c984d5297e38ba35ac25f0c7e5ff412b877f0efa1dec0f486510d6a3b843398635133e264c35c899a8d6b095c774825f0ca24eac3a98751279a3a82345c5071db9097e31f97fd086e3ba412b877f0efa1dec0f4825f006231c4320868b0ca21d5c2688c8313262644227863510961984338867319021bf435a8f310e9648723abc68b0ca231c412f810d0c7e5ff412b87572d4a60223abc10d0b7a1dec2e585851e02158c73c8c890d72321a345cc7104be00c4086863f2ffa3ba412b85bd0ef6172c3ab865b0b0a389c332868b1e02158c6448c7b0d725182345d31b0d164cca713cefb1e4213442b18c7a8eaf31c4320825f006218fcbfe84371dd2095c3bf877d0ef607a47138efb09a2320c4c98991089e320435a863510961bf433086f51e3e487499c86791d623c8c3ab93d29c4f31c431f97fd04ae389c2688e438e023202713c66518e2190412f80310c7e5ff421b8ee904ae1dfc3be877b03d252fc7138e330df6135c7168eff1906264c4c8884b0d6a18d490e86790e96)) (q (ReplayFast.packedGroup 6 0x110c52786c1142a18b431386ef0d6a187c21f8019087a007c2598541144a58bc4da869d301a3f2c07680df20c1110e31686270dde1ad434386c1116a14644578443142e28a425786e7129221bc70e8e1f0d3d25267e5886f81da1c14baa886f1189110e00f86c10d6a18b431386ef116a22bc30f86d31292006408880dd095e146437389910c0e110cc158f0b24d526467e580ed20c12526008801f0be2182437391f30d72282c2578fcb018a03cc80848af915e22d24a1c52b207d24be046869c916b10fc21e868b09661ad4459c61f0c4e099c34e468b8d161ad2379c5ff0b411ad642986b50c5a187c21f843d0962150437986d30e0222cc4f78a090d723c2c31686270dde1b9c8f98f270d3d22ce2a08519116622d447348b3839a0f8c373937712dd223e903971a8de71ad43798701940607344c146f38dce18b421e843f0962189c377877b0a321ad400c801f125e1a7c06e90610de603544b146f388161c043d38dc311e21acc94346b5803e1bcc00c86b511660374316861f111e20a41fb86b30dae10cc1668405209e5adc4c180d31385223e459801f0de6006430980dd0a32223a49ad00d01d2416a447c62d0c3e1b4c8ef904f126a223c06a8982926b03544b748b38de6184c457c54110a51bce360843f087a1bcc1f088ae8de71b0421f843d0de622be25881108de71eac316861f0da6189c28c86070c1222bc34f81a51e1622d445982cd0de6110c494c983038a250a45ac519149e223c51448af8c12181c3d588ae916722cc51286bf136922ce35c86bb135122be28c862d0c3e1b4c3138019003e1bbc06e8f0d0886260c06a8e5a8887007c00c80dd0882110c447896f01aa4c1a447c6b913121e2625f86e7082e1d5e06a95848d6b1ad437cc4310c251ad630f843f002218c421e801f086210ac42984b70a821e2413194bd072e0e440c987570ec61be43a18047111e47ec35a488f803e17c435ad5d5111e24a43a986b4911f400c05781c512dd214e36081108f1310fc00c8011087a513425b4757887e110c38ec5ff0b451c2e26584528e03075c0e6891e8df310f422194888d831b0421e87010e3a1c2c13386f88e171c0436082670eae10f421f946d0e3a120c38584870f111c2e3ab843d087e51b4241870b23b1213e2c68fdc9097143c8224789887a152434f91888eaf10fc21e97f51e111c7e33594da8e3b10fc21e91730906189c30f871d2326124434d91988e3b10fc7728ee30906468c385c69f0a911c0600880190906024c36046f98df245e424391b48df3122c242917e8d8310f421f86c12efe120c34546e5946e1cac4ed46c38c5a189c30f86312c6a288435c8a488d8310f421f84830c4e187cbc5869b1f61037e16580de8d6f13cc15180c68d6b250c4a4862d0c3e24d436986b923b91a7e22084430c0e18242e9468b8c4e187c34d4663871a5df22c2c5e926e2564a2bbc08d096d15c628e852714490ce62b18452800306b40c3800086670ce419945438c32188c36b45058aa25a9cada43598e722b5a187c3ed0d76176c3c4429f8ca61e349af425f8d261a345d442578afe57642c042498eda468204bc4ef0ca6118c2bb85710f1a50a4303854280ff01fc648868d18e901fe34786931b9d011e2f797c6804b011c0128ef6809b0f8430740259dd2092401283e11e31009612b80972a0639d402694c5061e3b0cbf786611dd24b4c25584a9093a38547848ee5189a601c012824300a63c3403f863906b222bcbfb86950cf21bec7884249b05e3c6204bc257009a19742de877b0b96025ca7585812fd21eb478c4097809a025ca7a84a901eb58f478440979d86013404b84a9279e3c2204bc04d1dd24b4c04b8f09279e1decc118ece812f095c02694c507860f4418e813526460254bf78ee91d860f441e586730cee0d4c70a825f012e316c5468c4106d20b3463440978cee08dc7564047808e092404b804d0cba10f412b877f0b9e0f5c2e285bd03d21a7c7758ec730264cac07a4249812e0134bf782570d3e011c12485071e4d092676386710cf203d6c018f1a808f013428c981d008e53fa04bc0f50a320134bf79827012e12b4c0986711c1e141c70f40978a3217142de860d009a1464c0e94ff008e0924bf7877b0f5a025c33c8f3b1e4909260268519304e03d42508e1481eb01cc28c804d2fde609c12486fd04be12e433d80f484bf19c47884249809a1464c0e94ff008e095cc1382492fde197421e85c50b7a07a412f98130ce2183404b425f80e61dfc2e783d70b8a16f425c97a926563b1479142498a3217142de860d009a095cbeb804d0b7a173c03985190d0e1c0435982570ef61404a7f80470f5a388c1244047809a197402382570b7a172ca7b42499902135472340f58e021bf478f40978ef61eb479a85071de501360268519012e01cc282981301ea12ec9e240f584921414c098097009a1464bfe80ef01ea397cc028e3a84930a7c04b804d0a325ff477482570efe1c0431c825f1d4208eca3e824911560aa437a858509aa38bca5f98050c32394c9f1868a8b0b1414c09809700e6013428c97fd1dd2095c25d8c6e84bf013414f8701012e3ba4c08884d115a51f4756409784be025cc098e0f25ba0a0c7688651009a1464bfe8ee904ae1dfc0f48c4d297e3bac718864109a238b442788b30cc61bf42c246638efe) (q (ReplayFast.packedGroup 6 0x44957473180221cc256bc0112565293e008934c944b004498541498022052231ac0110c69008e0088022943b10dcbea4a17a58e188c2644a0b8f5a09724c1cc63039e2e6a4b2c5e112c9089601d846482bb52a41aa8224812f025c505899302ba0a1e3be85c50b964c4cbfb415da78a025e505868713263c640128a1d144a09ac52789831d5a3b0c0ae8e15004a0f542e783d7078617142de83d10b9612547488f131dae1964a37809711be0c6473a8f0d054e38d4177828718610576012868704d6385401283d107861c6c18d8a1d091e3a447728027142e191c0ae87f928461bd4a048e7e951b49647974a4f9e321dec3d68a0b0d0e264c0128a2504d6287463b877b18f23c643bf85c50b7a18341f08c6f0d723c3436986532c7928760128a4f143a3a22527c025047e08e47424a49ac8a0252521d5510b4528be2e285cb2d525fe2512ca0b132600941e185bd0ef60f442e58a25145e255418c97f7146f1d04856857e945f28a450e877f0b9e17141e585bd0ef60f442e583511d863ab473f8329281220143fd93151cea51bc76b8e7d05065b8c786802b1c6a04444d397f5037a018c9a88e5a945300947484a25932658f45054a1d847e08d474f4a0b9e1250645054a179d860bc4789415d87a20f2c1a98ec31d5a057478a4a15942a285c65386b9195d285e35f86bb1aa528566aa8cb10d7a35a2505ca0b1c290576118815c941704447848a0b2ff656c4a7885cf0b8a16f42e580f31c69282e7848675064603b472d49b198360fb45db49a797ea1aec5fb49938c7e3c624c4c2a925c5260e70a84971ded25f606a8bac8e17157438549758dda1b9c691496f8efa258e339875e92ab00dc02f818d012125462688c5c925f124c088491f8aa215f248bc3cd07820c62480c1f3051923f68328f5702f23d8a459c8b315160ddc54348b386fa0e0c62548af89f25dcc3ce46e5801a4eea318c6310dca3fcc2688fec8dcb135426b91788c6346dc7fd84d3230118b61c694d481bf481c27040218e4a47d2008c01101be258c01045718e4a1784afc44ff81560a3221fc5390d3e487a008c0df004210fc27f81cf266e15c42db924f2a4a0044b4d80df2a4a1b9430fc7ad23cd15c600887b7266e264c318862d0c3e1b4c06f80210ae226c44ba896f13061ae44be46278832189a429c38925cd1b0634f95628d43181497d93088c4f0e24a714011802213fe06f88fd004112267c3801f8466090489b4019a5f658a2008c0110c3e122410280190a32037c010843f266e007c31884ff0dca26c42ed86272f66239444881cf2c5225d2313c1cf12a113fe1cb8d9a891310fc00f82cf0032146406f80210912073c4c48f9512a912260e78982803f4cdc1fa80190022007c38485fd1976031c27995250f39110620a9372887f037c48f8020887b568c3ea43278322169a00cc019125e214a00cc853064e037c0108441087a13fcb4b86b303be037c0108529122e3e5448082cf00310c9e06f8021116622bc45986270c3e269c35089a704ce10f43608a0b22fa10fc8cb88b31f5212241934a0b8c5a58ac4d3c62d0c3e1b5c36088b3087e10f48cb917d2382121c193ca0b134e004400f80c7064d1b0645986c1134e282c35e8a14916710f4adb843d087e22cc25949fd882a1bb406b958493df4964b0d49d38bc2153c08a89649383134c80248af8a6a14ec50546e5915e1b924c4c9510d7626224d8c1cf13110066313861f087e0064008843d0d3a537a4cdc3a915b524be21f843d125d258e0f0896289ff18b430f8441087a5c3427e84ff0bf21b5248fc1d9039e247a497c4b30c4e187c21f843d125e12c24ccc18920cd23f60e781df11f9258e0e78962927b0b7cb6e491190c6227246ec72722dd1b0e1c484328043097450b89fd133624f44889337145e18b430f80210032004400f8a4311ba287429b8999149218c436986c312f9266650b89fd133624f4488933707ea007c2fe8cbb24165494b4d48dd9486285c4fe899b127a244499b83f50c3e00443f494b10f6e17ec05589d32a4a26c410483e5133229243ce86b310222704167843111b926665218a1713fa266c49e87b71362244499b8a2f2962274c39587e901562de4b6f899904de27ba318c61f0c621cfc8f2873c92fb1c942a391c6922324440e4897c94431d448f04a198e7e371250bc4211e91283e2f18a098e56499a501c51f2b0127be16789c093b70dec347916091bb18c430f86270c5a58d44cc869d03e623724e6d6b311b506ee20181ba93230fc44c849c395b61ae4471886309b926d63d8825c9353034c600499f8ea2494c797499b838a25f24c9c77b034a17f493548af8e4a22ba4c8c2df07120c72494c2df071210641a848b58a3a1022457c72713991ad690392348d3f4bec302468b8b8e183a06fc8b501be1dec35a868b095e1504457869f116a1a2c2a080df0bde007c494840328aa5772457c0df0ef622d434585410d3e004400f88af003e006406e862d0c4e1bbc373894992923d1c0768fd4929303cc0748f52915f031ca2a80c48d3f0064008869f26a6110a2c5c4bf0a42162a437c0e901da3d12380cf5101e63f4a221c4c11c49037e2218a4f0d82285421f843d10de12cc06f85410dda28944e1962f136a0b34380486f88861b0450a86b50c4e187c437892f122d21be0e4898281bf) (ReplayFast.packedGroup 6 0xd161a5834507b11ed6036926e80ab03f402a87b49d1f1e347474e998542031a5b8c2e516e13a5631586d69d231afcaa74e898a825aaa742c37d0e4e552c3c247958bea1e52741c4032f351e56326864b0f2939fe1c887629cf75b1444c44fd8bf613f2507c117141d0ce6018833886630d8c19849c78b82271a73cc5eb2c0d37160f78dc48a1300dc28448538832214a48fc5eb123d0d661fe83589ce7099ca234e718c9660625b0c5f92f7907ee32481fa931f0f1c4c746ab803e2d82276c4ed0d551b2e365950a9cdb009474a4e2d804a3a62206c0251d350cbe206832e98e30ec4b644c4d8d0257fa56ec3f715b92d661fd8c7093f30f3cb3d478587ca1e124fac00f2e290eae1d5973285ff009417f49dd882a49223f7c4150fdd271e2e6931693774794b7649b986ba43324c7c3d518991c6617387188183100c93a86d10182588ca8194dc931b15542bf497185ca057c850495f8ef65dda4abc0db0f5d24e6317862926b5246e117862f0c521bc431081eb0c6607a43b0869d12361d4c884913d046a47c248dc9b90dd247b2159c98d131e1ba4159441f8dd247da159c7612af5036e15980db12f10d7e1af82dd2f0d0ace06d841f1c5a246c20d84050bfa0fdc3108633039e077c4a9897f11f21ba429f81b719764a8c35982b2923710a412e441f81b624e40ec81cf12350ace3a1879c81b7036c210890501b627e4688895701b627e42018e7712be38b4210841f0c5e18a437881b706ee07344bf895312e21ba439582b322d5257e4fc8e2d083a036c4fc8d11080606dc4ab895f039a25c24abc1cd12ad257e06d89f91a22271c2018e770bde1e743598cff021a1c24055872b039a5854b4d894c81b727e47168405080617bc73887ab13fe39e468881b71cee27244f8879d0e561acc4af80db083a27741b282dd29022d6434689f502224ed42a08e6c81b7257c31786291376036c3788e7301a6417273cce710f562412738c9f90806366473b890513f236642018e2d08361094a2a8e7705a639c473c8953039223fa73cc62f0c521bc406d81f71c8339044894e778c4218cc68892009ce318a4310800f002e39c42a0869b012259ca739c9ff0dd226ea738c62f0c4220a416886d693f35d8400b801d01ba07ac0f689f90592106c49549f9925620a4359886f10465ae44a9497993f2257c0f0897893f3073c0e689f89cdf2494374893e9cdb27fc4f58e6b8dce147c9514e618322169272fc3971cbd0fe61fc8318938f0ddc1b589c68d1716fc3454e5f83de07a418c81352bad396e3a385eb2ac1395e2598269096106ee2fe81ba9cab1aecadd4e538dda03645da49d993b226144f189c51c9f0f9416e81a30881391e3938956946b12ac2c149cb946a1c9c4e54e459c8a3e340c38f589c8b062c0c290729c87390c0bf818520cd390e7ac81791ec939060e4897e9c73062c0bf90a4921327ac0ee8908925724ac71c895e9c7717b4ad44e3983ae246a491c923038a261471bc6bb1299248e4a286bb124521be4bf81c5127d1c0643787009c67068c7194e35a8f243a2495c1cd038a24aa2c5c5df0b1538ce25f94ee9c6315043094e2faec20b22716c1a50ef6100c93c4e2981ae03544a94e27801e0074061936b018d240e4818727123128d64ec872b1469388e1de835093971c944e54e2187ea49e2490c98b015a248270fc51f2b55387639c94ce9c2345543b591da9c1f151c2a484a90a0519ee31a867b0ce212c2706c01300120312705c15906ca1d5420792429c030b7c1c6831c9bff178441d4d9189b616cc2b34d858a4a11bc28b427d84fa53926b9c0ff23f533ee3db82d4803f2fd400f81cd1ae527360de903490871cacafc43b9ab36228cb1442278c9a48e200fc2271b1a17c46ff83f523f604345fa8417266e361400f87ab1b2217846888d330e5a57e46c585ff10860ee47004227839e2fd200fcbf51c1e273400f822703263eea113c9cd266e36141cb8d330e5633fcac8401f97ea0fd400f91fb0be2073c6c6401f939a4cdc6c283971a661cac1cd8c6507ea479c3a08dc31b8e194ca75869d003e1d048f78241220d007e0d2877b1b323aac87b801f057a089a4e6c3f50866106c67d8e0b28aa36447068d3317ea0fd40e48ac9036e36144e6959a9c1b2fd41fa84331c160f14706829d063204b4707c1c91591383659e9531269d382e70583f51a5d382e1fa8433083633ec16887f31971162e0d1858a9c0f14a43024e058e5615a2700c7b71b01210e4218dff959207245fa484385d636142f8860f19721fcc67d83b91b0230346ff8d730f560b3c6c8874118ca080439681f321e50ee62f88e011a2234cc0d2860d0c1e12fc7028cb907ca58bc6c8877b08061eac6e6870919fe06dc6b992fd021a361420585d306ee1cac2ef854d0846210c422888b104a0ee4bc34e059c0a27f467d4e059bfe0b346b94e018a3218326ffc1cd17e937f62ff8d7a9ba7009c11980512c1e085a6e2c6730e2a18d26e0c0890106008a008c09d007a00426cdc67923fe1aa40a4406980d211ea33dc6a90cf618d263dcf551f5913f622c80bf09f931de2ff945298eb010427c846b0cb21e72355c6ab01421322008c011242931c6008978c98df0044ad64c6980225c2a631c01128e10496008812498b70044a534c4d802258ea620c0111c6d30ce00893fc9803)))) (q (q (ReplayFast.packedGroup 6 0x571a2c8c8810b2126764ce81cd034626f44ec89f12ad21edc0868a19144a26ac06a93931465289621a843b08721784392951c94331edc4f585c30a82479422a9527140b4ab472d49f193e227feaf888f10f8a14ac4e149f1838a25024ecc99d039a26f42a09386937b26f44eac5210a56288a4dec1a3087610e44ea89ed121627644e189bd1bfe21aa4eac1a3086a10ec21c85e51116217426c84db0d7202ac500953113a927ae2f692b693c728cc0978940933b26742ff8a3d2bea23c43e2843708720354289852b14991d5e3738756933b278c30685d51339278e21c8519086e035428987c511e257c4526499d834610ec21c899d1499277e194912093b34cdc4eac9c9139717a42f289329393068c4e2c43b087222343e289c3886e10e406a8512937b068c21d84370872286c2f280d52a6a22324dbc6b92b25268e0d185b51455161635c8584934310d421d87250bc24cc4773499d907a23ccaf8494b929625324c5c1a3124f10ec21b84391076249a2dac5e10b6926163a8894b0b1d25fe21a80470e3615ac08695691281252e40f88ef2be916d621a843b08721c94ab585b48b2310ec21b81510b21249e440894a91ef10d441483f70d6613740559531126e23dcaac952b124d16b61f8933e8ad715ac2d6856e92f3035c06a8bd292d71ccc244495798fa30e435e8c8c92a710e421d883a929b16b44a5c7510b1d25163638488927f1c14946951492730dac1b88365156d24d65f481cf1ae124ae2f7879c924b00f4bae814092470f7c211492188065db248dc91b1f1a08cc86a491b846208dc7b84919a19608f488645f7804604fc0a280b70bed244e021973092130ffc9ae490584ea0b22481c3c524f90046910852b251d003e007801091ff003c6e0467b801e19ea47cc00f1b352346007974290df003c5ac47d1801e31a2398c00f19991b560078c62824b003c09246d3801e313231ac00f281918ce0078c008c5f003c3984629801e2b5a310c00f1881142e0078a248293003c0a44489801e18d2011c00f0045016602c93da881b07cc92843e3882a48a20fdc5f1276907be2858fc683db365c0f6913104663ef20f6c241046a3e0a0f5c26f2d5d07a6118913681bf459488c823521c1037689790f704663eea06dc4891f0e434c11d910080433b9c06f88da803b55d4afa401786ca567a007c00f002e27fc0e6897e802f003c437800f01b6292c00e8a3f002e3904ab4810d0be207ac0f793371a2228c44ea85e10e4e560c46d88e1240e21dc9338a390bfe25fc30795631e5e10c42148d7913bd00760e7897e802f036c0078a4b0c5e18a4310863307b60fbc1f4893f13aa005cb1a81df1cbe244a00bcd111c81003e00780db002e28140e68984802f036c0078017148a073c4c24017801e036c3178621002e0b3c16886d5136e246c00e8419130a07240e28919128a34444ec401d81b6003c00b82cf138a18bc31486210c661ba4378916d130a034c0e28e651c42251200bc00f01b6005c4a281c51309005e00780db133a18bc314862103d618cc0d283f52a62005c4e286f10dd2007420c89e322da261410680d3204d007616980db138a26740f7840d0541005e0d283f50be2007420d82cd24f2577404b85c50be24ada007c0db001e1ebc007892b01b6003c06e82830c5e18840f681e907fe1edc36982a712f2188431786d300420f8c05581eb002e07a447c82eb23ca3444aeb88d112121ae429b94f31386440c89d8fc9046a00cc0fd81dd00a212543e848f9804223e435c81cd12d523e631086330e7e47d40ee89cb036e240a010c6210c6627ac35c802123ca2482010c6210c6627c439e802081bb003c06d80dd11fe23e44d186bb0c4218bc36a8633120a248650c89c8920b389c48248f991f21aec0e6894c91f3188431786d50c6607340ee88f90e7e391c8fa48f99c4e23e247fc00f12ad0ace34683e081bb24ac007c0db0c4218bc06e83f30daa003c00e83f5018610bc21581eb03d20acc167892322d2248480642b38c4218bc36a800f003a030c314863322da248c49a40dd81b618bc31486210566037447f892524f21bc449c86d512a65b1c4a649398566249493c88ff01ba0b444a9894b081b38b4218840c924b037406d862f0c42249478583c90daa0b444a549258c66188431788ff0c5245b406e82b30d7625341688925086238a47344925929638b44a948ff81ba036c3178621059a1b5447f8e371e1523fe06d86210c5e0b3436a80dd056607ac93c88ff124a38dc7368eb304623b1a492c2cf129523fe06d86210c5e0b3436a82cf0862103479586bb1315037647f82b3002e007406e81eb03da38ba48dc1a512463c2a47fc2b301b618bc31486210c6645b447f862f0c521bc406981c5123649e40d28e6f1cc5246e3748e6491ff23fc0e789bc91ff07140e4892511fe0694ab48e5f025e39dc93c89cb1c52399a159c6330c4218bc314841b22da24e421480db05660b4436a891b12a6253437486bb23e5246e48d89a119930fb4664491b81a61ba483042b38c6618a420d8419127210a448d82b2881b18a431081eb1d76103411a869d1e4938b6317862903d607a437886e91c5a49e47648eb504623a5a716ce2d1d9608c475b4e2787f604b47138b3c9d470ddc92a4ea1a646010c2c14e9fa81e5e9a74dc5f90f390d2e3a892252b8d) (q (ReplayFast.packedGroup 6 0x159c47d849910f1108e21b842289b310dc42283b51066070c434888509b224cc2f8849b12da164448544d9886e072c0e18435087620f40d184d910c221dc48e85f128f604342b344d99066072c21a843909b2136c35c8888907b10dc41981cb086a10e442d883d10ba136c444c0ab2a622502442c1cb086a10e451389472a6202ac4c384db0346216c42e48699066072c023871b10521acc0e18435087610e42b2887310f2216c43181a309b225b221bc833086e10e4442887310d2144437389c3130122160e185e11066072c21b8439111222143e285110dce25fc5264889908a10dc4a6452f998e184a211c1a3106627121dac3b51112070c2ae84230a5d0ed60e188890bc20ed2444c1cb0f56108c44448338396070c21188330bc2556c3d58889911228f2419d55b03961eac0e1855d08460ed451e852f934625da1dac927076a267224dc1cb038610d421d843728f60fd4086952b0ace21cc43f885b0b1e068c3ac895a8387108c1d784350396070c4198a0d14564cdc8f2890d139e0df44698a3d0e4e126c4ca8a3b05a21a3474289ac893710d421b807d0d26126c297877891a7234ca9848338396070c496883312e524b699b91e5125a10ec21b8751133a163c20b887f11f62564465837d2a6d24b6a9883af086a2224469c7ab10524fe48c448899066261a0e1c1c3084624dc419891c8397072c4448960911b0df43ba48898846072c4fb8833887610dc4c241c38342072c42281c3111a258421b894a8387211441981c311a520ce0d085e9124d070e4228751075e10ec21b87ab008e1c6c0e18cc50222163c444887f1066232c48a8a331302278444a8e0b13ad2456346877083871d4421d84370b1e207c47792351302070c48a48d3908a068421b89871296249a422c42312ee108c1d78a0d108a28ea446c4230396249c4fb485b8876216a435c7ab1d5d216e21c888a908b10dc21c852310d520f621a843b08721794446452f90b6234a211c83d075e17fc21185f12b99108e41e85ff03960ebc21a843b08722114211892d13ce27b40d08531015e2762211c5ff107a0ebc4838931038a108c2978986926317fc41e8845075e24c44998941129e1acc35c8829128d253e29884350872136442f88bd2a75241e2f787ab0c1d223635c955c908b175430781cb108a1eac49685e713d921164e589470bce289a41ec5ff0bda183c306883d108a27fc0e5843b087225843d5891d130e06844a98906908b17fc2f6860f0c1a20f442285ed0c1a223430748458bfe17b4307860d108a20f2446c7b7039610d44b0894f0f5654c44c384f109e61aec8c048458a32270c3e29564907b0ebc04b85ed0bfe072c50087ab149a108c4a081a52a6251ec273810d1302174c0d18551144a28ca211c1c51301072e56b888d107a072c4d087810816267421087af1466075451d41cb8356293467f84230396278c4f9442387060ddc48a8d1113ad072e0e587b71366293467f810d07be102c21a81dd084624544228d1110ea275c395856a8397072c511488d875e0442026c5ed009a1832438c5ff27851186319802308c215fa41ec5231079216604b85d2907b10dc21c88708933216424c47f788f211ec30c800908cd146e233891e83971fdc4c08a310fee260428d8a192c32072c48a451b9432146c4468519107a17944e481dd11f522369db89ab121a072c4bb451b94322b5c60792b50156146c41ec1cd130d146e1d78435107a259c4a7851b1d2120f62f283af086a10ec21c81a3107a223447288632c36136c28d89a495af075c0e6891c949719fc1914a4588ca118c00494d0947f10d421d959b0e5a4cc251cc51913f928663fb8a3313022864518c1c71281286621a85df087610e40d1888b10e6159c08685650be2520c67f89d70e5a293224cc435086e01e424c49f383ba24524f8d4d90acd275601d806301212316359871b1d051fde20584370872147c3fb922090cb219446245858a3e1442297c4350872259c4b6891d0a5e1612289d3b515a6184a1d7c3af0a262604205886c937b099413184ba9357102c4cec43b086e1d44b6695c690db488443689068fbb20ec4d544dd8a3e56121d7c4dd0fba0ebc2898986875f0ebc2f481a10a2610ec21c899d12e657a4abf499d8a2610ec21c93b712ee20f43a8898111e648d21d7c513075e17942f0891d12da28644b943af887610e41d7888b107a236c479899d075226f21d7c3b5075e267446d9207137b144c48e85f1276a571c4bb499d8a2624743ea958312b247944b94907886e10e4373974a8fbb144c4b08513130214ac289898110521acc21b84390dce144443488bb0e05137628985190a82241c2f7899d10521acc4b684dd034226f226ec51313aa10d421b84390f96260405586e70fba13724eac513123926762898960920f241c4b649538bd25462483c435086e10e44c389810bca1ae437384d90fbb1f742884513933a144c3d58417087203543ab81cd14011d5e373852b2b09144e28984170872184c28c85410eae288a47bc6e72b0921c63fb971a90d757c43fbc6e72b15144e265899d0bde068c21b843913aa0354289886b10e2217c4a987f70bce177c0e481cd120e1eacaaf88f6920f241c4f9961912592766a7684da937b10ec21c85e7015e53ba2c8c1a3087610e46ff8590933b07244ce49ab91da) (ReplayFast.packedGroup 6 0x1c6c91f88e50f8e06bc08685e9833e5bec16f8942863b17a447287c7035e0434af7831d12870b840cc819f1283017c0ba45e992ce55fc6f541af87de17a40d781c5130d234e43182cd107b2504488886311a6255c4a181c5107a261e0568bba928703844c3854101c625644ba8942930f038c4ac89750a5640fc83082d107c20714351825f20a5259eabf926119ad25064888957128214dc0e28c1492af0714613494187de07145e7937b1829244646981c310c624444ab896716162e2c29586e701aa480c4a04967a66e3444a9895690f6e261c16780ab021a259c6b08deb19c232341f48d952b05259e4c38997177657cc4b349978d765b7c1d996b692af218c488895716fa2e2c16682cf166a2c7c1f6979092af234c4318911038617c468883f512ae0b34aed4957859e4cdc3a08987059a267406a86d920c641642188a1512ae0dec8184941859a2cd2488c8d310c6244459f958711e223043f98b350dda0b444a049318dd224fa488c1c3266e34443a08d11266e261c070895901c625d482e487d8d1a53ca431c86303ae218c0e188d310fa24c43db89a5039a268a43ec40b126234444d092b5132e21f2431c98b10c6070c4698d110f6e34f465f83e9122236ca431cda110c62da44cd8db290c736840e188d310c636ca4d2c1cd184d268eb0f8bba934307344cecc152c5e2eea488c6bb18222ffa431cd111a7a0fa42f885e50d722b6c47188632c5e54844888cbe93370fbc2f486b92c4e2b6a43ec1cd10f9265e2f085e51ba926560eb893093172da40e28bfe881b0dec20648d391a6282a4c2c6e71215234e4a9842103b2073c46989850385261e39387251aad261658582cf174a4cdc60e87250bb6309c166853f0d1e39545dd495392a626140e68c24930b07844a9498187fe3ce243ec87d17c1254e6d881cf17fd234e4698953141525ce93088eba73a23aa4a9c1cf03b22c2c0e781c3266e25cc5e78bbb183a0fb4137958312a6238c3f48815015623ac613497f817e1fa24bdc39b04d525de29a86b91f2925ce3db88930a8e1eb407189752395243692c959a91a734144868db103b22da44698d0492db14f4b29496799ae566c65549618d1e0dec3bc495ba98a140a4acc0d501ae2f3a14dc29305360f624a9cbcf182a28445dd46e38a7e1b8a176c12b017a5f920e1c1c315e2072461441c383860bb40e68a7c929f1df497649478086081a4a0cb8b2b4e2c7a0e1c1dd05d901560e180549277070ca1247bb83861eea30bc1c30c2d001e0e18006914b070c45247bf83861efa3dcc1c30f7124c60e68b0a8b6b0b7c74342ed85da2b3c49885b515de24ec53182cd25162a7249dca7d0f6e332454e45b585da2b8c2f28aef0d7216d453180af2c5a564a2dac2ed15de16d45678ae3126f54c4055891c92630bb455689311267298c0e28a7c92630ab457187b70fe62a72176c2ed124f074c0e48b0a921f1ba435c8537260a1c0c1d683a9242d0bb648785b5124e07243db95310156309c5dd86bb0a561b9cb5b870307660bb445e483d984e2f3c5dd83ed107924b6254857c924f07242da95310156309c60a891d8d721794a90885d10c6481c471899b244124460558908921f07245ff490d8fe632fa469c7b7055a3682446c7252b3d16d62da888d15da07746d8488d8b6a077c0f08ace8b6b223450542ad8b6a0ab2446c8d3111a077c57786e7059a2a74485c3ed243123eeadc875e91a722340ef8aad082a0764531852915de1ba47ca8c090d762b8c3db8a9c912714fc29a8dde911b077c578488b911230940e48aec9113073c0ef8a7c910b1d4c5f8487d8e4e3a8a43cc68f24d20deca45486da93a0f62434d6e90045216e31397ad10a521163768422907b1aec408483399fe003c38447c9aade560a29cc5392cfd1b56906878488b30804aa68ea081830b2c0604127824e5b921d7c4591595070e1d781d90385178e1fb86d48387070c4bd841710790d7e936835e8acf19cc26dc4390d3910ee27881ca8523100c21d82910bc606ea24cc1650931126e04184998e1202fe05c80bf004510e6326864b1d0510d604e81972caa00d4011442384de0f8a1d7c4db09360ebc0ef8423039e23ea211c1cf0bb610d421c81e112c24cdc4b9849912b252c459e896d0156108a1d7c3af0936073c0ef88fa88770114a3795eb1d050ebe3e4849b09b620cc086812f039e10d421d89730bae159c43a8899075e1812419c435087610e467f8a0728f65f944c385d50bf602ac0d18a271116217444947c983c2126e0e1849b13f607344bd45b58f8a23c4ac3449b89b6070c422890f12f6068c99b8a2d086a16d45238cff197604344e8849b0f6e29044d7872b0ad621cc43e92070f924d8c93488328b6b070c422890f12f6068c2da4845838607244bd449b838610d421d8439145a126c4f845b5a66e16d4516483d838621b45204833937e0b3c4cb45e389f23a0a2c8c5fd0aa21ce409d858089b7070c49d81cf1239136629084da884714d4211449b8386126c51685df143d126e2eb85d9143512662f08a3e886f086c16c44238c0a244426d43b58ea222321d7c53f1301072e20185fd18ea06ec0228e9308d6195474141c3839621140e185e30342249a0e5c845086e072c4c5891c839713642f68437108a0ed441981cb03860ebc21a843b28f6043421189670936))) (q (ReplayFast.packedGroup 6 0x3545ea438387060ddc55a49ff95820df469649fba736350c3928d3a93ef1ae438149f392ce1c224f8c2e90c4a4fc24f6c5b929a5279e30c867308d612da4ecc9d90045256eae2895a93cb5cc44f1d4c5096d15a6392856893c3285c2e949db88be5f324ecca4f28cd275e01b81ba93a3006c2ac9546939f02dc4d9462d82ce18b24d9c1651365259e05b896692130b944af40bd87fe16e42ac890923f602f40a249cb80c65d8a4e4c4c90c56188c3b049c58bae1764609432f8ea60cba4e1c1652b790066301801916d60b3400c860316d607640e78afd161e14fc90f86e911e22304382868f05a22be24d6c6052f8a49ca00cc019135a0b34ad749ad80320b340e781e107fe06dc3db8c0317fa2fec29f89ad180a33fc3848cbb021a02ac5ec872b0bae180c3d896291b86226435992049367058401149ad8a66176439286b92b464c921b8c3712b3d22e6395801690f7058408f8198803326b43db860303be073c00c91e5117229bc53c8a7b0a6a4d3c4d98a8319fe043443d88c5918a3e524d9c60312ee4d3a45cd68d039e1edc3018589025a0e5ca668b3d016e26bc011811102ca14ec0ca808100c2018c14e86a30a96097c8769195224e42cc8a79081046222e200cc1cf03be1edc00c8a6f055a29e200cc1cf135a1edc99b82ed13661c2405b80191796304c60c87118e22487a00cccff023e008c0b29337039e14d400c8c21179a1ba490f88f111821c1434795bd1745006629a81cf138627145e18019243d27162ec853519fe047c08681cf138a1cacb1488971132481c43a95630ade2f142238391135e04424e2ccff021a1cac43dd6a1243e21ec47949c3855a2f4a4dfca4f07b126ce3db89ad266e570c0e789b317aa306c29a8605112e481c90f8c2e936726b499b81cf0f6e26cc5ee8c13077214fc60c49b3935a4cdc0e78535055a2f341dc8bc2935f008c47f8d768a3b147400c9586935b073c3db81e117f6261e1568bc6911702dc05485bb12111b8e29a962889db55449e1441f80ce06bc1ee87ab083e2e240e28c24883f1d94033c1af00ce36641ee85fd16e6107c99b924f09da1b8c3c5c52f14bd1b8e0d7806728a913b699b83f72a561e2c12e4067883e06bc1ee8cff023e17f43e5924f266e06943bd87ab11160e444d68067017e0a960b195df254e0b9c3af855b1b8e13b47414067835e0f7420f93370bfa493c3e587ab00ce222c1c889ad059e37341528cff021a02ac37189871bea357c6458cdf1bd237741bd81f30e561af486c878d21b9261e0e78987184e2e945dd8be1183a3054302837b0e561af4b028898935b107c1ee888b072210640d785fd0f9637349278067054a1eac67f811f034a0fdc3bd82d3135a02fc011809f07b20b6c4d781a3039e37d46af8d2119be0f9422049af984e2eec5e796cb182926b60408163043e0d441ab826b13530b9c4b1488b80ce06bc1ee87ab0bfa107c927933711160b3c3c58df51abe322c6c48de9132b0d9434794ac9127577404f83d91d56546c741861d1d29222e3c58df51abe34846128cdf1c9e36223c5c1cf184e5ebc60e87118a7e0062033c1af07ba1eac20f8cff023e37342fe87cb249e4cdc0d2877b016e008c3c5841907220b3416881632d360a8c150829d1b8e47f438886f11ca21d7c21c835700ce018444581cf1a4226a4645488b984e2e945e78be10dd2276a3c5c1af07ba107c2fe87ab249e0b34168888b1abe3484645878b1b11222e0e78ba517e22f3c3c58be0883f06bc2fe83dd0f960fdc4ca888b16e63664329841f1a5e5a8c1d182d31112097429785fd034a1dec49095dd0dae027c3549528883f06bc1ee85fd11162dcc6cc8653132a0fdcb248763059e107c663895901c225d4071889320be14ac41e441f8d661b5c354841f03922bbc57196a11559107e3b18c27110a107c5e74995835e5154445c1af07ba1eac44544ed89da18024c5c01500120512449c97501c640fa371c6e3112637d2152ccef054a3a0a4a9c6e715dd15b682480ed1f690f761ee899513150f761ee89530ada07340ee8c27177629f4688928117c1203e205880e8adb06bc67f810d12a636cc5ff81c9159e3444b0c8d3d1b521cac20b89ad0a56035437396b72be2561400886b311da12f42d785b30d1a370c43a83e10ada1114b4b49ad87ba2ffc20b8cbf1b421af4b5b43dd92a626b40e681dd184e29f46888be107ba0ddc4f249ad8f6e36cc5ff8da1135714dc3c449a584360e4cbb249a38a82115425949a18e561de24cec22124fd0eae45883aa932f1efc40449878bae17646ea4967817a008a3b9c68f2b7e5d1c3b940078fc6001a093c555024d255e05886bd051d250e375939892231c4c083855a91a71b3c364848890c71bac70f483d8ea6362a3b2c1cf03b22c2a2f4c75318c1070e46c87150ec906be0d78863035e37e446985e919c6070c6888d63107a4cdc1fa8ded1852329469282cf191e4a143a081f306f61cac86e88e58862441a469c1af1bee073c61445e9907a0b340d785e910c72e340e28c288bd306bc2f48d24907b06bc6da81cd185117a63db82ad1bc106be431883d1222234c20d81c3059e06bc2f4958f11c917a6217843111ca04d42f441af859e06bc472c957038a2eec5d28b7917c11f1e30e945c835f0b3c0e183f1072e06ba18ec5ed0c0e150442c41af863a) (q (ReplayFast.packedGroup 6 0x2cc0d7822b15ce2ba44a989b723ca29e455d841706e616bc52bc0d50ead254e059822b15d206bc5708953136f29840e28a7892a755a40868a79126f105c2b8422b816608ac57b8df715e50fbe1668ab0845702cc1158821035e1ae43a885372ea224dc5288a6f07de26dc46d88e3240e205446087a52b7e0ecc3908957059629b249bd7510a6e1ae40e295f514ae23c446095bf12a508ae059893704550dce39383e9003908ae29b8a83035e0dccafa88f1118208ac55182d125362a4a115c537045656fc1678a9292a70b3c390482195060714534422bad422aca059c8290d6602cc573882314f102ce3d58829016608ac5538821059a1b9c07080e320c203a41519010904308ac023872f1052194c3d585430dae032470e875f0d52404c808875112a508ae3d5945500ce54c402388290ca61eac2f783f70ef657742a193ed013e08ac4108a53ac920b4a410ca7d151102ce4108aa70f56011c41483f70ef602cc16680e314fa106432986b305a20a5c39083c918c650ba390ca53038a29aa059c821008e20a432987ab07ee150c36b8add0192387431586a90ebe02cc20d82cf08660c0c9ee87211c7e1b9c54848218f565154a9881a5008e20a432987ab0bde0fdc3bd95dd0a861b5c56e809f0d5216b41158a7d10422a82556c5df0ea2153cab687a88c2317bc3d58610953b0fbc1f68a5495132a045588e53159129f63b186e723ee03663a88ab481974e5c90495588167038c53e8aef150202cc55887510dda0364807905f01964e0253ec6e723ee1d4454e8a89155a29f23eec4bf0346105c3ee4ac5882e27ba2b4c54f0ad127be4f795c6956b1d4c56247898f122ad226ec4bf0dce13723c4cae5159a06e429b878914e92b9657881b9039a102c15686e715ca004434782cb14d523a6ae388e92e812faeafa875111de1f0c48a4af3ac5e2a82410c82115612ad655a8acd15e3073453c4ab583722ad454b8a750d7a208a55ac1cd15692b960e68a6e8fbb177c3ee4ad98dd212fc28f8ad8956b2a0453a8d4b14d9231e57289b5156a0ab44634ad981b25612197c8f1244623bc417832e956b2bcc5728a9f0d7a14dc05886e72d6e1c0c1d983a915b12ab628f8bea953b1d4454e4a898ea22ab21b9c75115e10d9e1b9836725a10dce5448373156938a62f58580955f0f0413d95dc8fbb153c3ee48c7859a2aba408c0b10d7a20420add5bf118e2402003c00702b5389e41482a32a6108ae0d2841b08665c44aed822b05911dce47788f10f8623043b94e2188021b3c326879c921309d420e89089c3f12ec33a84b2916722cc1bd93a49c3b02c40578a549bef0b346fb4dff815654c26fcc9670fd537de1568ab09bdb02ac35d830f273a24026f5d79f2e2205ba6f4c8970e92491a6f0c5f50e725c5a34fc5270d3d377637386a09bab0e24a5549178526245a6e0c27b1af10bd61db82f49b6b29040a24d3d9a7a22726d9cbe92d12225a6d4d3971b5136c66e6938319fd36a6b3b8bc48e6f1cdc6af4da187da1f226cdc4bf08221d5a6cbc6bd1b751cde0e781df003229b40588a810d7a14cc2ec873710be365644c86049b172efc35f8c2e9b13086c1354d79883a4cfa6bbcb0f1ae31ae45884d6391660de49d24d3d918256fa485c5330d7a56fa40bc6eb12151f9e35e85331a7a205c3f34d5f839e077c53c4beb84de104c25f86eb17d5355e301934e9a7b1764ad04d2599fe1dec1fa81a5083216b452097789a43077c9c44d05839e29b2677c1d914d1338e35e957699c310549bf4cdf8162596a4eac9d5099107fe39d813d03fd2a8e35c86bd1545335e35c86bd17813336af88afc9993105453749d58d5e0f624d2c41d134912660b084988b5b10642d649c788aa3a22322c4a113a90ce632283389147172c4e3467b8d5219ea371cee711461b8a34fc4150dda1a7c3d34cbf898e5e920ddc209008600fc0dd49d7806a275a655c6750b41323e8ac91d48d8710643614c7d807611aa4f1c9e301b526fe5be8b89011d204e40989be98d310e434d4bf197e2169a61ccc390d39318e20c894e809306440c780491365318617890709803088c6004c4d8e56308a620c633033d30e623986730b4d30a62db93ca984b16e42db85a2982b12e4259864f264d1a9630e86a49813593cbe64c018eba0d5a5f8c5570ec102462a88b8916fa02425ddc67f28252e3613b80a8971300ec01b857e96fb017c03195b496b3155c5ac4b71a78a55441ab4b6982d22dc25acc75b0e312cfe51b858095b74ef47068ada95c7169c2ab929494770f6451d88130b492b6ebae816c947f067c74984b6923743b448d8f8b0466442a48dc23d1ef9246651f891b123107a601d904281bf037c0f48239047e434a56bd0ed15ae08fc118912695af453c11a910a959f5f6c8ae41e983d24402526c619293d291e2e68a3a9483069c9654a3f92363dfa51ec05f2d1502f62a880bc9477172cbb383d8911709dc4454a33804a0fcc149950c946317d470e4a2d81aa035c5e34a2ba77a4c42513c67f0ce612e2512c1292dc9276e39d89da944715442d0806d2785287e33a85a6943714fc7ca47d18bf21f424ecc03b282d02ee4ec80bb0045286630c846a93ff019495c49f387fe47ea49cc16502c227ca364c6c929f23a0a1c1c383127227fa1c1c939070528360b581690045281e23a84b69403) (ReplayFast.packedGroup 6 0x14fc5c942c185ba0d9450741d18582175c0e8852923ca077c0e78a7a8a534bfc0e8c2c10bae17742ed85d5249e073c29481d116222c24b8486b314362c3a294c2c10baa493c0e785d90bae17742ed83bb160e2c445848397059e1f4439c8359026a27d4a91831e85830b0429495ae935b04c4044819e8a530b044d68cbb23ca14a24d6c2c1077514a60e7852903c230145d98e7b17f923ae7dc80ed20990b0616082eb05320b3cb7b8603269e14a437389ac85830b0454d88eb03a12a6e3c086031d710b0616081cf1976180c75c81d10d3e30ba160cebf039e1cdc0e797cf058214741ac8d208a3b076458442c185821fcc0e842c18ef60e5c0e797cf0a3a1d942a783f1059e34bc69082df1d623ab454d96dd032a0b040a5852910a637a4302451d839e0bac2c4851d1a420b3c1cb83f11d623ab40cf4d2183b214fc6904ebf839e3af60ec8afa9cf70fb473d8604919f233cbd94eb59d6a58a275dc24706a53ae61cb83f1059e1eb46974eb78dce24fa69ec6bd0a6634f43024eb5af8a1c1a759c08d03393ac61cb83f105be3ab4b7d4cdf99be3dcc5db4233a81e08cc9f84ead85be5a546e087889d5348e4b1b49f5946204d4b848739032a0c7c0068bf885830ff43bd82df04460b0415e82b72cc627d26e0c1a91b813a9618a944e843b08741354a258aaa2892751d40f2cda08ce34085a684230144119959504211f4630c861b0fa13a8699a901e9c0f17ec36e886e90d30afc11088689b5312348cc4d259f723d942c68fa2864300e41904bf1a16216348c9424b84960c6a53cc061011d25ae16f83f1057a24a234bc6970d3212220ffd71303fe25aa4d8d1870b1a42aa4cccbf10b451f0613d94668acb154495542998f82102430186150532077cad791e5039e2a0c53d8e87082a571c2a785710e4a23b4479810d10ea4834448947b0aca4c94b1485fb09a229e214cc1cf053122260ac973a8533180c30a81df082a571c479889111de207c3a895af0b1247943848cff14f604342eb854f11d257e4b14858f088a1c6c28c846d090a3a0c088829909622a0469293e50dd21d8c8f0402194ea29ec0108a82902f26647b246c387e21b0a3e4d2071b511f0628e8889035e32ec3b2451d8a3a0ab42044711ac5230849398ba28a3b073c28e84090f921c42187c7c1061d1f2600c839707e2205c5db81d904de2c1c65d9337025a2cf460d89b1182602acac188e3102a0a240f887c929562fb240bd4b12f9e006440b8a310dc70764371481783b22c3c40b8afa8e231474388840891d7176c7034817902e2c42388c71125fd1cde0ec8b108e23006439b83f10c0617ec388935d01563a849a788eb03be29b2475c26f11d60c3a750c1df15051c462c8860303be4d3c3888a7a8a3b0f740e781e10a3934863608b008a3b34845fd84090a3a301400c95d08a3b2fec39b8a310a3a2ff274ac5dd0bae2c22743c5db0bae308a690d5af29620eea5e7c1650f111b8e3888b088a4f149c60144099d0e07466908e9503a23a5ca589337039e2f2c5e685350f0e2f3c00c84091759076e92785bd025a06941cb83f108320b7c14d94aa83a33a546908ea103a2076c57e8ef929622f343718bca9d43073c5e34e959a423a540e78bd49d2f073c7484e95839e32ec748c1d915f93a261c681670eba0d5c34185a69d0f073c5e1415d82ba24a2742c6e70e0539de312972a85d31c5c1744e6f882a15c2653c0af015a329a736c7f3194539a63928b4e9ccf1a443824e079c0e561a732c10d0ae1381e47988911c0d398e3db8ca8907b1d4441e45938e4e1dd446588cd10fe48342c94e5f9c165b84bb844618be6118217ed59b0e5a045c17e4e5582be5d3a728ce511eee43f411d90d0801b003400481749ca73e440c290749ca3394411a82411f09394689a82331f81391e7238e51047e08c48984e51a1f208e48674e47a2be436411a9110846f391c11b823904863e0a11bd131046e3ef2727c265074d391e8af8f9104764442720d7b71f4d38fe02284669c6f01b40b74a7d977a29f45f14e2f81fe4cea716c15d06a1388e004813e8d9f1b3c39a8e829107153c4418f809c3b067418881969bfb12140884df780d606724b4c96913411fbe13787ee999309bc3a887ee95e70efc711412385ca048cae44af18a865242577c38905be5d3434e93ab0ce6214a574d1050862436a573c4171a1d2b9621c932695c32b2c03684b288471b9c2114ad9870a1a3c1a54acd802a0024b5e4a7d83e62e9a507ca0f2bce29f23e8c6cd0fa106ee20185fd2bf606ea55dcf812606556255ac7512ae659da556cdc727b1231e1c688c69557105456c4aa38a9e55b4b6b432f8dd20cbc9194a9b8f1a5afa15ac7b105692a2661c86a290370ac440d88bb24e529f61f397448e470f9c17b872b0e451fb617b87ed141d29a66e392ee936f09b4b9a9456918f0b7cb7c42c78eaa3e0443f82c68f130484098802287df17f49279619056b370c52f8d988167231c3c483ef136e0fbc55380b314ae208415a899b14a1295e2ff890687df02cc1f78ae714f2105c6fe87ab0dce0354af88ae927261d5c4768a9b0b5e48343ea8abb23ca2b84ac183ad07c60b3455543efaa6202ac0598dfd0f5612fc1568a572c5e24741f78aa094af2bdc541841714ad298606b80d514dd254e20b8cc8845712fc3768aac8167)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c6ab8d5f14de1ba42ec86a08f9b005c1668cff0f9a4cdc65d810d10d1226699b839106ae2ab4b4d4869802e006403381cf0be621a43028897240e3ac4b3b8d21179922464488b6d26b214fc00b801907ba37742ec97bb16c92246ad78cff021a073c00b92b519761edc00b801915362fea1dac3b51196233490388252c1a1e9243fd6e727925b52060c2cd018121ce13a83ff034a0b345ec812d071a52ac0128d7890d317644e2933717f5204616680168f9b1edc00b4795802e29b23b2c01703a2073c5384737802e341221ec79b08791c460e78a828dc7035c50041c38386240a360c67706ad187e45889348c07035c5e6416f80be05ba2f9c53f0a6a30620dad3a92a7206d22f4c1cf03c22f1a2d9c5b30a21175e26d82ae85330a6453845698dda1b9c5e9453b8ea217a2230c5f308c10f9e1c68eac8423009c10842fd87ce0bf2299c3f115dd14762f085688a0f1784af241c38f9a070a26fcec1265110368f28e068537009414d4409834e2422174c40919e50a66175829882130424174430f845e278a0e1c3cd03850ad60d389d082b719fc4f340118dce004200bc1cf056a005c99b8ebd039e0ad400b933702b61fcc1678e9082b70ad400b93371d82056c0e8973916f21cdc1fb830f002e0ad40ad93371d825ce45bc873707ee07442fa9625055e07cc1c8840d09be10c435185f523fe1e545788c39031e5b9a26fc7651cfe1d5487a430f8bea58941879738887f23fc9158022881b076458044079c224772157c68f055d0c3e0f9837b21a90abe0f98cf72201056e0e882b5002e4cdc5464017802e056c0e78bb882b7073c00b8bbf0a7e07445d7872b056a58a444b889b240e1f0c90f8961175a0b3c5ca4017856a005c0e8815b039e2f7c7438c2118460f9429f86bb16f2484437588b482b7073c18782b519fe047c38481d10376005c5ef8c2107ca14fc0ad8bcd04de308429f8415243e1ba440888f111e6304c91188c1112202fc15787050e220204105868712f5056e6108bdf0e1202ac15482cf116a056c3598e831b86371c26d8cf6861f005c0e7851c84bf35740f98c88802f073c00b81d10c061d0412f87250c3d097e00b81d10e820ad4187825f0c0630bc5f3853f0e5610341cd82cf17aa09bc21f81af10f6101c8dd443f87ca14fc2eb8d210c0a043444c947b116217ec4ab8c1a881b2f9c1fa92851756395c472856e880f151c162cc0d0fd202e44d7401784be0ad40e8830f037633fc6e68709021a047c1628407039e02ac2eb872b002e007c1c8840d0a6a306405c89af00ce153c504875110e6481c43f93090a0e163a206c72b1a4258a4033889902ce22c4412819d081a02345d44407839e14fc0e882b504be0c3c0dd82c50e1202ac67f810d0bae1cac690887900ce1b04b1484df112e481c90f840707360234167819d02ce2f12203ccff023e2e6c5d0839102ce126c0ce428985121acc1db97591d050b1616281cf17c90b1629f81cf19fe047c3848dcd0bae1b04b148bd7112e22741c8920711823ac41678b99058a22e2187cec1039e074415a8a8d03b20c3c3718afc861f14fc0ec872b2c52226c3e18961059e2be2162c0bf093621a495385671ed9097e08881cf03a2097c29d82b512160b141fa86030f5a54ac1dc8532858b14ec5f38be50d1a0c3a12fc1cf056a242c67f810d03a206ec29d85d71d6a181444c825f10ea2824033425f8bae33fc08687090156101c4b482c50e56226c3e1825e858b30645d0843f059e2f2a12fccff023e1c2429d80bf09321b0412f839b059e0204162801f043e09ac1ab867318d10b1621f8915178a1d24162425f84be2ea45cd8771087e0e443a492a7172d3ad667f810d0e1202ac203811f0a76175c5f28bdd0d1a10fc36080bf1d6a18142048bd70d66226c110839102c63a0c3e183570e361d2448a490b82220ad40e881cf03b2242c29d85d7161e10fc346860515fa226c3e182cf13420dec57c4737839e1cda760c1cf2f9d3afe88e917f281242aa702d181210e158c8ed4a8d839e242e0ec8afe91732f945cc890b17b91f9e5469582887f10fc0884533984622e45fb44df87ca176435e85331a7a1f9c302889910be21d426f85b31c0a22d65e682cf174515be1bd81f30d1e4374a9991628a4f0d9465942b583c215bc0f082b51b2a149c45a8eb8856b149c1dd961905693ae60e78bfa92d31cac1bd869312d249a272fc72b06ca397a54dc5d917b22ffc6018bfd0a662a6a6cbc1cf17f936560e78c049b231afc6cb452d82ce490217ac2f50511101e2ec852d088e365442f88751b210d7e1af84072f8518062ad86009caf2f9c0f98baa856b074430182b4945b07cc1bd9642930b0e4c6c44935af120a3a293c52703c215be0e78bb28a4f073c0f08c030a4e2614602452783c2149c6018a2d1d71149e1dd870919fe047c05f81e12c322ff42eb80b9021a07446018bd9181a180c16c8ebf0a4e1cac44c889b10ea1f0c2b79267088a0f7449a8111135e11d472b49358e561a344d0877106ba0d943a492a712693afe30187b1198d3ae62118bc691ef105c47b412382be048a758cbe5243e10222f9c1a90be517762ee85d9160d149e29386049cf7051c0d394328be717cc2e984c508c137a665e97811a0134862eb8a9b8c0a50d45044a1b8726364a507c37b239127d620a88428a53) (ReplayFast.packedGroup 6 0xeae00b89b485331c2420185fd034a224a014d7bf005109c62f0837283bf005cb48402980520a640ef8271178e4cdcab483ab179909c60ef8299005209c499b9569021a0ee41db80292ad2043499b841703ce326cae392590f090ede1db8028877324dc68e43b78f6e4cdc1f484b5099e344a138c1df053200a416a92b50772340a0efc2990052077c13893372ad204341f183b72ad2043499b8029243e079c47686d517710edeab4810d266e00a41db83e39cde30821dbc7b7005255a4086933707d210549bc8571182509c60ef82990052300c13894c1176509c62f883ff256a47ec1d58bfc83bf0a6421e933701a600a40ef8271096a332466d42718052077cab4811f2a6202ac1db80bf009609c21dbd569021a4cdc06981a307d2079c374937907c6333c1db844083bf4cdc1f487b703be12d46ec84cf8e4e00762f2801c896b0eacab441df8c42012ca9880b70f6e55a408f812b021a02ac99b80d307d2079c3749379176a077c6be8391087d10f614c802905aa104c2f883ff256a47ec086843d0ae236b221ec7b7256a0ee4ba88d9e87771aec35c8cbc877317c41ff91fb075704340f34299802e00a4139c7811415079e2a7896480535efc01441578dd6035c295894310c61c0c15892730e0a09cc28b86890c721b1402d88b7042d05560ac8759203100a6014933702aa17ec3f487b7181a51ec05c810d023e008c0ab821f03ce34ac68f8bd519421cac72f887919fa311c0b195bc83cf1054014815502ae087c2fd947b021a1fa405587b7266e0a646178c2303ce2f0214cc0d303461054014815502ae087c60685fb28f6047c3f480b90046012c05587b72bea23b447788f111e620bc91187f51c16302c0a58271003e33a420c839118e25e02138c1df0a82038407181f6843f1eac2974157802e00a40aa87b702ae37ec6168d29194a339a0abc017181a17eca3d811f0fd202e4011810d0f6e4cdc17581bb02ae349c5e88d1b193a1d443958e5f2bea2fac43c8cf911de343462183910f86126c10f96690ee1055e00b84150bf651ec08f810d0fd202ac3db933702ae307c6158bbd03cf487c395884307ca23b455a85b1075611020abc0d303ce10543a8872b108657d42d7894b11da23bc23688750f8615ac3b88445090e1a1c088849b147212d20aac029266e0554ab4810d02ae09c468f8bd515ce3462138c02902aa055cab4810d266e10541388c1b1a1e308a138c0d3005205540ab85f1266e0fd413895db053237cc66e96cb1bb50a6617587410e56412a138d569021a4cdc1388df31556376a138c4150e5657e455a85df06f60b4464141578f5651541f74155802e00a499b81551bca37ec6168d291be2177c37485370346105c069854f2a2a24c495188ed11e25bbc41d87db24460b4426780fb056208ec6494155802e4cdc67f810d02aa34545e88ae71a35055600b8cff021a10540aa8c171a1e307a0aac017082a33fc08680d302aa055c6eb8de30eae16bc4214155802e079c0aa8de3084633420f3c0171bde108c66c4157882a33fc0868d0f002e37bc29b89310d1e0b44642402999f600a46028d0902ae4ad416a41579b4e162c6d74029ac321c2467f810d023e02ac0e581e70346105c0f0829901a64d8c37488ed11e60f8c3fa83b70382055c01480b7155637a20f3cbfb17fa2f1c0aac5df13e900a60bb841703c20a6406993630dd2077c47983e3090623fc3fa81e704e203840718f53038240dc0aa82d7005208bc3dd42999a02343c68141df81a61ba45da81de83c336946878dac83bf034c20b93630dd223c447983e302221f6c91188c10fea079c138853d1cce03ec1588705038201d49dc8155132d07666c781d181a62aea0e7c5df1c65006612e801783c2076400b92ff002e07440e7801903be0b3cb7b8d5707720a643db87e91bda1cda1dcc2cd0ec9073e00b81d103be073c3db93890fe61cda0e7c1cf0533176c21e41cf839e0a6200cd5af002f0eec0e883b9002e0b340e78e970f02005c00c81af1d8214fc29c452985be0fcca958391295606640cf8a3302c630ca1dcc3bb1022005c3db83bb03a2073c2f981cf002e1edc95a8781003206bc2ed852918260ee43028bdd112e076c3e44529839e005c95a8529179a25dc6104529802e1e0400c8787035d0eee0e883bb0f02005c00c81af0bb64ad43db85771b2e3ae40e785350a5115de00b87b7039e2fec15685e8899b13343c14529877218144398db283a3077c0e8857719de2dbc00b82cd03be33bc00b82d1164a14a45c98b45243e1ba4949457783be1c4400b92b50f6e570c6ca8811039e30bc34f8bd483a322440e892ff002e3b042bb82cd1d2d15de29f81cf002e006458585398dd2487c47888c10e0a1a1c477881f0d4249cc29c85dd1d2a2534b9c811108da11542bb41d191221f340e845d9896e1a1c94841d19aae077c0e7879b0f2a074453883e50a7e1c242ec80b910d206ec67f810d1b9a0fdc45a889d16c222e453982dd2ac60d94b8088ed0d1a209443f81109173073c0ef879503a229c46ab8a0d059e29ac54482ae913b073c0ef8a7b0e5621e444e48b59aae14fc43480670ea24a44347889d859e5bda2ecc8690f36073c0ef82cf0bb1226e3a88c7a8bb3355c6af879514d6176469e48698f36073c0ef8a6f0fe61e523cdc2cd0032019c3db81df0f36)) (q (ReplayFast.packedGroup 6 0x4ad48fd810d03c2079e0e68bdd17be2f6c20584470bbe23a20f0cd3917b234dc69d84470bbe105c47441db803a07640ed81e1270e14640f3825f039a2f94b0e8bae84bf35a46aa89ab17cd07860ed801d2c3207840e68be5175e352c5ee425d97ce2ebcb178bdc83cf350c69c962f1945076e0ec801d0be20ffc95a91fb021a079c12e81cd03b62f9a12ed2b503c1079ea2a81d90c424ad40e581e7010612cc70f84bb00da136c4de819c83cf4ad43f580b70d9213243bd8621002a17c42c481a50c0e0eda0f0cbd91a721f7469d41d1831a0d4200fc1a5155e5c44aed83d92a3627c494c8902803b007499b802903b208acab4810d059e07440f083e90e4e079c00f836504ba3084b828ba2803f007c62f8b79059a32d212ec2dd06ca20b470541e183c230bc6118bab132a2fda0f0d5f511de20bc3e18e0b003e319c6c3868f06f626820e8d33704561d04ab4810d059e0b341c881e103a21c9c0f38c21177215bc5d141d1985e308c5d581d1178108ae99b87ab1052011c166878a83c3068cab4811f02560434a9882cf266e3314166839103c20fa439381e72bea105c4768825241a4c7c1f1897f2d2a0b6c17d87bd05f20a141bd8c3683c302acafa88ed116220940f08cdd19120f9412f837b05e90786afa88ef0f8623b443a84170ea21cacafc856b0ee22f244a585df06f6121c63c822b190500763a88589003a1d8c0f087810f5e47a20f0d7bf003a1d440f08d750a4e30120f0d61903c22ff41448be883c3149c67f811f021a58646b7801f2bea105c39588ed11de210c5f5894b10ea1f0c2ef8d6b08da15ac3b88d6d088a1a1c24d84b6803b5efc01481d904ba07843c087410f5e27ec1f485f1003a09c46018bfd17661d440f385e12b061aec467810d11c6425c9ca881509fd09c615282711b590a965f58373022217842f28e311b3d00761f483ff0f6e47ec08681e717fa00746cf425d8be2586409792b50f5e183c2e0857f27661964856873f134a0b620f0d7bf03b217c40f09619025e303c3d78dbb180a4e1c30785c10afe13c44d58da683c307840ec825d1b5e0a94384425d83c21cac12e870903b20a960dd827385b2086e014858916ea0e4c10d80bf01025a5495389a91309086e014821b16ea33fc201877b083a17c42c481a52bb62abcaee81cb07de0b244a780a12876156c2e98a1b0b3a181c9b0929709664c744c2425d8f5e5642115c0b9087d07860ec85f100520ffc31087b723f604341158c03082e0782115c2cb07fe47ec08687b704562ff45fd8b9d0ea21cac2ef837b2392572c504422b85960ffc8fd87b7045636bc6cf8c6b0a6e1d44afa837b0ee508ae08687b70e5608ac5738da6845716240d2841d07fe09d44a7969b1b8e1d7c953821f86ba07aa0ecc1d900520eac00b8d65059e31543478be303bf105c00841d9802e08ac0ec802907560b3c20d933704ba17ec3f4947b0156043410f81df04e6282a0efc0170b12077c5f98c1f05130d94395959c84e7005c1398d83190a0dec659427387ca16240ef8f2f11da22c4412827303e60a2448042739cbe260a10fc017043e2ef212ec01704ba09bec1787ad053233fa115c029059a0eaa0ecc3ab03b21e0426741d9875600a41c882cd059e4cdc0ec83ab19fe047c38483910bfa0fd4a958029305e4cdc2c481a504560a944bf422b87564cdc01483f5059a54ac3848cff023e17f4c178589034a2abcaee8c630142180210fc01718763364395837b03d71d4420b8bc883b3005c6498ce71bf645c43a0856e83a31cac43c41578f660062014c02903b234440ab81d1266e55a45e18cf1021a105c0f5857119e907ae0ec8d110052055c0e8933719e22f0c6628ceb01aa2aea0e8c02903b234440ab8ced039a2f0a0abc1d9005208ac0ab9569021a4cdc68884152b8e15c44788bdf1ab6488c069890f03d6398c6a74157805207641158157266e344410f8be71a6a07446ae421f845609bc0ec804710524cdc688821f14bd09be0ec8e270455055e6888325198a2f9c20b87511e5e35a447892230f8a23040ab422b83b23444014822b04e609bc17442738be234445ec84131cda0ffc95a91fb1cca34ea115c1d9005208ac13981d91a2200a4174c1cd0fe62eba139c1d9005209be3db8d11039a0ab45ee422b9a222f646a180d30ea208ac3f78ca284573444b0c8d3b17b2104c0d187b7045634e20edcbdf1dce4cbc28e41d9802e00a40ec82e917a2005c65d8d2923ca346c392924f0baa52c468a8b3d0156068c0e68d0703b633e455d88831f0203c444096c1241a13320edc39723ca32ec09683fb03b60b7ca558419118e562475d41d9802e00a41378273002e110425a8cbb03b230b2137c029087a1e0413784cf87ea1eb4a95426f802e00a421e84cf07f604b41c68e01295614bc38d8029099e10542f0826f24ca599a137c0292f2a09ba21ec43d07ea54ac29a8cbb0f5914d600b843d266e10542c48be31ace35643a895c701a623bc4788d65103e488c374960903d60ac40a58cad04162262220c017087a4cdc6ac8cbb1be110f6220843d002e073465d8c2c8a5f14bc0e681b7183d14be00b8daa899f005c21e8d3e896b005c69881d117c509be00b8cc11a7e09bc39296408883005c6dc8cbb1a7d10f600b934687c75f4435d86b9199d0ee602e80be876f174c2ad870f2d35) (q (ReplayFast.packedGroup 6 0x17ce00b8abc8bd3005c6b345dd802e2bb22edc01714c9175600b8af48b67005c65b45b1802e339a2d7c0171779167600b8ce48b1f005c66c458b802e2a3a2bbc017191515ae00b8c548a9f005c61d454d802e2e9a29fc017192514e600b8b368a6b005c5bf452f802e2d42293c0171909148e00b8b208a23005c63f44ff802e3242267c0171bc5133600b8b8e896b005c6f7449b802e363224ac0171859121600b8dce8883005c6b285f1093632bc0e48abf096a35842ff860f08821eac2428d691ab612541f687e6896b072400e8abe893701c40e48abe892b1d243a087531a66005c6b285f10bfe18340e48abf0722059c0e78e73033912165f284851a824cdc249c1c516a512165f28421088307346a0443dabc248ea21dc1350e7216021c0c6e708de148c1c043ef87de435221cc23f04724342202d13521fa08c48b143efa2a608d488643e39c1a57da1efc0171b7207240e28ad516de0ede2f8924f03550e063d488ef11e2207c3e285b30b1d0dae8f1939f23d10d7e2ff89ea85f71df43bf848885f30be458980b116390be605680af18690ba600b82d113690b6e00b8836858f200c81842a5802e2d0214cc5f129050a16bba88f084e71154a93878d0af9079e0f3811084e327ec0e681db83b62f7c3928be683b71c9c62641ab8356076c1d541d9934e2ec20e7c1d9191d06ae67f81ab0e1201c408f81cf017e020416c41d98e3622848ac91d6839f007403383ab035617c4ae78071054906ae00e8067034a0eac2ff85f10ef64ed403887091b9a4bf42e985570a9a02ac67f9619080614640d581d908721d0c49586b309e62484578854318d2128c29682990ec22664202818f039e09c41bb836b039a2f5a138d6b70d561d4c7cb80ed206507660ec83ab08060a1449587090be200740338aa9276907661d587090be2100c038801d00ce4ed4142892b09e617fc49086b319fe09cc0c781a50ef6373497e85d30a9a02ac08696190a3206ac13893f7058e076420281cf05b60ba4b5b86ab0ea63f0c076905685d31da447542db839a239c17441cfad6e300c6d281cf1b590a161d58cff04e6063cb0c84030e1217c400e8067034a17fc3bd93b500e2373497e85d30aae22bc0d58dc7050a0b1c3b0899906460be435582db02210be6088868d1f6203b482242f58d7a2fea16dc7531f72475c24a9186850b0eacb0c801d00ce06942ff85f10ef64ed403887091b9a4bf4307878d0e3633fc139818f06ba100c08681bb0a3206ac4f58271124211b49fb82c703b2101414282f50d56073416d42f5a4421b9c0e688f111ea1f144238511124612fc5db428585ea1aac6018d4119861d4c0d180d507ca408c8ee828515710bd691086e711e21f142888517097e03545fd42e98d560b6e5f28bbf07ca0d7a163c39305b109ce1d585f1003a019c9da819d04e612642a242a5811a0b62139c7091b9a33fc08f89af014258642fe877b034a06749ef8271897210ec25b425f89e254020f3ce4103ce46d4249917e83cf125cbcb41d9af3e031c04f8a3a836f005c53e4071836e0b340db82ed0f6e007403381d90be24ed431081652b7a01c42a2411d823a32243938c50823b1c943958c5680e300740338165002a004c08e8475010626bc070807083b30a2400b81d904be079c0db82ed0f6e00740339337127233fc38486c90ace01fc08f80b7004609c4b9f969a84e3005c1c8875d103a1bc413941d984be079c0db82ed0f6e0074033933703b21a9423582710513005c505427199fe1c242b3811f016e259c47f8a0683b30bb41ff83912a5621ec4d781d90f59097e16881b683cf06dc176801d00ce079c08f8271002e06dc14493370e8245c400e8067023a0bb43db933705a2097a144c017036e1edc00e8067127233fc384811f12ce04742a595bd0b4e01fc35180632ea6038c7df80f9238509ceba98029218e06f4829427180460384445425f802e11942a5807f0d4647148c68111090a124c8d396f11f8108ae4868f2e83cf26041ff91fb0366273c4f64071a86e01c20dbc3ab036e076e2f8801d16ee019a0dbc01d00ce0eac31083ff0be226043db81b70fd64ed42ff8c750d921dec009801d00ce06942a284c9023a11d4041815b096e10e439841d9816e1c22014c01717a20ab460b401d803a00a40ec841b2b1e32ec68887ac83b3076400e8d1102ad076665d801d8052076400e81db266e54c4ab480ab021a08ac0f387b704be2f9c5f28baf17be15c439283b32dbd097e3db822b2ad20434167933704be105c13896fd0ae2356a12fcd6918ae086e34781de83cf00a40ec81db045655a408682cf266e00740f3821b04ba285412f841704e20fb460889ef1aa509c62b88ca884bf28546b48d550d1e14dcafa928d0e0d086e5cc8c3118ae2b1462741e780520b340ed41e19ad22f9c6ae8c571a6a1a3c16341db83b607840f3801d0f6e07345f28be72c3e2eba0f3c1e103b2076c3db801d2c321c240dd81e7175e0f7c46b836b07022f5c10d8b9883cf07340f0c1db0f6e00746518bd903c2350c06a93931a81078600e81db17b207643db96190e1206ec69d87511e5e23bc40f8f8104e634b20edc1d903b607840f387af1b79079e00e961919fe04340f341e184be076c00e82712c3233fc08681e084e34eb46a18d391a8221f469b425f83b600740ec85f107fe) (ReplayFast.packedGroup 6 0x20dc291801d058a15da0d9d2a710861c2405f854d13561442092c0190ef610bc41281b3048606dc092837b0406124c10d869e824b06dc12180190ef610bc41281b3059a0dec2f9853305be0494b0b8de1057a2b3442389b8836f090c00c842f104a06cc16683c9036e1a3c0ef878a824b14cc09241b780321dec217882503660b3410181b708820ee40d988250ef600642178203059a1a8c13e8089051a3dbc0798fde84fb0064351841b104a10bc3bd848503660b3424a843f04f600643bd8203083606a41ec94991206029425a85f9099a09f43668dc506ae059c1f544cd9c1e50f225ac7eb0a8e0a348764495857e230c9d582b704421934b4c8022890b069c4b8925f1ca9110600c81b3104a1dec2178203036e0b341dc93fb00321a8c16680c90bf21dec21788250836110424280c3035209ec26284951ce612b427d88c31d3912560ce834529320b22242c03d006a067a220c825059a02749b788ff007a067a1f5c41f051a437a1dcc68f051a435a0dbc82503660b3467f801d023e019c0b38c0109b62b1c0db868f214e0ee40de902c87731c2415f892107723db21e4c77b0b3a4c0410187a90926137c67f9337003a04ac384811f0d12043425a86f112d2059c0889099135e06f404e901a8487006441282cd0836090c980859d0d12137c67f8cbb04de4cdc00e812b0e12047c22080b9021a12d437889af12d21212121c68f04850bf629781c50d3d090e0ef8242851b06dc0e2853903e614ba11bc765038a1a82102c87d040a08dc958428b8d1e004211bc2370d1e0724121d70f0d4108de0e4854c840b074c43e8823040a20940d982cd039205dc00c854d00ee0e1411b854d0a5e14e426681f319ee07c6a4c81f0846f006467f8dcd0b5e4d3c0db869f1ede33dc28485872d622b942b3899c840b00640e981c90a9a2094299877b085e06cc36a81259b8252ac16f81a5024a25ac15e805f1ed9080e1f394aa83e31b9c86d41b3904a0b340d98b05275254cca9c94bb2a9a00642179285040608140f8859d099a124c056828b022e12d4b7f97070f2907c6582954d040a52eca9c953303e208dc35d879b0a721814b7f858f05fa1cb479981170486424211bcb052a9a0814a9982370b6218143ce85f51a8a163a11bcb052a9a0814a5d95392a664ea435e82370bd21e543b996ff015a1c4408b828b9fb63f5c1218f3c846f3a6c3ce86010bea1d5c395856e840b13fc2a786bd0d76144474d853e84070b340d994bb2a664ea4582820509fe006416681b327522c14217953929761fbc1019533040a5534146853f1d360a2c2884205840a08da101cb051e1652eca9c9533004a153c3c38237032a080c183c2b706890a363c09285297654cc58281f1060e08dc1468522860f2c14a5d93a9040b0afc38041b3851206cc1f882cd0836443c26f910f040a132c064828b057714e40e285ae851714dc26586bd01620faa102d10f004a0a2c3e88e9b297e0814a9183070012368c22183d90dce0aec4a4428b8d8a071429a41b387e20b3420d867d17f238ac21981b307921ecc35981f10516137a1e4c3f11c5619f40d982cd17f2002432b86b3004a07c4b5a84950792148a24ac1c50b5e16cc24a43c98792368c448428d815a0a344588815117a238c93096310a7d16ce05697932b250a2e14596eb13050a2e347852b2d6e5c04adf83b3075216cc14588bc9123106c3e38881131e0b242d693f09117483cac9487f8db2101a43ec2b3059e208e3c1801701c2038c3cfc0d520910ace1678823056620a43d583f710fe59245e284110f3d0ace41182b3059e2f52411c87d056621fc16882cf1046222c68c86d90d7a07140e48b45156617c499b924f1a3e33d43a0872b23b5222e0e281c9168a2acca989569003a047c0d789c3017d208e43f88290d66208a43ec2b310fe0b441678ca10f56038c373897d01c24182159c2cf05a2222c43f8bad082e25f407080e30a565adc373801120c221f4159903e91170b3c43f83ed0d761b9c29596b725121c0c1d988bb117a481c4588ccd1bfe0a3a441c9c70b864ec2440c6192da121fe16882cf10fe34ac5e985ef0f5607140e48b4315624cdc65d801d15ba348c66393b490ff1e045e980e112f207140e48b43156255a499b801d025a047c2208d1d1a461cb44e1897f0e8221f436c905890fb21f464f86bf1a2d21f635d86b91931205e40b90a490f3064ca03487596621aec5c1487399ae2edc35d8c1a90db362c60c48699672338c5c0486382a2054c5fa48478b0e5bea421c523106f07142a6482f87a2009418c44bb9d5653e443641e78976079a3f7c4310fdd0c3601b80352fc906d618681b4905b4e343f98786904b10c400c48118ea20df439383b490071fcc2ce47ef9ca6062c0c38f5c8fd714ac29084ce8fcf1edc30a47dd803a04b472480668fb746d48cc8dfd22fd1f3625785448f9312b401d84688f773a0c20194af0e111ece1fe82df0f1a1ec41c4971289272f942208492802f005cba940b3802e02ca03fc01700fd1ea600b978e8f37005cb194795802e5bba3c5c01714fd1e1e00b8a9e8f07005c5e84773802e2e423b2c01716bd1d5e00b8dd68e6f005c60f4711802e37c2378c0171be91b5600b8b0c8d8b005c60b46a1802e2fca34fc01717c51a2600b8c2a8c43005c6db4605802e32b2300c0171aa1)))) (q (q (ReplayFast.packedGroup 6 0x141ebaf976888271fcc092436d8bfe01321acc7ab198e1842197c2a30db10bf63a883dc85db479c8ec876923d10ba62a18b4c8577150c5bd80ad199d0ac672180b2854b0db4696429b8b86183a11bd4f52f69083623397e708c906562938110825b023c04a8063096102de15d861500ff02dc03f82d1108502de03f80b705fa0b441bd820d0daa068c347812d07220b3409280d301c21bac0ca412d80fe068c11b812d024908360d1812500fe1a3c0e280b705fa0dec16882a9025a08dc1c880e109be141c0cad02d019a40ba096c2a9041a137c29586eb103502de03f82e9108601fc16680b7025a01fc1748163024a210c49486270346082c3a484150dd21e8c478922311820ac40789272825b0494ac388ef103e01fc17482cd072e00640968125034614cc0ae814b02ce107c0ca807f03460b3417488430d1e14cc00c982f024a0b7c20c83970f5a580c3748d4706b23c7414d8736832b210c347937d01c2137c375905282bb0b7c20c815c825b01fc17482cd108602de1528237065e068a03fc2ed0f6e01c400e812d167a0e5c1668067016e53344d989af00460654040805d0d46151c03f87eb09be40f214dc2df072210641f9921f11e2488c37484130b5a0a6c13c826d04ee245cb1c89b72d5e1e2431781bd02c619e486346a987e23752344c6a9092518860eb81b28b3b1fcc0d944df81aa035c3c1449b814e0f620d1c1a3269d0b6e3c082888347068c34481cd024a18820d1c2890d12068c16d849b0ea63cbc47684df197601c42498ce10b390b6e3b9934f05b6137a3b9d34f0ee61f7426f42db85b601c4401812485b706ac16d4773904a0eaa3b2c2a90249136625f84d88eaf0e343ee452f84d21a8a293d63f0a4e14bc7d1472d8ea22212388cb99022e2be2355cb0f17162b7c35546f18e562e1a36bd55702851b3630e97f08d7f39dc9ec422b9752321c1158c948d531c9c3958df28d3f0bec62d467babe229aa32bcb9f2be118063008657187e320a32bc6bb0d7230d2300c365187a1afc64a45b183562daa28dc5b10a3517e633594308bd305e483b45e5830a05fc83445b39ec205e47b545b1923e01149094319872a0c622c9c1dd13f5163ea1f860e8b0f427486a81831ee115de29b86e913ed15ae7ff80f72375150e05780b1036514e636689448a6b1a7470f86a28a5f122c7d84527892e36a2283c7830dd61a2227fc6e706c908d68b082352225136e8ab8181217d133e2dc94c6899b4484896858d214512d61b393a7156d125693a87ae890b445411a8404877b0ef4b2e434b86962ffa220d3ef00da2b2a1f5c6591255066e1c6819a879357ac23292371d350ee62dd9472875b27b49da43818c325d6a1b2cc1906ca072405943739b824974aee4365899e0d942498d1106e50d96267836508420edc1c0436585d6133c6d283ad14ae30646f3872706ca2e04ab49337021a37643a084170bc21f54038955511b623846698d81240e209c934839102ce1e94640819d0e92099c64743ad899e36941dc8d81198a379c60c8ddf075a2e04ab49337021a24dc6ec43ad899e36941dc8d81198a379c1d68c188773377c60c8e0b1062221c7c08dd9266e07145c043ad933e377a1c0c1d717010dce5c08365838a30620dbc37d036d0b1e2a8855902890b16252847c851b184c569860c84fb10c47c7426f8b3227242e941df8ea2351caa99234836f1d442c941b395f6073459681df0a721eac59d8b3903662ccc13781b7164d09be069921f2d5a23b41d696c4836f07345968b39082e0b3c14641b38a7217ac0d98b350bfe4ed428c826f16720b1413e8b271f2a24c40db868d00990b1659c8417051b0a2c589427d84fa0b3c596427d84de077c21087ae84df14e413781de8367077c29c81b3167609be3d5826e8367105c29c85eb0f022ce437381b30a5626ac5978b310a8227ac4418455237217043e38dd10cf5077e0ef826f839a2cb20efc1c914aa077c13786d916722cc459d86b90bca09f4ac7841b2ea22c9a13ecb3b0a722ca4393837323ea2cd40ea874084df2ce429c80471052331432986d70a862cac31586a90ec21d4c6df41df9672105c29c8e31165e17b40ef860e848746e49cf91bc83bf14e42ff8b3503671d441c0401f859a007c674868f03be2f0200fc2cd051a090c217841b03661a3c13795312ad217c499b801d023e1d0413e81af22c63b342ff93b50d4627ac73993f5003d06ce166828d048610bc249872706ca1a1c3498ccb036655a42f89337003a2efc08f8741035e0b1406a95db058d0d962498727059a06ccab485f1266e0074086874119b606bc2839163276a32e473993f484df0a341b2826f167607145e0426f8e4e09ba1b2c68f22a61a8ca4c972d22d60d94b69916686cb06dc37e854122a10a361bd84930d1e077c5d74243859a106c60381b30d1e090c6588b3b06f645943518e3101923fac66a427d8e4e1c94654424383661a3c121826f06f62372137cb29038a2eba121ce7725de4762102d66d1bee4fc20dbc873038a2cec35c8b3083672ce40e28bbe824b0a24411801910fa2094166841b040a04942c581b31306210c67f8cbb04de4cdc00e812b0e12047c2b580b90a4e15dc1b289af0e5601fca4041b380320b342a7877b085e209420d848509fe14ac37381b30e924a4491a807f11e2230438186bd0a22) (q (ReplayFast.packedGroup 6 0xec10692d52c961ecc1ee8435053703bc8cc41c781a216c40c984cf038e00ec12b8464838f1a4435181c7039a0a6c3ed41c78d461f6c2a781c7161d095e2f58256838f0a6c0e3843485370f3c2a78c6c84a717fc2678a43075907ae2dd829a81a306442d8869101a207ac3dc8e3b04a6184a3dcc54106b249c43d9d5490da30f3c349c54f1646075c63641eb81a216c40f585411c6238ec129d3870da2523a0f5d27101a21a8c21a8ff901d24112085d08501fb06b47fc40d1806a16c4348819306ba03440e681c501aa03f41ee810b0a821a845b38abb03d62d5c395838d1691042eb25946b01de40e207ec691163200d42d885ed03224ed41af83592c960f3caa440d1806a16c42f68191032605dc349838d021615041ac8ea709e2592c0498253009610d48bf908521764114894803101fa07948cc80d101de1ee43f093c0886b0f3c2a78ba88217133c9da810b07ba1d8c21a8751237a03c482647a996121ad60eb8bfc8d271a442d881910d261ea42a08ea714ce3abc93a86070e361dec1cf835d0d6a0f742d185a70b9a500a35ac7510d691ea634885b10d2617b41ae93b507ba1d4416c92750e361ad65e487750816232c35a84f28d2716c42f68193270e13c43d786928d2b26c48b946938c1e17042bf81db2b211a461db85b18d220e441c685b08d231e74412839e8bcb5544730448389061a52228c48308a1113e241844e88e3120c23841118d22044203ac0750221112e22581108893112408845318a62044229ec53d022112462488110891f123c088448d891a0442245c48b0221121e2438110892f125c08843cf8d2604420e1c3cf03850db61b6919882bb0e240ae45b38bca16ca101c38d040517e613a8aae835752840d5431987e20c622fac1771ac510ee2fa843a8a6b17d429a405780ae17e23c0c59912211d661e1882e8e63193c3e4456f8a7e5e8a25ac2eb0add0ebe00483ae86ff0bec637437585f61cc21b4c37f06ea0da4624436786ce12d45454703a8d65f040f346a1899e5b92346c64f1c7d19ee00a8e228b1f1b949d145718f6e02ca2a6c41f07ba2dcc0d745258aa2288c9e1816108c113ce5b681c5180510365fd81c516c90f860eb81cd1aee2c1a1b6d0bb0b1a475a1acc4af0a5d0ace4ea85d2850b12dc0ca85411d25056606a80d7172d03e62ff858e81971b64300870080f301e4088407b82b22a0406a807b01f2032c03340f9816603e42a0809702b254c4279882915ee1edc550807b034a17fc1b68da115d5056637380b301f21504088851900f60a1491840f980f6104419280b30f6e17c407c860d0bfe019c0b893970ec61d6447982b30fea0564aac80f1216d0ace536828b14d61fcc15940f981f201ec1928a8106b2019c0b8875902b21d8c85b435981661edc550807b0bfe4edc1ac8aeb1b422bda07cc0f901aa2a0207cca8101f20556292811081f301ec1929531016617c42a6806702e21d8c3a8815901f20554b6d8f6880f701ec37380b30f6e0fd42068a9514da105caf888f111820a2c5429649059e21f407080e32d020f840fb440d80f61b9c0598571081a19ec347852b002224fc948895314e61d2411088528ae301ec373857114e214ac3f9893f154a1a3c1678a868ae301ec37380b30f6e15c433dc57700f61b9c33d8a6b11e214ac06a88c10e064e4c3598829152515c61fa822f03e60dec94282af29322ba228ec5710a3a1c942f083a910ee570203dc0b30f6e55a408685f11502105c03d81110a9a15040338e310f562bdc2b88aeb23ca220c22a8a0481f73614088407b81661edc2419531015655a40d2852501aa1a3404a8aa115922a44351869300f638647a780fb05a6003c3ec896b101a28b455f468d81661edc55085778fe621f21b6c4e725b501365fa804d17de15dc35086b917da0db4241868c8d432fd40268bef0f02238c46086a1276e14643d48b010f6659945e247a98d421ea45fa4781ab262c043db91e517da5d5c5eb457797ea1e045d881d90aee238cac98785160247945eb4577918225b41b6962f17d90db61b686a0809b2fd435087810aee01345d8468d859a1a345e245778d421ea4580957f11c623042ff82cd178a15dc34689eb17d91ea6a9887b70f9501362f0872517ea17fc4d397b311b6238c90388c112da1ea45809531009a1f2e055891d17d91ece5fa88db240e0b345d887a9815a50b44b9468d82221a3420a80108f4721cc436479d87fa0a223cdd36d27691e56341806f0bfe49ba174cca705d103ae7f280eb1e963f3a11ac23521b51e0e3b181ce8ee7474c42591988dab47fc3079227293518560cf8e45016505f647e817d102d184608885a1253a5e12158c197056116be85f817f1f69153e34681108a6b1cbca8f41838a6a079a0bec17d03063d621f5d41707d6119a2a6c541276914fe2f783fc897317242ac8b8d004511be01292d329ea138c96d426184c21a8a077c46f022103ae07780eb1e7d01f603e8110832b12e40ca4423af0a04421fec53f15a218543b2938f0346108c67f83fd06125a6a1fec70903460ff43bd854c8847149c0e480d308461e1a2a6c1a5003210a41ec82a104da149c06996ac8a7f32ec05bcb6b082602da223c447022106ae3e581aa8a4f04943f985ae8a2315340e488430b1632eca58807f0a7e14442a78a1102490ed61be87510769) (ReplayFast.packedGroup 6 0x124e0e98b08885b1edcba88c1286c31cdc41487ab1d5e1acc1668c132d422f321accc210e6e2e8c347835917720d841b58bdf03e62de461185ef008e20a458d8cc51b8e5cfc5f794910ea643fa1b5c3f1072e34ba1b0c68f0e6e1eac6118b790d762f7c6888b090a56222a1accba3059a2f3420a828a848b147c742424381c60aa402d8665042a202442a84710b124e7a10dc5ff06d6181c121410f87e654aa003c5b1000e08ac0c8821b021d07862d384a50759043e2d88007032608ac08781e11cfe091421882c18c26555c25585c1291109161cb81932ad20e441ae82450f56011c4148e3114be0d9416689790d562e1405781c50fda309a122c7410862184c25782ec821f16c4003822b021e1a3c1b083970322091473f86f90a821294257836d035e011c4148add1b8e4b0c16680e112ea256482942458b62001c1158191043710c404c410f83c208ac0c985b1000e55a41c8835d021e2be458b840f19661d4c3d28b1f11da295c1af920d164a5d5c58e410f83c208ac04181910b62001c1c8819306ba07145cd82dd0822043c3d583f714ae17bc30986d5174a0b045d1410f9756578cb978ba3021e06ba0f0c5b1000e0e5c0c9956909260784347821a83c3001c2d881e10f560e5c24981932ad20e441ae824506c22d3c5aa96f5168d078600383970b62124c0c995690c26086c347824506c207845a7421b9732071458a41e1845612bc00383970b62124c10d81e0848b08ac00383970b620d84122835903c21be410dce7f094a15041c88191145e0bdc0418089072e064cab485ff14ae026438e8999084e10b42ac8a47149a23fc409809f05d2285480241e186c208ac0038397032216c41c8835d03c212941b685a718a6086c5f041e18c260eb43d5841f0e82078439291d486b30d6437c43618456020c00385b10322064c0878e7f05e60d841b694b306b253221b0c5eb035e107c1fb86d50c250bce25284a1299109160e28bde8457001c1cb81930b6255a40c8839106ba1a8c2708a570456141408885bb048a0bcc3a0908523aa06b40ed8ff92a9200d4b2542f3969e2d544468b46848b16c400386a309c208ac282811114ae0e5c0c981910b761d04ab4839106ba0914179872b23a90bce5ad8361170d09162d880070d46138411585050222295c1cb8193032216ec3a08245212207140ed42458b62001c35184e104561414088835d03220e440c98a57072e16ec2f280730d22076c39382f31b0e1d4c79788ef101a0912348c5b1000e1a8c270822b0a0a044452b8397032606442dd8741086247ba2f2c117210916ee2f592130aa228dc4384505845616c400384e114ae0e5c0c9956907220d742dd854f29022c5c624850518cd16ee38d9213023914164f487272a9508ae0c885b1000e0e5c270822b0bfe179400385b109c216e453b422b8926295c2ff86a32b6a169c3a086890e9208ac1e791d489c3001c0c883911cfe138400385b10a0a39fc1cb819303221a8ca35836d0bda153493881af083e1b1c1fb80470c261b546e386ef0ee513862a783cf09c23232282c0070d4616c40c883912bfa06bc73f84e10ea2475a270c4350a9e0f3c4448c64892b27b4aaf444d973a4a6c60143e3960602bc5fd439f96062fec601899b18090bde0d481a711fd087e36693f2841f125416c41c78802234ca6e41a1aabe042e2dc89ed2aa21c7204cc5ff0c26183c2529658800f1a4400380d1013203440e6821b16d903462708af881332c0c205828b161d001e08580830112034434885b10322064c3ec85e7000e02ac9a980c92baa027c0e281d7173a02642f5810f07ba068422294c309b2133c42e88610b02481c3e1871b2f620e343a88bd9141e13ca0d0c5eb038a075c5ce85832d4a15fc26784a5095e13cc4cd8c050d1e100439c836d14b60e7a087c5eb021e372204cc1d7038a02ac0d083dd038e301404c84f3254a2fa20e3c1d7133613ca0d0c6b503ae07142f381a1097e071c5ec838d17d213cc3738aa2838f12fc2f381a105ee35343f2410f8bfe530c25081c6800f1a4406887d90216020c00394c3015e14847f940078d2203443ec810b0b62064c00386b50bd615fc26784af038a075c05784f3173a1a3c7fc4007838a001a04cc0890106064c5b48a4f11fe06a40c8877b0bde10049da8a5b094a169a003c0990d2203443ec844d03ae02bc4ae8b9d041e043c08b8bd9071a2fa400385890eaa1d8c8004007871a06447ee810b010605dc1ee94cd046623fc0038fe2841f1a440c980d10fb202bc7ec41c7899e168a04cc1930b75001e04c820f000d042e06886910326071c0318093007600d410f87d90faa087c0e38063012600d434885b1032617ac5c48551267a1b44085421f838e018c04985b1043e17ac5c4855128d5087e0e380d10d2206443e48063012600d401d85050f662c1a0e3c0d10d22064c0e383e3043e08943dc8e730fa11f5635a84470b751f463e887d50fb2111c35ac1c50d691f660eb840c8fab41ec0d68fee8fa345fc3e484470f9710340e68b068f932d9c0e68b088f731a4436847b3888e3fb40749271206916eeaa08fec8a0b08940e6840d16ce111c8559271139913860e68b18843f0344348819103260d742dd85050b060f7438d86a3043e10d41f190850ef23fe446581ad240e138458145bb8b62034434881910326))) (q (ReplayFast.packedGroup 6 0x296328864f0c9619341178e7301da3edc31b8f9d1ee23ecc01984b5252e3ed204ec0a5013a140a430c6190d32218419193d50c9a0994328864f045e21a44368e731f323f2c7d08f791f4a00cc32387f90dea6092436c2671f9921a603a8869231e582c8d8486980a221a48a390e722ee191c3fc86f50cda4f4c8c883250d4921a6028960b235e452c875866b0c8e539c3fc48618d324f54325864d0ca2193c31b822f1ce6413c0768fcb1f9a3f247d08f79006612d242ecf8d2286582c8a44855ac16468a425d185233e582c7db4847a2f23e9cb05919290874fdcac648378c122162418c69902a920be81f81bd2169209e85c817f1f5d209671f8579104718643de8013258d208677a84971e0d207e410881f125e12447c74821a2823e2cb08914e903f3e2424b91448e0f3ed48dc8497125e12348e9918327d2467235dc54f0d75147e28f8a0310ca1c1a40dcfb3091a466a40ccb9d175235245d046bb8a7a1b9c94887050ea222ec4478bfe8bc317842a787250d7614f4add4817aa5a065a40ad39f0591204ea9684228ee31d44ae395710ee109361268802901f1e34aa246f18de22d52406d1d12336123c7d948038bfe503c74f871c8fe73ecc3f8d1812c22474217acbb305ea300a24dc49b0ba51fbe7d991812c16466a3f6c92f23011fae30a87cf03cd1f0687697b900663e6a308c6a50b32167c30847bd8c36117c264478790d206cc35e887487770eec66186bb1b220d923abc113022a2bfa29fd1d9092e46fa05bd189237e24bc7dd407d816e17b42a585eb00fa4d5c20c83f107125dec29f816b0eae10cc30486c503cd1d5e04a94150e43096435446c587120fc416f974d0d464a742fdc25110a514fe1c483f10a9602dc2f5807d0a7e0b7c313875d2b125c64a0a86c30c12079cba6869a8b3b42ac0c091428a9702dc0b3838d02160672291c38d05be0fc44949589033a04c4a2840b780fa02da288c9292846214a0abc5b70b72148a03ec5fb0be21d5c059853f0b7e16f40e4815713761b142d6854b0a4e0a5c14a82d100fa1442291d3650b410ed62918b6a83830ed43f881c0876b48349b487bc836f06dc0bc83b48a47167409282a905a601fc00c84310346487c478922303461ba420a85230bb601dc15480e301ae00444ee8239205e50e47c9459d824a0b442ce45f38a7a1b9c2a7893e84f318aca8d82788bbb302400785828a2b03bc8ca41278a82115409384b103ce018c04580bf00464c3405287c088271f84209851500f6177435d8283153a1b9c2958c11251229422eec7e108261fac03d86e7261223c446088210fca20a228ac41300f61774209807b016621ac0d787e10dce14ac2f98a5115064c2447688f1241a1f14abf959306b21acc28a82cd14c1145628a80fb097a271a2f9c41705160b4439045dd83660714536458ba9260492209c58b08261e1a2c5c5dd01660b6c2ea83fd24ea17cc3f0871b0dce1d4498488ef0f86283c168858a8fd701ec49947e58d6654123f0c1b9034601ec55347dd8e1a5dca3edc275083a49746da47d581661edc3ea82cd0f911f5607180e114c22a9c37390608fa3138c2bc47c981661ee63db93568f67041cb4247a997e246f23d2d04d202e163481c478585de420a1b1c34f04650a961b382a518b20d8c62542a5a74e0a923bbd03b2072122c8224773a06a40e424390448eab001c01a96468e9f1d040e74737a5c25b3c43346f99ff21b567f684871fe11b1e07088668d6b1a940e746ababc2073a2ddc751083d007600e8066879f10d41e7854f038a2c8a279c4f3039a16ea2d8c0a10b611a4602084f126a919f635a87c88cdf09ec13a80c28c431c543af4617a3ae121c8c345e58732001a2ebc6e718d916ee0eb8b0e8b63139c264450589de509a10bc66f00b6078c321802b0d4e1fe437a8a1d0e9e085a25ac1e30cd6015c35388051016185ca5c437b8bfe4b6a157c08d000d07ce004846883e30d940f88b790f0a236c90395f1174107c61b281f11b4e320c1bd880e83e30d940f88c830d1e07cc14182eb0e82376c39584b5086247bca99910683e30bac641836505061164157972d06f607cc28281f1220d14161b28c8306f607cc175872b1bb60a0c22c82af21ee07c61b2843103e1138621081dd01660edc31044d78d9a3aa226ad0a5229216348ad44d3a18205fc7dc407d816601f404a84e109a63e6c26a8f9e89a7134c26b8fa889c302cc03e809509c23d0c2688f4089c30254059807d1e8904b609681e685030a04a4e850089274c8ca43867d105510b60e4807a8823072429343618be20d821f6c1d303922c1a1b0c01d2abe019a1acc35917fa0d845dc82d1051d0d861b083ed1846530461043ed86b22ff439b88290d661eac1fb828f2c923084b758bee86c30d645fe887d051d0d66210873703ae077458483b714f50a3e147873706b229ec1db87a886b30a3c0ee8bfc851f2e8c39b836117720a3c61183f7008e1eac61083592ad2540c69796a317be371c2eb435986b2124c53d428f98420d845dc83ed17460d6453d838500ee1cdc3478b790d7653cc0e98bdf18262c24a9880ab08220a3c60e835f012a3e3ca478fc4851f1a3c1c2875115b20ecc3bb828f10322352208c35914f62e8c39b86a30a660d7c5f78c1d08222b621b0c361059a2f321b0cc2106c2308c1ac8a7b085a) (q (ReplayFast.packedGroup 6 0x197c17d400f8be255a40bb800f069617fc30784311c7227fc0d1415b8d4a056c17d87610e260aca1a5c00f00e206bc0bb817100e61d8c178c75109a5003e03c80772ad20434a9880ab00e2003c1c7838903922eac0fb81af06be2ea448e8ba083ef2e645d583e91021003eab495311c72003c0d141bb8bfe54c4ab4803d0be206942e9834b058d068e076818b2055049600e839127e9048e1448071805200646e1870918e600a438480710bfa1dec1fa81a512425774a88809f02461064603952914a5048e014801906c233fc38480712f3e17f41fa95dd013e5444b88807b0f321dec0d28eab02da0f6420d842509b607242b44071a8aa00a601487ab2a2e0492014c7ab0eca1eac0d183fd0bfa1dec1fa81a509be1b9c071802900e206ec4169021266e00740d58125086210a467f8605205e0bc482e81f70976048c21c854680e301c424280b2805310440bb87e7039200a221cc7ab07fa121441684390039121603887e688731eac41684990b1610c475944058fd2525442480b901fe4e0c011816500390f2632a8c7c858b156438e420fa7163fa20aec20f079210143d7801702ce10640ce8e49058a020c044808d02ba38b417282d300e2051a202c3910f5d0f263d6820f802e059c00c820f072202640ce420f8032005c0b380990a5a0b5a0d0c485087210120abc1a9034e008a03ec7d90f95005e00b8157012e0f2409181670bfe182410784e916e23924ada871d006e01f42e485591cf621140d5825f0a8a068405f8081103a148e2918693023a04443444523a3aa55240ed420f879215140ab8167033a0e442968123041d0686351839300a2148a0abc16702ae07542ca83aa82af0f240b381a10a920d84aaf8495032e06740ab854b0eba55f496341a182ce06842b783aa8d2746148cf848723a90f261e4859b8c2600622cac391033a15be03f83912a562bcc127858a8a4f07142934523871a1b0434d43c982ce0f24291819d0722055c9da83aa8a47059c12984e90792059c2d3812303460e3429e911e8793059c1e48b7109d30e4c00343c982ce4f141e4835707220eb43d843c9812e059c3ae859b0b2a4b1c0098009071a079c0cd819d032e0e441e484e909ee38ec1d543c98f9e119c3de8578871b1a8c028929c833720847094123802e048c66282c50335048e1c681230f5d066e00b809702ce148c3a04123802e0edc2ff838d02ce17bc3c6878f0c1a1514091819b079215bc3498dc708fa1c721e4c03b07911a4e2ac856f2c9e00d40a38e4907261d520cdc167032e14b470e86a328de55f46e392c70845048e00b85ff0bde18342a283b7012e059c091855110e2066cada872f0e6a11843ae8a4b2aa24f14244869b001248b4261820725b6380c3498e1701da39722b7c017012e059c291ce1d10da597a00bc167075601fc092852703461524154853d01c2005c071882e871b00640ea8523071a21a43a04523a7ea059c0d0407d80fa557c0b3838d16e201f49da85a70eb63a242a2856f0a461eba2b7c5390add21b60b385ff071a2dc42d185c90b4e0684744831527c20f9c1c680e30c5e093cb37462fad1e24a41e387af0d6218ba0cdc5ff071a059c09a95b516e2066a434c5ef2abd0b169db85ff02ce0e44bd593c3033a19fc162486180a21a8a42ad165228e121c8a548458f560eda418cd1100e1181642286048e971d2c49d479d81de468a2cec1811f19147e243859c8a23462442a8fba890b121486e441585be0e241f896210d510dce960851086d315d4a7d42b389360aca1a5c1a507e2106416f85ad0542027caee4299ae361b9c94741378f3a0feca9780ab053204dc8f28d11016617c40d281c903ba0a3c5ce8bfb0bbe0da4602877b06964ed40dc85190d1e12fc28f89fd2e020bd45e387db17d10d2e3ce91e51a2202cc0e4828f03ba2e741b48c050be21dec0dc8bff070a0fec0d2868f0696580420a8be906e62f1a1b4c79d1a2202cc0ee81c917f6479414783fb2a5e02ac0ee81c90bbe2e740dc86b90d1e147a152c36905491f0627180450af25d2238fc5ff0aa2522425587468d331a8c028869a8cd7462c4e091c08bbb46048e884872335140e29e853106c912d63c381c50f450eee826876b20950ce60e683bb07bd04be3d181c503921e1c09780b281cb58e42d640a592621e8a028c251252e1944418805121da0994327864d0d32186431b822f014a11f419194e90f8203948928339205240fc38f90148673015c8dc40e5900a1fec0fc914d05e23eac0769040814b20c4327869904ce211a03ad0e52c1643a2028c07500a239cc128902501da3dfa03ac0510d32186419180751ce60944890960b1efd01d6028864f04a24472028c69904ca193c3268619045e2184052832300a239cc42540519ce6193c2a486190646192c2a285ed013a194442e80511f3a3dc47d180330c8e1fe437a88a927223d9415480e480a3186419185490c0e151426586510c9e192c326861b00ea014407983391fda3b5487291730b62191c41b87f90dea22a433690ab230e17743c043398c320c8c328960b21d23fc432387f910021bd442893d50672467483e866b001e536c85740a58d32025c2a485450bda0994328864f0c9a186c11780a5209639cc7a68e59203a40d4815807500a2582c079864720723f443fc97c10b621bd49fb866d2099) (ReplayFast.packedGroup 6 0x59c4060412d803217fc34086830b5502f600c8831017a15c2060c7af0fa902f600c8831025a0b341d080c1017a2b3cb3892b902e207544c540bd859a02f43d74139aba60062060c0c1027105ce15283668273006441882cd025a0f743db80b303ba07245f4833117b1030600c812d018220c42f885ff027200dc16385a313964ed209cc01907fe574a060c01910620ffc2f88d732d0902f609680c102720b2c00c89d7106259f40478063017a1c7209cc01913ae20c416683a107060b2c047806302f9030600c8139106204b416683a1070603040be82cb02e505f61ee81710ec613520b9c019106217c40b98e212cea2a2463b8db082e700642ff877b106217c40d281f7039631dcbd5826f002648ba09cc019106204b416683a1018202cc14185f1027205cc0e593e908b6127416594c51eda4ed41d0838307ba05c43b1853b02fa454c333911682e7006409c8831025a0b341d08383018202cc14181730cc2186433a867f08e60b2c1ee817102fb05f44a391530b0e1d4431e90a91f2e445c0a98dd282e7006409c8831025a0b341d08383018202cc3bd85f102e617fc23a81c70d920ad4bbc41c7803217fc3bd85f1034a1b3c2a885351b92174c24484c70c5105ce00c883102e205ca09cc019106204b416683a10706030409c81d918d2071a0ecc019027220c41d083830cea071e2a2881e827300641ff81cb02720faa096c2cb03b233fc20e827503b204b40e38ae510660b220e3c019025a142441881d908120ffc0e381390bee5a6c036857b03ed071e00c88311b6104b60ec8dcd0032076441882cd074e0d5c2b380c1016617d41ff877b034a09d420e894f064a0a0c14487db0d9e081c09681c7054e198433c8c010d660b241ee96b11eda20640a8909f214e3d8c84c863d1ba504b600c81a503b21dec41883ff05121f6c16683a706ae159c06080b30bea102420e827512ce5154b4d857b025a05cc30396b116fa2052144ccff03b109f629082438a560d920fbc4b70845076616587b703b107c64d1801883b30064166883101660e9c3d785f522b905ce71c8f8c82472934a48407f801251fa014c0ef07b9006600c8123075601fc3c582db0baa00a40e285da80ff0eac00f83b500fe149a091c89f00320a243d8400f8246007c03d81c9023e048c00f807b00e2060cab49531007a003c0b982cf03b20e3c0f8944512aa0d5c93d81f683e3038c2b48fb483b321f416881af02e207c47b2815310c6076429e8f9483e305c41678263048505ce007809502e5060e08f8123003e01ec007818303e20254351842d086a3d9c7e2818104f907c6091801f00f607240f882630246007c03d8183059e090e07181f78ad2136a0f8c1230306007c03d85f1001e17fc30781ed886216747b241838246047cab49531007a17c40078071034a25540c182d10bfe183c306843125fa20dc2a885970f02097c211885d1f7210f43b58fb68307047c091956912aa007c03d800f039205ce35184351f61047e091801f00f617c400783f5023e0b441668173030617fc30780e30ad210c426d8a3d1f69060e03881af02e6048ca98811f052a0b34168801f00f655a401e800f07ea06940f88431084a35ec2e2830b054229042fb814503060cd40b841839af61714309856901c2038cab4810d00e20fd40d285af00c612bc25597c91d56296c0fb87a506da1a3c4bc41738246007c21641258d9a1b6a08fc123003e01ec0e48123024a01c408f81af003e01ecab4810d2a6200f400783f504860b4c0b981ed030647942024183830607da0f6d4452d165ac428483572bbe06d69cf81c2830707b40da85410772060a0dac6d90369060e22a89c703ce192c0c141ed8e82076c7db41b58f4609741bc8f9082e7048c2f881a507ea01c400795312ad2007c03d811f024a090c16981af021a00f41c48431036a07dc7188d7b0db21d9c0b985f90f461714a948333252e4c9c0f6440590b60b7c26b4243859e0e3c0f8c0e30ad2136c07f816f1f690496091801f00f6072409282cf023e007c0b8812300f6038c2b484db04c616ba0ddc15302a22fdc28e8bee824b047c00f817100e206bc091807b2ad254c401e83f50ec60bc40b9968b2d62150403187a501e21ea208fc123003e01ecab49531007a17c4007807107ea06949da85ff06be4bf43078767018e5c442148431013e047c0dd85d307b24ae42ab8eab024a0b4c11982c9252e4a5499381ce824b0b3c43e80e30dda136a08fce1502e60b3c0e480e30db21e8c2b48f26803f048cab49531007a17c403883f5034a20c41b08d11266e00749da811f085210c42ff92fd06960d7c4d78767013e1014092816703c212bc25584a52e42172c04681670e822d6436c843108520b4c9d48c010cbe1a7c92f8903003e0684300913923d6090c8d6401f85a61b64218811d0d12007c7238a150d7a07c2202c01d007a056c52383fd831a5c821a5c7410bfe10c42148837002e097c523809f1366008c0ce89c3103a018c7398522851301c43d6400f80e2003c14441a3859e0382007c00f00f60d8421881a282b71d0497e81a52bba1b642a2809f02b5068e007807b00e600742f893b506c2049430395312ad200f441893371a2201c41fa81a5033a26cc202809f0db21d0401e92fd00e61514214815b948e174c1e8802502b616842518473093a))))) (q (q (q (ReplayFast.packedGroup 6 0x324050856e8c13169c3398605852a26622ffc00b0026024a2fed07d20f2121c84245a9a2fe450c3b791848ad7121c8ec4531a23e2eec972405784ce023426582250102015ca24834a87bf0f7c6024057811a132c11280eb03f6015c787863080af023429884cb044a08bc12c90ed22f2015c9e2834a80af132c8dc8631224a40ec064805705061bda1f0c6b907c20f7c1cf453d8a56300a290c64f0a79095e14482570336002c4f043bb877640aa1e4c173035249da1d6c2950d320e3465542e983420be47ff42bb8aa216aa134c2bb0e560ba20c9c699071a287a075c3d702fa05cc1348193149a1a642fe859b07ae05f40b981930c120d0413485ff149a1a6474786d9052a0a8c07582cd051903ae259819d090203840758c7b0ed615aa0c9c3d7068209a42ff859b03ce064c0c683ad27c20f24267829504d206342d183ad0cfe0f5c0b9817d0db20b340ae86a52a7a1d821e4c3d702e607ec88f829f8a4201f2134c29f0ca6182c302826907ae05cc0be8341079236742d443c989ea181214fc60504d206641eb817306820f240be829e8c171814134819907ae05cc1a083c902fa1d0414fc609149a0a7c23e834a8c132934a48808d0d310a7e25882718b3e073a134c3d702e60d041e482950b3605f426780071cc21794157826907360a7c1388607a376461424891d48c0b067c2cd84310a2517f61eb8341055e063c1d68a270bfe17f40f345ff808a4b622fed4910736144a2fbc59b0a4e128c61245f589d22eec21645f1a46e073a245d1d32372122c8ce45ef88fa554435545eda3a6121c8ce434b869645e48b9848b22fd0d2e1a59193090e46d21a5cdfd0922466200cc34b00310b1616280188bd720c400c45db906e00622ebc8030031175638f8018849b093400c40998132006210dc21b00310bce179801885830b0400c410b821600621b0c3610031173ebd5801883c3078400c4495892a0062249c4930031049e093801889c3138400c45af8e3a006212bc257003116aea44801886f70dec00c459dabfa00622cac86b0031162e3ca80188b0f1a8400c4285850a00621afc35f003101ee03d801884a7094c00c4571905600622b7d4870031159e714801883d707ac00c454b8d16006207cc0f900310836106801883f707ec00c451b8a3600622a4c6d700310eb61d680188a8f581c00c454194ae006229ec79b0031133e267801887730ee400c4535aaae0062146c28d0031149eaaf8018876f0edc00c431d863a0062291cd7b0031147648380188a27144c00c44e990e2006226fc9eb0031135e4e38018897738ec00c44999cf20062242ce5b003110e663b8018886b38c400c442d923e0062211d21300311046ab48018808f011c00c4409afd20062202d7c900310fae688801887af4ed400c43d5998a00621e5c82900310ed6a978018875754c400c41d583aa00621cecdbd00310e0e9c3801886f32b7400c4367a72a00621a0d3b700310cce9d8801886174db400c42dba742006215ac74700310a964648018852b17fc00c42898bd60062143c7ab003109d62a08018847b183c00c42218c1a00620ecc60b0031072e3048018838f181c00c41858be200620bec5ef003105ce2f68018825b1bcc00c41018c3211a207ac1851f6501be00c85c50b7a183c2e783d70b9620dc037811f00321dec2e285bd16c501be00c85c507ae173c2e585bd0c1e20dc18e80250efe0f543be877b00de1ebc03984af0d2e39c4251863f033a067c07f81010a66059cb9380c112de101c0a38e151d8600f407a82a70c0104062e285cb2cea168470a8ec301ea14ec78a40f5847a28a2039c0190ef617142de860f07ae173c2e588370f5e0c74080812d00e610c451f80f4825b0064080877b0b8a16f430783d70b9e172c41b87af086238542558f0907961dec1e8963d2fee0a1c096835102ce06343ac86be825b1decb6786a52d4a04d49af4101803217141eb85cf0b9616f43078837094a18fc0ce848102010306b93892c817b03440eb85d680df00642e283d70b9e172c2de860f106e0c7403780bd094a12bc4c98759006e030498885a31e1200941e8831b07aa0f5c1e5877b2fee578447d40c1803202cc09685c50b7a183c1eb877b0b9650a43d782d1018104b63ac80370b8a0f2c2e5850914f2168cb47876302035fdc78440bd9c2a00642e783d70b9617142de860f063a02cc0c5863f1d8501be00c85cf07ae172c2e285bd0c1e0c74059802507aa1dec05e810100de39d2080c1851c2902f600c85cf07ae172c2e285bd0c1e0c7405988370efa1dec25784ab017a3c24b528101025a1d14b1e80190b8a16f4a20860e825b00642e283d70b9e172c2de860f063a00941ea877b054e6034a4641018ef61b64060cf0d03a61e1a05ec0b30b8a16f401283d507ae1dec2e5806f8a0e050ca1482a70392337c3d18e3c80d74b3ca054015803217c41ff91fb003201ac00a83ff04ea01bc20e8a411bf101be03582cb002a0ffc05e81a527e21894a8d82bc80d700641658831059a0ffc0d283d10796030200ac01910620b3416580bd044205cc1ce806f02fa00641ff85f123f6006405e8831002a0024037806b058e1c7200ac019002a37e2060c3a704ea257c1ec87af018217d4767401580320b2c05e82cd10620054b928559020203fc09693f1083a1024bf083410f5e) (ReplayFast.packedGroup 6 0x1dca13fc03508da015c1db867d09e6153c8bf8449089608ac8a98087045e063416290bb028e0bac12c945121de44a4bec81f88457098c115410d8cfa13cc2a78693210a158c8bf40bb852a26cc2cc83c880af00ec23492370e62005c01a846d0d4a0c9c0e74035806a021c040808d002e015c31a810d01760e6c3988469246e1ad2086c0350102015c31a808d010e02ec39884690c320edc23e810c81770d040ea85510a8a138c18e40a5838a1e1a02bc0a500ae00d4046829504c609fc18283130175082e89491d30556411205dc305011a0204a248259049e098c043822f052a0edc192818d062a05cc11e955108fa073c2d286612bc2371c2ac878d0f12027405d84f305aa153c8bf912923a60aa410591d123ae183c353874a869b19f4279807d0a9e111c8bf4347811a0a5428e82d10db212d42ee427f814a00d4127808d04fe0b3c43e80e301c21dcc1a3854f12f10d1e89182ab23490ca600f83b6864b02340438295033226cc2cb8315012e0f2218ac08d0a890c4e28e85ee860b023414a85510b560634276427f814a00d404683b7021b466407ec54f09e502f629381730a89015e01a8057011a0ee4075856f0a0645e202bc035011a0ee4075856f0a06015a052c2670069015e05e8295044203ac1a081fb00ae099c1dc856f02fa474403e836505a2029443e40bd811a0ee4075856f068207ec00b868709220d2c02b807d073614c201ac007021a02f401a81fb01d60ee42b780fd0d0e0c1413f85ff0126124468595d500720d2c8a6819920fe43b42cf834c84ff0c4c34384b10c760a54110817d0b7e16f4075859b03d2001c972911f0b3e1d0491c819905d61e2432d832521da09fc0198ad703f22004428844f0c62027c75284290a250c4e1dc80eb0ade09f2182c0bd006a04348bc80f101ee3fb49a89034840313cc1f0807c81fb043407e820122fd09fe00381991d460f9cb374201817a00d4267829504fe504410085a084ff504414a80bd006a08840be84cf021a07a400385a10b4644fc871834f044e063488d9175063e08c408e40fd852a02f401a810d099e03f407284a7049316842d181672ce9080632893f281cb03942588089052a08840be85bf0b7a166c0f48007040206644d9859f0492073c32d94d7258a548c90d925a84930ee4070823985a60a745c6420181ca08042588473052a08842df859b031a078411c82d70ec21a9438a8a332a4508e607283b901d615bc0fd823929760b3414f91b484730a54110817d0b7e16f42cd878906260c1413d93ea8403022414a822102fa16f40038e4902ba0a34166820106260f9a072c4b108e6022414a822102fa16fc2de80eb03f607a4003823902ce39240ae81e1083a1d6c1468243068e0924072831507cd09262cd87410cbe10bc34f4243883a25c43318146847303ac25883b90ade001c11c859f077215bc14a822102fa133c2eb824922a643bc8948231048509268e0914f15ae449c859832918ca317435c8c668487090c268866b218a4d448288b9b065244c211cc4cf0bae03ac00391b522a643bc89491d723a208c419589508417192432090f881fb02f401a83b9021a03ac2b784cf03f6001c00b85ff0126342c2eb95d50072066407e859f2822140c876914f224e3fd41fe41bd98c21e1207ec4cf052a1684a0e9198817b0434003805f103a018c0418061002e02f43049198817b1a1c3b99149215e44841ba81bd04722e6a01ac007017a022401a80fd1fce03a4938902a81fb001c05e8037033200d41b38089002e00e4105940f0b3e5044124827f069a03f497483fd84622c5c19591d6869b0d340d6876d20010d3611f854f164509fe1a6823f211641b4195827e869b424c837832b046209fe5cd81c5162d09261b38fe120d64ba40d690ef21ea08e41958b16841739cc01b803506ce02241e79198817b024c25284af041646640869173000e04340c6914902ce024c0f4907d04924484333823904fe3934874876d0ede46848d1919f0cb64f84a6b938524720fac8ce83cb017909fe018863b10021fec42888ad08a2120c2b1876d233e46848d193e1270a466c37d919c8493001c8a4834f0491082e04984af094a001c0cc820b2a06452431e91988417024c25290e9012609fc25280070c26082c8a44325862a528a105c4a50416448404c84a5058a23fc2d785cb0b4e001c0cc810d05ee07a4751966f069a09ec31e83fd11b1082e11f8637013212942d3810d03d2082c333862f064a42bc9dc92970c7a1bd48ce93e11156466c37d84828c27024c25284af23310ff675294a284ff129425783fd23320264252810d03d2001c309827f229218be2d785570b4e4a5411f919d06ea31943b786fb233e4f848cd437593be42ba13fc099094a0b1447f85af0aae172c2e485b90b4e0a5408682f703d2001c3ae837504fe452431e93e1285e1d0c317841d01c5184e25282c511fe16bc2ab85cb0b4e043417b81e9000e3a8cb37834d04f650bc31e914887fb129487441e9852a0a241a0855116fa2e242d583fd0125043614a810d06822df4a61410d8c26001c8a487310c2600ec8cc810d20fa06342d784cf095648dc31e410d852a184c39891990076001c086964709be07a431ec76f233d184e01d80631d15183eb9e832906564302306d1d328224672305d0ed20fe0bbc8a640c38186)) (q (ReplayFast.packedGroup 6 0x140c10b854503ce55440cd41e9843215140f44219842e15141a54217842e10c42a2821884573ee48eb848f23410866ad282890706133c4074217aa86276430a42138dca4c82108c75100fa19f42239186841f08ac8a440d18ea2185c8d4407581a2075c03a420b8dd231120cdc607237a1da48da407f833601fc966419b84161fdc04b8551052a0a240cd85d31046119c71f800904ad082e97c8463044a119430c8e8d032907d614a82890121014e42380531f3a37f47d141e986821fdc381410d86721e8a017c02f0ce6009c086875107ba1ebc07c41abac163ed2086c027005e05f408683d705f9043601383b7004e1a8c1338519005e1a1c27997010ea23adc14c83dd0a5a2fa2013c0270d45034e06983ba804f099c132810d005e189442e876b1096009c7dd82872e4e062691e95e0821b1a8c1328267033e51bc0238673008a5d2421c81af0ea200ba085c6e709e501d60e28b9c805f19cc8d0810b1f7201d4017410b9ce600be339802f23421234a0c8fb8805f19cc8de40278d4609940d5825b04ce08bc34c86750cee0e340178027234201d6b05918729e203cc800402f80a651bc03a848d21da4494bdc91bd20fe182c9a4832b0312201440391bf0ff620d40178387050604343c6888080eb05548c94053908e12344979172804f1a8c13281ab04b61a6433a802725ae07a403a40278d4609940d5825b04ce08bc34c86750cee19c41c6805328de53c401380f31fc5009e9a4832b100a201c3fd88350d46096c01380f31fc1009e351826504ce39140cf87e1045e009c10581f5070e0a0c21095070215082e17780f31fb1014e33087ef041e582c0299189223a43948c1866d03ca009c32186a70415083e33091a322e6467487491210066192435381e32692082e40287fb114a07e43a682eb083e10e46e341e98d4608bc34c86750cee198432692d703d2468c8b991210f1a192419588810506374a0f4c0270c4a582c0299189223a19b43c688050e7e22043fd82eb050607d20d5c6a304b6099c11786990cea19dc338838d1f1a217488690d52292456c8ab848d229a53c47f3821725ae4552085c6a3045e1a643308213100a1fec13382650cea19c41c680270216043438386fd103504368db914d0c860ddc0fc410b821621748a4915b22ae4554a7882171fcd042e1bb82110c861fbc052d4f101e63fea04ec03508da0a540b984df003215445c485cf0872025c05d40738dc6366c67e405b811a026425581e9013a035c02d829509be0abc16680d7031a1044064808d0836015c28e803508da03e4ac79003069e52ec052405b813201cc02b8089136609ec15782cd031a104414a85d508360aa428e84df05ee020c04680350b1210bc03783d900b60d8c10295e122b1016e02d9523258a1ad202dc6650192042cb67805b014a3f9a085c1cf063e20fa06bc08d013212ac0f4809d00e60abc166841b00ae0a5428e84df0112020c01a846d03c20b144cc8ea32d9e1a943699523003e4d4417480a50ede3f9a04ec2af05ee022401a846d02ce392400f82c50b5e051c2e5896a8133015c044803508da0a5426785a302ce0272039c08d006a11b425581e90132059c039804d01f1026604684ab03d20abc17b8089010600d4236829501320b142d78199039623fc2e485cb04f6035c11985ad003e39ea06bc2af0332023425581e90112035c00f824281af00d423682c511fe09ec0f0808d095607a415782cd0836015c14a851d09be020c08696cf0d4a0b24a919351003e083c052c6d919be0be40528e4680e7023425581e9031a059c1a7804d052a137c15782cd0822032404684ab03d2147420d80572b1e1d04a5d900304d20ba2026c18d003202244d9803508da015c04e82950a3a0abc04680730b42155c02692970e7a073a026c46d052a16842ab940b0822146428e84df0b12013415482cd04f6032405480c9039e1cf4509865b01ae19a48a9805ba5d2016c238885710164e441b7821881af458480390fb226608c417c404d81c220e406b815912f21b8c0e78e8f0472391c35c84ff22c224fc1b7804c81af03849704073806a11b400c808900ae02740e589b3052a147415782f7010602342cc96cf06c601cc363827b253e02fe20d81cb05924b24217806f0ba501ce2cc80891366015c15782f7052a01cc07485d3041e131c2d8409d852a088426784b106161a942d04057811a00d42368295095e133c1244019806a015c00c818d017e042c133803508da015c04e8019031a02fc08580d703461dca06bc03500ae027400c818d017e042c06b887c821711b435192710eaa1dcc1e780e91ff1006600c809d002e0a5428e803508da169c2d785571ef61d2412985450a322664086819300ae042c440964f2db6299c3b982cf10fa25e42a7820a82170b3416880e1079e1dcc05ed29112f1006605e809d052a147401a846d0b5e17342e48253058a042c1f581ab07ea0c3400c422ba2a6121c8a140bf82c2017c0c681fb06ce02fc2a240bd817a166a04ed419076e015c00b803508da027436f867d09e6153c782917f021a0634842855f0ac20b0c0aa846d0ee6143441d88bd0e09043657185ae813b015c01a83b7013a11b493886d10556474a04ec057045600d42368295076e021c279834d0a9e474c0b9823d04fe066408689b30f5e1e3404e82ab8a1e) (q (ReplayFast.packedGroup 6 0x150414a897f06be010c099839880871d040a38045008607dc9e2826b1eda04741e791d482630b3c95e826a824315143f540bb833e06740b2878902620fc40b3806b033604841af80bb0be1066e0d4829503ee079c2cb859f0396073c755849a826b06740b3819f024207dc2cf81cf1d56165c0b2806b052a0a240ea8c410352066c21481d4824306740b3819f1d2601140e7859902420a2409a81d5107e10a40ce89b3035201ac14a819b885e126a090c0450d4a11aa035c5bd00de0f5a017c397005e0bcc03580e10ad203542a0839701a20eec21e864d0e7a0d7c2ab827d025a128c81d406b833600be1bb8387060a038c1cb83eb005e0484739806b065904861eb817304fa46e2035c1a9033a05941bf80e10a820a54071806f00d6072c96785d30356155c1af83c3031204844bc83ba87870b4434b86d9197d048628c80e105a606245c683bb1c961b8c7088753127e1ae45f6402f81c60e5c1f5802f078639cc09043c38b76166a090c6a3072e0674090806d25d61102090c397033e04840ce86a307d612cc13a81751c1a01944a4402f84ce0b4402883c32f8200bc34d43c3833a2b840718275019203844a443878bf614ca1bfc59b01f2542424a4377860a038c8e9430581c60e5c34382f30eda455a179c0e10ad2035496f419b8ea225d2068c13501a247e41c3821903360e5c91e89ad01060bcca61830505760d3c2948940869f0e5c1f8893d12810bce068819b072e26b491e83f1026a0e1c10c91f905120f5c179893d2f322502179c0d103360e5c8fc923d010604d426785ab29660a242c0873b069e0f5c17982f705820e1c10c82cd0a52038c3cb876312821a14214810506fd066e06891f9026a0e1c0cd83dd0ea20fac13e82ab89e64a6c03a421985620abc0cc41bf949a0dfc36c419b8512149c51887ae81a30f841bb80970336034409a83c30bca066419c805f0c6a06fc0e384e325e60964b3041bf81a204d41f083c30bca0ce41bb819b013a107ca3582ab05120e0c26782cf0b02038c070871b09161ddc2b481bf043225e21f0c0d103365c2421d84ef099d0f0e09a819f072e1ebc1bb4399817614921bbc2ab026a0a241f58527112a06bc1bb83970bca205c08843778512149c44a81af0556034409a83eb247a0ce4a3581112b1e0f1412c83188557034409a82ab07321a8a155d23d04ce0ce2068c1350b56133c1e18e73026a0a242d585c1047a160c39c80d10f5d044607e829a81a30f0c09a85e50332017c18280d105761c840ba40d1826a0aec1e1946b0b5617042f283772c8e00e41f086a90ec60aac41e853b022203421f0c1350b061ce414485ab0b821ebc11e43c3826a0aec0cf819707321a8c409419b8a8a0a241ce819b2e1204d41c184cf072e5a1c2d5803b24790e1e13a8586836f1c9c1f481b686ef0f7428e81ae815b0ddc2a180ad17050dde2a18cd480df0f0c037436f874e04de09b935686cf1d44155407f83ce01fc0ca40918aa20eb4048435b8b1649bc036835a86c740044278ff0869f0a2409a964c869b468c2b591888673067c01d9646865b06745e7819e8657065425980450a410c9e50c926e864b05f41eb4323850e166a18ac1fb00390c4e2a9870d0acd031e4f980c706cd044e0898afe837b06f4be9430d8392074c5538d71160d08c61188a8b03922e72118c1cd03ba29aa048c1e704ea0c4c0fb82bb012210b42a88289052a08c426184c509ca139c186867b08ee142c1d587af03a90c3615d842d03ee4b1c3148e7707964d5a048c42d0e6615441448129026a276c2b2829504ea02441d681f7061a08c4189ce131e0e584476a430d89861314244847700450c1614481291319047e06a8602819b083416680cd0b3639cc08f856c83135cb497783970311047e351811f04bd0ba64a4825f8ad207143739578841b0b3407040a585b2241416b404f809e203402780a50fdd07be0178698814b02947d941018f821a32027c04f088a08e43f9404f809e47440f78101009e097c78597c1259a0024ba4837b09c60d020f7c04f0472462a080c04f04be07bc78581010a8a1fb48be41018fee0a54080820d001600249638a170c32118c979851a84bf3c6c76d864f11a107be0278f9f1f7a193c33a81ef1d1a119a0f7c6750c9e386c78597c1259a0c8c0048f5108d20dec2718fa928ea07ba027c04f1f650906bee82410cfe563408092c700120832120c17309c6210a027c04f05d1040641287ce809f125c8db804f0fee01a4278904701ce3fea027c497236e3c34785829508de43c4120804f051215442e984e31046119c0058009142d013e52293c52256097c7fd82950b123c34785817309c6174c9fb859723ba42f41968059100e1f8c02780e7210e411c0228101064507ce23d84790c3207ca174c6870fe10aae30b91a08553061c0c0907d26c242ba0a7ca63029e2d7213fc5512f3909a63d79709074d095e8df8fbb091a468a124c5510759090e0be8148847319d434c42339f764764b089188835746740d591828463176c11e414f82a6053c58542198a9e1dc210bccff13e61b62108c0fd0a2907a638493568337085c0cd8287149a1a640f4854508fa079a0f4c19b050e293434c82188337085c281819b0c964a7434c85450cea2934267805302fa1e341d69545083e1ea4108936119fd066e0f48e8f0432) (ReplayFast.packedGroup 6 0xf426f802f0ab6048c068891300a2058c024804d059a4dd448c81590775014600f85b90b8208f4218819f0016067407f803d0ab6034428e86a309be048ca4c84cf25ea00bc4518429003a17342e5951b00e60b4c1508056807b1874b79401f8016016c1c8801d033e106400f802f1caa0f541c381ef007a0144168825110fa0b3c1a9976b00ca01ae36c80e1080e034c3d1403d803e00bc02d8391033e07bc1c3800b003a106472a803d00cb09d40f883af028d00f602d8391003e00bc1ea819d001600740b1819f03de01940c4806b28ae1c641c38913085e06bc20c8e550246101c25a820d054e00f40a382890182226a035c42f25e24f5c15b82cd0c9e12cc0378275068a03242214065803e00bc02d839103de002c00e83d50832043ca958435077e032436c835327fe02ea02dc01f001607bc02d8275086a10c420f819f033a03fc0ba819d00ca00bc44d405b803e016c0f7800b003a01ac2cd84a9013203341b58af10796062420280bb1b464cd404f81472ca902ee25a8700813f002c00e8da3266a051cb8e4099819a0322035c00b003a10c4035819d2ebe38340ba406b8862067402d828702460624005801f003a00bc0358073859a0132035d4990016007402b405b8016007416882cf01920e6c0ce800b003a038c02bd41f05d100be005802f003a0e3413a805701c2087c16880c900e5015e0058673059e1b3434e402f8ce6002c2cd8323071a1d8c36693d90ebe39fc259841927e618ac173819f033a48b4168801d008a03fc3e3909b061610bc12d82cf129e0c6c070949d0502051c0978700803f007c33a800b005e1ed40ce404d896a101a024c30725e100be11c84a300160e6c2208239093e128c1cd8323031212141dc8675292215bc1cb800b04320066abe926e8017006400583ad03261a642cb8026801700642a0800b051203441a08551094612a4060812d0e1a10b2005c01900d600bc1cb839b00165cc4218842b084a152c2fb837f019a012441f965105a5002e00c802f07360e5c005804d2a6610c4024c35f06c2166c2fb80c909520122026c019005e0e6c21880cc805f006402b835f0a82067c02d81890246027c339802f025600f46d18407013212d2017c019013e19cc2a0835f00b6048c02b8189005e101c0c184b4805f0064026809f0ce615041af805b00ae0624254819f04fa06740b086870bd60b34106802f028d027e2a0801906be016c02b8189009a12a40cf827d033a05840b386870d3a187404f80bb0bd60b3410681470ec200be01780bd077502ee04f801900ae06740b3854106be013414a80bb030a0fac1d583f506c210a40ad40bb8032016c34e861d00ae06740b3854106be048c0c484b50ec2101a04fc01900b61a743288057033a059c102854106be048c0c4819f135a04ac01e8da3013212d47ba811d05f2402a04cc2cd00e7038c174405b86be150402d82d10db1016e168801900a20d7c02b819d0a82016c2e487810aae1a5c39e84070f460b3c07186b104da325c43e405b809a006402b819d02c2067c1af806b052a016c064803d25fa0fac0d8405b8a82006402b835f075612d416780e10e0101361af827d0a8207ec075804d05a212d48db404d8032015c0ce816706be067c13e84cf065619d4026859f01d61504a4c8189080e1804166820d02b201cc81f404d845e1a742eb86511235010e06486d90c020be47fd40198a82010c02d8019008601341b083f50bd6061404e95dd0756027c208818d000e21ec1f581a500d60a5404c8429147502662a08098809b010c2a0804d002e02660ae816701ad01360218541009a016e01a846d052a0a24068855128a6173c0c68b3e809b010c01a846d013a02641a38043000e00d4236809d0a82016c78780c9053a0b3441c87370dc625e408f81590e4a037c34781a1009a5b3c2d3405b808602ec0448083000e00d4236854100b60b3407084b9025a5b3c065c86701d21bfa02dc04300b60b4a05dc0190085026604e822509560262003c39b000d010e02183970a8210c40c181d50176076c0e28130817715040218397086207543a0859b0306032c05d8fc101e603b4804869120a902ee021839b03060e5c06594c5072210c429385b9049a15040ea87411ca2152c2cd8425085602ec03583cf093a16bc07c814b031e20fc1ec826d211a0484388828e8243071458e8b15162e2c8c59280d507d20b7420786b90381032e0998121032e010c2a081f7072202ec1cd83970bea5664a07806b001e10c421584250a961254561867f07b20ae406582cd052e0a4c15082790cbe39443808489278e2524039c4ff188a082c35c807281970324a9c8e51019504ce02181f707220e5c09085f50a82076c0e2800f02631bc43938e688243010c0fb83970a82063c2cf82bb0e8210c417640bb808605cc2188526808701ac14a819f033a059402180d107e21e24090817306be0f242938597017607dc1e28236824304c402180d10242067c14281f729fe5e8405d97ca8263010c068812108e606742cf859707d6059c0b2819f0a820a540e7831702623a7c7b68133026b2be45d58ba913362e82099c1c5162e2c7459180d51b35010e021819d033e03fc0358541052a1d0409983ab062a17ac09592fd03621e040e741338e8203fc0a3804504e207da021c135033a05940cf80ff00d6)))) (q (q (ReplayFast.packedGroup 6 0x106c12f8d2f0b2a0384071804d28ca08d2026c15915f22e840578fd480871e241fc402780320034143800707ee10cc20d80e1001600741e58e4b244e099c046946b00ad0066005801d003209d4013804307b60fcc25a804d0a8602b466f8c1106c9013606490028087009c00c800d000e023469782cd2a56002c0d7801d01c61d8c021403b877e5a4a013c01904ea003417b806f000e10a421781c7039600ec02682b3079a009c47f8a41020a0662013c1c700de003400c82f7085210bc13a81cb0076013415985d3004e12bc044800b003a001c00d80a100a2051c18480ca80a3071c037800d00320bdc214842f04ea072c01d804d05660f34257800b000e06644a085ad06921d3a026c00d011a0bdc003800b009a23fc2ad8051265901360818107033100ee2178429001a006404682f700de01342aa803b11fe0f64028c27704f60b4a026c0d1004e072c0e3800d0032129425582f70106002c0d7806f0ba616ac2be818d0c661afc050806480770f340688027085e003400c84af04ea023417b800b035e01bc00e80070b92155408488ff01520324166829d009a15d401d88d9039d0136071800b001a007400381990692010e12f8a208077038c2ba804d03420fbc12f876f23a5009e0e3842f0852003400c84af04ea023417b808300de002c00e800705720f6407082c3266a0b3415f80bf0db21c5c2ad80d108b212d472380428033009c2a2801900160034a35801d00e600ec04f800b004e1964366809280774a5c005800d28d6009c00e8007059e0b3453380570076117ca7a865929860ce4a28957d1206529200cc00b001a009ca35801d000e0064028807300d60b3c166822314ce015ca619695254e19e4481406b813e00ec23480d11cee219c071806a813f038c3b9806b84be25e42a791d280a300640058027035e01443b1806a8133106c33782c880a300340058027000e0144167833928de1d8c049c00d000e073a028c00d00765144005946b01c61ca200cc00b001a009ca3581af003a0064028806b0076237c1b1805f01260b3c071825f1ff901ae006800b28d60d9a028c545001a01cc005946b004e0074003939f0ec61d7c9ec841900d6015c273970300a20b2412f85ed0b5101ae173803b08d251440e883128033003403980270a8a02ac006800b01320064a35800700ae00ec23484e309de514402880a9273e00343588489062618cc04082d308360b22028c00b078e0f041e984330ebe1c4c18e401980160034a358027000e0fcc028806b0d96015c244803b09c613bc3898019054e0ef41e9831d086502660068027000e026407492e081330034039c1a324e1009e006800b28d22184013942080d7003416682d1257d01961b180e90f49015e3b980e90df1014600582cd24f500be6e5953f149a00ba026c15910cd012612f848a805f1d7c0e7401fa5ca1afc88f400d803e003401784310466002c017800d0862166c2a28e7f07220e6c1cb801f09de53141e5804928de39dc0cb847f25ee08ac06d853a809300bc218800b1cfe007c176402f801a002c00e801f033e067407f952d032a07dc2a284e309e251bc0228173003200bc0a383f1046e5f2c0e389f8805f007c005800d033a54b40fb819f0ae606542a2806f01fe00bc0e3804908c100be017800d003e002c00e83cf23b10126006801f00160674a9681f7033e51bc0b18782805f007c005800d033a54b40fb819f032a151427184f1008a0064a3782cf04d608b40e7401982e61974a7a80d12a26256a006c00b003a007c00c819503ee09d40068431085e071c0e58a3f033e067402280ff005e051c22d804904120b444f24049803e00640fb800d0862067c005801d033a03fc022819504ea10bc0e381cb147e00bc0a3857308520a1c0378783087e06a42bc82b328520284053883f080e0a9c25a402f80160344a7f846b0636105430d89f90992004c0ba400d803e00640ca827503ee003406883972b1e53fc51f97a0801b07ac00f8019032a09d40fb800b003a00341c8810f2a5628fc0cf819d01924a841e0804502be10fc05480e1059e0afc7b682f90dfd00360058763003e00640ca8275001a0e6c51f81ce801b152c00f8019032a09d403781f700160074017819f032e10ac212800d05da410c02483cb0e5e5ca41ec86ad0f2501260fb819505da19640a584250856152c0378e772ed60cfc1ec826d032a09d41878121026900be00f828505d90066005801d003e00bc2cd8435093a01241cb839100a2086402b804d2a363aac31284050031015e0058e7e809b1094215854b0b3601bc1ec82b9009a49bc706957d080a015ca9f805b26861c0417482cd025d016e315976e80af0f2c35685e2809b10942cd806f0a96188c02684051cee1e4c1e5405187220e5c005801f031e01b4240926f02ea041c2d5804d9b8e0bb2024c02f0016492c0cf819d01fe01b4240817508320d4c1df952a805f002c218819d00da49bc240819f01fe0a1c9258175003e214c73b81ce803f007c2dc800b0b8208f4017876300920b3c43e82d1086206740cf88a301fe133c28e817500d601b413a81ee805f0124167887d05a2007c2dc85c1047a10c40ce800b033e228c267851d02c64bac01781ef09be01aa024c01f0b72170411e8431033a002c0cf88a301fe10bc267801d0a3a17342e586a325ea) (q (ReplayFast.packedGroup 6 0x154414a948507e20a2423a835f093a0ac4216813d28260c24011841903520aca056c3f101a21d8c494838905be50ac34094450c5607fa055c287112902a61db840c814b098c42080a4814f029c041800702f202a40a9815103a62c0403881bb17ee47940db8bd68153019c0e9814e814f001c0b887632181028602b8112813f5c940b7409da592174a04dc2890aa226fa04ccf6d0461024e0e38028811333ec9ab40878fc2055452c407f8a8a01fa040c08b010a008a039c55102ee01e42a781f5075a3ec2034c4bf0b090166847818722c1013e13f85ae80570034252859a801b0164027800d005600640598173047a0d3414a946a800b00140154059805605dc9e88177009e166c006802b2186016401b89cb0302215202cd0c3030217a2027c02b0032506a006c59b005600340158645244e0e740b9823d052a1e742a6402b8056095c05b80730a7e3eea015c097218602041198f171f76476424791a3010e47a42a284e309de13c49e2804f200644bc11d8059100a1fec01580e721ee413c204837b00d1021e7dd848f23463c5c04b8240810302042368511010e16cca3780452e92173c0448064810f02040c98087011301541c691e8810f0f74041c0070825020611c91a280e74b34be0800909325d2202ed3f7250501562c690c2809700a40f9946b046500d60c281a507fe1f6c4f9403380da1f5a018d41b000100b67838ee3091e384a014c79d07b900061a581f700d60f74002820f0002009c04a822f04b207dc013941500c22554002820f005200c401694091d7e121c8904031a15e121c855402d900a1fec0fb8005041e25540148027282a004c01b802d0daa1adc2ee80ef0c7207dc0139415006e45cc77190e9006639f432381f923460a0c34982eb2f064bf44c58575063900b640287fb109a20240fb8027282a01743b980610096026c0779173224243a431d802d03ca07e43df82eb029a262c38580b2805307dc013941500ba1dcc030804b21de46648bf90bb2252078c324803311522014404884d0ff639f40fc828305d6262c2ae8453099602ccbc1814d0df2026c3df4005806a4f42000c06b07ba000414d40038aaa16aa000c07300d607dc040802922e6020c87481e3262a0bbc11f87f90ffa1ffc37a87d30fbe0154857805f010e448433380010daa59ac00e80fc800300c40d680010232111c0018005042a262405a408783ee093c04a801d079d015637a9173006207dca0491212e06093c37c82d7057e1dcc04d805481070d740fb825900722922014c06b005101ce0fb817727a201cc1074081a0f2121c83e406b83ee001c20993d1041e01ac039c1870bf901ae0fb800727a2083c2098955030242ec28f82a880cb0f7402381ae80af045408b8a5080a70d5c8508af3036900fe13a82db007e030a028d443074d0136218823c80930ed49ab40438546523a01ec4b300a500eeb8c9414806b064400c4027831a00660038019011a0edc03a8007076e13cc013809d0d1e001ca8783dc804f001c1db829f004e001c1db84f30032023403a868f055e066401a84a5007607841b683dc8077006404680070e920edc1554035855e023404192e5223e540c7498ad722f61a04072944a804f001c00c8089011a12bca5b803d099e16bc1ee827d12c61ea200cc01908da00d4a354019800e00642a2809d07ba007408880190a8a027400e800707ba00340e380970d0e14bc9ea94470d3209841c68199045e021c04082550cc205ec71a84d5020213cc34a80ef0c9218341ba84cd23421bac370874d1275007e27185d30fa22a6200cc2530032001c1ee8315071a007a00cc00704a60f740aa87a8801b0d8400380190b36146413a807d09e600346a588e70d6608040be91ff08021382006c59b003200340468275094a001c1b0810b00fa13cc1ee8361000e26ac1cf83e302fa009c06484012b65009e0be8363004e404420088f8804f001c16c4019801a51ac00c401f82aa084200cc00707ba03bc003836101fa0f743a891b3071a46aa006c0350a4e11b4612400b804613142a240078032002c006801d000e099c04682cf28d6038c024400780160064191801d004e0b3401d80cf01e203a40268043059a00642cd842f06460034003800b25ca447c00f939f03864f64068838080871a8ca4c8042809b1b6406484b51fed010e0068089095a00641dc800b003a137c2b88c291186026201dc027059a00642cd842f08520c8c1dc800d000e00ec13e8173044217142e38043009a1a8c25696d31851013697081cf00ba0ae4039935107b20a949868457277d010e00c800d007609f40b982210b8a0ee401382cd092603dc2cd842f0646002c00387630d9a080c9f9935f10ce5b6c37f403b804e0b3400c859b085e10a4191800b001a001c81d805d0572130403993510076010c3b186cd129e548c9f9875f0962220425d8415003d010e005800d000e00641918027059a166c81d805d26a200ec99a8da300e6107c1dc87a9031a0d3ca5d90ed25ca5cb425681bd0ae2285443f403ba8d24a0c9724027801600642cd841f003a097c01380f112f20564939928d2611009e005801d04be038407190488033002c006801d000e006414383d507960fdc0f5803b09ea392c21983c70836038c07080a9004e34bcab385950b3a1f34041804304be1e7c14383f70866) (ReplayFast.packedGroup 6 0x131c036401f8f6604b2002c005003d026e002809a816b001442c404d800a0132054c00507910296002972081470014159409d800a152204cc0050a69024e002828c811300142914087800a147203dc0050b4901b600285d280d7001411e405d800a076202ac00509820272029c7e115aa4e4c54b4051980a300c00e8bfa809f069492e80148097001415a404982d6046a022c3890d8a454c0c0818b030e42ec7d889552109010e1af854e8083001426f403d800a0cca01ac005008213dc0624033861a02ca018c00710b5009e01396ba805b05f447c402b800e02a2014c70f06d1008e003807a804326ac581401d8dce14dc35c96b707524c1200cc423085a117424e93a3009d0016002800f000a0a5400c801d05a2020c0e985770365007614a80050106074c0e48007003a2a9cb8f8af8803b003c00240198ea20a54002808300ce249a004c24f125100160028009052a00741ee810b0ea2006429e821a8033075c0028009052a00741ee8b0f0ea21b9c295821a802300640ce4009852a001400e83dd09e6042c06a81cd038a2ed45ab852b01aa105cb4e92210cae02a4478814b0f8a006407d8517033a09d42368393182a46e2002c00500120082002c005001303540044005801200a4b3c80110012001460581c90296008c3e48437052a014a009d4d51b2622ca008c0e1057e004414a8ea1019e002400283dd06ae072406c8f2f11e61fd4aac80128043002414a83dd037207243738bb5002707345604011852a3a846d180e1000a1d8c366841d296a4284579968f0c4219cc00882cb04123624b6d804880230a5400287631d420384a5a90a10c4219cc20e968f0d9a368cb588207013100269ab829507ba1d440048c030a7a1b9c10d40098012102c14a83dd037207741458011016600840118a6b0d0e049c2a740098816001414a83dd0b6e06e40ee87090a560a2c47380110166008c53597bf0d661a1c2a78275017229c4614910f10de028c10e4005a6ae00140048013052a00143d794010095004e14a82910026071c38180310079004e2cd8cc7073900260048005002600ac1c1870909f226f2015c00904ea00ac20183ff0db100ae2db800904ea085c0e38005052a0f741da832f2d4636646d88dc729f2262c0a4926f00a9004e1d3801304ea04da009c009074e0fec1da80430b350026004829502e20cd419d85c70b8a004c1c58050802700140048013005616dc14a86e5261e05c419d8ea107ba0e9c9c1813913e60f0405b827505aa2d2c36f803300421f840e6802c80671d042c991cd01e2418a015c0050012004c0e3838280275a7c6d84009800a0a541ee85c30b6e002413a84fd09f6140400987af19fe100cb4f8e83115e05144c583a1074e1f746e39299266a49bcb9b87a900d6008a009c435001302cc14a83dd0012004c0e3807f005601543b1939f067a0292009c36f00260e2c002826304ca0a5415889bd032a262c0228326802702cc1d0969f04c609f43d78826801300142e285b701c24cd46d192450ece00d416583a4800b004c002859b0012098c13440098b8216dc2e180130b3600241c1827304fa001414a83dd0b8e171498c87910afa159c25093610f521d8c19e833714b64d5c2fc87ba8027002400285b70b82071c25582c10afa098c43c4009a7a200160198009038e001400481c700660222004c00900da00cc0f3801308aa02cc2698029852a0bf2009c29507ba0bc40ca829528b6079c1c1808727f207a2004c06d052a1d8c19e8337005206540f3958d08aa06542e185c70b6e171402e800900264d5c1c180b50e1100a614a85b70b8200a4ac6867f093a4f642be4029852a071c0198029011309d403f80b280db00cc14a85b70b8201b4049808928ee19cc9d7857c8127128c11c4089838e0a5402a83dc80db0a5403686cd1d0101b6019829507ba01b405980890f5207c40aa40898b6e170411c93e9012615f2036c29507ba00cc2db85c100da08e49f4857d0112024e2e184d7263210d2036c7a9007a09f422a80791a4900ce14a8171068601b401981c7052a0f74044c27d0ea246f2019c03300da16dc2e0859b0a8a12a42be857f0622393a036c29502e20cec19a8343006601b414a867506b501b601981f1280100ce14a806d00661154a968093032901b614a86e50b6e02240e3819500da38dc3eb801b018e4d5a044c033052a05c41a1808905d900ce14a85b70b8215fc01981f6811302cc2bd935719fe022202ad1a300aa47a205bc2951bd502d62e385c51d3102262db89f3042e043407a909480ff430c0bf8fba80d707740e4853c805b2b5453a92a9152d008e04480b2803f0a2404183891c8a02d415a806f0ba616b435780230d8a01ac00f807e804707c4264400b8512034414a834100de02dc05d8023005a002c1af92b9002609bc511400b8aa20a2414a85d301fe02f4511800a817b0a5435286110fa2119a016c023016e02ec06889ff2b2e02f4124802c817b0d7c9a98e24804702dc05d8341052a07542a882890576108c39d80bd0352069c2e88023144601b4a0986230ce6141401684d7009a185205ec06f07e20a242e984e30c2a109c18182b2817703449de40b7868201bc2a8829507e20a241c4841905be02dc5068565027a185205bc1a9093502d62a985730ebe19cc0fb40af868201bc27485cf0cfe))) (q (ReplayFast.packedGroup 6 0xc240e74009801205dc04e8013801e0032004c00d001e026400681772e32002436192b8801301fc001c0030036007c00980150012022c0bb938302860b1c0c280a507ad000e006800f001a00241ca83f10036005400f80130116000c0238177004e4c44bce82e1058a0084052807b27ce0c6c2398645094e447c13e87610f8e00fa00dc01500260024042800d000605dc00d839500560c7a00fc02900260d64004800d0006011c032800f003e00b40e98aff13a62c42016c3f10b6a010a00fc00d0012003c009800302ee4d8400f814307e20084021401f84c60022009c003002a007c00a8009010a000c0bb801326c203fc95c842d16b2116c25080490871004e009804a80430b7c1258928802700a400a84af0006002400684ab085a010c1c781cf04ea011c16880ad005e1e8c12e837d22a90026006800302ee5c94004809b013e004c0108037001e04fa010c0150012000c00fca350095004e021801f12520184b2b400982ee5c940068003002a002400980211322010cb4281e08043002400d40138012004c001800d0036007e4c88042803700a4006841106b2000c02381770035004e014800d001210441ac8003008e05dc009801b83b60284844401382ee5c94006800900062644b4283f1002a004c01c8321063e0b8c3b084730b5e16e402640138d4a05dcb929685002a002404780630c0a01040148359001a000c023841102ee11ac52680331c0900260bb9725001a00dc0078140800700340bb80130006007c00497250136006c2848037028229e403889292d9d006e0bb80030012026c009801f001a00d491c865b0d525b3a004c029003e005400180130e1a00340bb802100121cec0168049003604a41708a252baa02e401dc6d9007501262a88289010a022c0ab80810092122417d80b6809311cc3ae816d0b9d00b609d8410801300340078013004248e432d800d003e005435286a9011605dc9888008804300a4006801f07e2004c143802d059e15a48f1401f802a000c009800d02ee007c144809b0aa2008404585ab00920a1c006800f02ee000c00a800d0026007c04d8e770e1a0a242a8808b004216ac3b0838f08324e8c453824f06a1012600a81770a8e02249d180a48007004c00186bf006b021c0064021895642b4143805c800700a400a8021001a004c3b184190e1a05dc05582df0e760e24a15892902de027c9b0801b034e15540018a25082202e43ac81bf006a00ee66f87a31ff5008600680130ec61c3400f8021285624a2010c00d0026007c3b1817700be4d8401586a8803f371c0284013801a05dc00f80430832004c0b786e5013e0b941c7944506a5004e009800d003e010c31380870e81004e006801f00860a2400986270042069403884110756016c025806f0aea16c40364021803e004c144806b001a010c3138177050e107c73b805b0dde2a9c3738a20802700540bb816f26c2004c001401f802a007c21c84a50095007e00a8177004200ec19284a5003e169a01dc021002a1d040f0800d02ee017c95d92b92cfa00ac18c4021802a003402480210e82189c0b4800d07120fc40bb800f0056009ca554021802a003403883cb064a194c25285a7025a05a438780270e8613d43544015801a05dc04a82d104c6093c13380210832005497383572eca084c0fa81cf0e82371c1e5853906f10056014802102ee025412c800d001e013c0fa875d00761aa40288047002a014e0e98afe80a31d04a7c83f7050e090a027c00d02ee0254167821324f600a40068177012a0b3c2b4826309b50086014800d02ee0254167804303ea15a4071800d001e05dc01d809504ce098c010854f00b1010e05380290e5900860bb8aa6802b00a40bb803b06b20bac02b872b0e824222009c4ab00950036014801303ba300c006803d00e61aea006c02903ba2fec00681d31606004c010859117b2010c00a8986808700a45fd8c0317660bd41f296b7048a0ecc05d88bc804300a40ee81d31606004c8f2802907ba07745fd8c030a6e00343bd81d316062f641be833117d200840278bc7118a2ad2010c0290ea2300c5fd8bb305ea0f9401088ed246900860148c031162255c1d98e6a801b00a40ee805100521ebc0ee8c03002605dc21a807900e600341098fba802700a4010801303ba0142010c1770f7200a41ac801302ee07740dc83df008217845d9401380520774601801317f60d642ef802117660bd4058824510ca5482010c02903ba004c0108043178e300c5fd85370ef6013c5f4875305961132021c029055a2fea010c01303a607745b2802116d9004e009817726ad004e0ee802902ee0d640298067017a1c6c009837117d1004e009802918061b9c29e80430e09004e01480bd0e36300c37388bb117e481c3e187a1243e1d245e3835f1b9a1b742a78a0d0ef20d7400940bd8052300c3738e8324ea1acc5d995052d6e22f41d983a90c3d014e0148c030dce077c98488f11182014c38d87e51d05014e0148c030dce4c2447787c30ea206043ba402b84b235fa014c1c500a617cc0e68053039200a406a841709ba00ac0598a5d06be020a015c0410055014e0e480290fc2001c2794029865206940c280d50392073401187e101661f2429588f7082e1b9c02984bd127e1dec67f96b700da153c359835f00523a0a05dc8b112ad02e60fe8318816f) (q (ReplayFast.packedGroup 5 0xec43914005800600a40038545000200243a9875107ba005c0058be880030004003851901661f8413a80048013001c0008029000600240eb800b01660ca42798b0708160ab46a5828b15fa138416580748017146413a800100160ca43f080058a9e0012005c00309e603f414c40098052000c28c8c03001215140008003005229d41948b0300fa179c1f18c030a3211340859235011a23b4478885f0f8a1364034844508da1762004c2750a9e4a42003c00301250016001800100521f8414c8a748007000400380b30082000400280070fc2000c35193d50dce002482440038002001c3f0854f000a000c04a904500130b3c53040038002001c00287e10a9e000c7d8904501ce3fe2002c0010052001c3f080cf01c2021c5419393059a29b2001c0030002173400380b30fc2020c1af854f075a3c1a001c0290002001c3f0852b004629440018359010e2a0cabf86e711b64a249038a6d0f4e0b344a940038002001c059803d0002020c2a88007016605cc0fa809109d602d2000c029000a00340008411000605dc721808700162b6c01d80290012000c0008e45000a390c0bb81710b7209342df800d0862109420882d107460bfc0e980dd15f1002e0b98008800b001414480098002000c006804d1c890016014800506b20034000841100060024005800f071e074c5878aff15f21a3c39580771ebe29a47ad400f80520d640009073001700a4006800108221d5a004c005001a1064000800307e226441c486a905be1d6400595e12b120d544298247001208a403b8e090579002e005800c800b00341ae8385000a0024005c2870d85002601482df001a0fc400094ab08225624429824703a62be2002c02906fa0034000841100a50006009800f001a000c0058079012e002409e8021008600c41b986c50d9a000423385730152384c002400980520d64014800b0026003c0068009050e05dc0e98aa71622153c392804506e22c02005c013001a003c1f88009050e000c0bb801906be002cb8c89250886007c7178a2b262210641c482df2e26005411383868017000c006800b015d0066014800d00120a1c0078019002605dc00d803d03a62a9c1f6801d1621006e0068009001e010c01886cd05be0e2400983f1050e05dcb8c92390fae0c6c4949263048e497ca54401987e20f442de802500de012c1eb804307120494018400f801a003c00d800d00120a1c0018177028619ec14483410aa201bc010803d0032141c02a953f00661c02010c17700e62a9a00dc01b0012007e006801f086238e200fc00303da003200dc00d02ee003c2c7401586be12dc0f3859f0b2e072c03780a30602) (ReplayFast.packedGroup 2 0x300520004194800700121d2400282750ea61d441ee84f300fa0ab4005840b03ae0a2c5808af915fa059c50d400b800600a40008329000e001413a807d055a13cc004875107ba1d4c3a48be916060f8c5e381670c5a286c274801117b22e741ac835d0516)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37810 : (runProg 6 (evenMask 217) (s37810,get4 s37810 0) p37810).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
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
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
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
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 51] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [54, 63] [12] 0 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [58, 63] [12] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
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
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h39 h44 h60 h63 h64 h72 h79 h80 h88 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u39 Z2396 39) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s37810 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3495,(R (R Z7020 u44 44) u108 108),(R u1 Z5 1)⟩,⟨Z930,(R Z4539 u120 120),Z930,Z930⟩,⟨(R u93 Z1535 93),(R Z5263 u79 79),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u127 127),Z5964,(R (R (R Z2433 u79 79) u103 103) u127 127),(R (R (R Z2433 u79 79) u103 103) u127 127)⟩⟩,⟨⟨Z175,Z3718,Z7266,Z175⟩,⟨Z1091,(R (R Z4933 u79 79) u120 120),Z1091,Z1091⟩,⟨(R Z1817 u103 103),(R Z5386 u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2616 113),Z6278,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4068,(R Z7556 u64 64),(R u65 Z440 65)⟩,⟨Z1336,(R Z5061 u79 79),Z1336,Z1336⟩,⟨Z1974,Z5533,Z1974,Z1974⟩,⟨Z2852,Z6620,Z2852,Z2852⟩⟩,⟨⟨(R u16 Z571 16),(R (R Z4239 u79 79) u120 120),(R (R Z7749 u44 44) u108 108),(R u16 Z571 16)⟩,⟨(R u60 Z1431 60),(R Z5161 u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R Z2185 u108 108),(R Z5676 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3158,Z6812,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3543,Z7091,(R u65 Z32 65)⟩,⟨Z979,Z4604,Z979,Z979⟩,⟨Z1606,(R (R Z5294 u79 79) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2510 113),Z6020,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,Z7324,(R u65 Z227 65)⟩,⟨(R u88 Z1135 88),(R Z4962 u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1848,Z5429,Z1848,Z1848⟩,⟨(R Z2678 u124 124),Z6412,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z488,Z4126,(R (R Z7598 u44 44) u108 108),Z488⟩,⟨Z1358,Z5083,Z1358,Z1358⟩,⟨(R u39 (R u8 Z2034 8) 39),Z5572,(R u39 (R u8 Z2034 8) 39),(R u39 (R u8 Z2034 8) 39)⟩,⟨(R u60 Z2950 60),Z6664,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4314,(R (R Z7780 u44 44) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1462 u124 124),(R Z5199 u79 79),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2236 u108 108),Z5719,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z6847 u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,Z7149,(R u65 Z68 65)⟩,⟨Z1005,(R Z4695 u120 120),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5330,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6088,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z293,Z3829,(R (R Z7381 u44 44) u108 108),Z293⟩,⟨(R u88 Z1181 88),Z4991,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5459,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨Z2755,Z6504,Z2755,Z2755⟩⟩,⟨⟨Z507,(R Z4175 u120 120),Z7689,Z507⟩,⟨Z1395,Z5110,Z1395,Z1395⟩,⟨Z2067,(R Z5604 u120 120),Z2067,Z2067⟩,⟨(R Z2995 u124 124),Z6721,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R Z750 u47 47),Z4404,Z7803,(R Z750 u47 47)⟩,⟨(R u93 Z1486 93),(R Z5220 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),(R Z5757 u120 120),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,Z6871,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3674,(R Z7169 u64 64),(R u65 Z117 65)⟩,⟨Z1031,Z4912,Z1031,Z1031⟩,⟨Z1756,Z5357,Z1756,Z1756⟩,⟨Z2575,Z6152,Z2575,Z2575⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3876,(R Z7521 u64 64),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1286 93),Z5022,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1950,(R Z5495 u120 120),Z1950,Z1950⟩,⟨(R u39 Z2790 39),Z6564,(R u39 Z2790 39),(R u39 Z2790 39)⟩⟩,⟨⟨Z542,(R Z4211 u79 79),Z7719,Z542⟩,⟨Z1415,(R Z5134 u120 120),Z1415,Z1415⟩,⟨Z2154,(R Z5639 u120 120),Z2154,Z2154⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z6763 u64 64),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R Z4499 u120 120),(R (R Z7828 u44 44) u108 108),(R u16 (R u8 Z797 8) 16)⟩,⟨(R u29 Z1503 29),(R Z5241 u79 79),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2335 45),Z5805,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3424,(R (R Z6952 u44 44) u108 108),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7024,(R u65 Z19 65)⟩,⟨Z934,Z4548,Z934,Z934⟩,⟨(R u29 Z1556 29),(R Z5270 u79 79),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2475,Z5986,Z2475,Z2475⟩⟩,⟨⟨Z182,Z3724,(R (R Z7275 u44 44) u108 108),Z182⟩,⟨(R Z1116 u24 24),Z4940,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1822,Z5401,Z1822,Z1822⟩,⟨(R u60 Z2633 60),Z6360,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨(R u65 Z452 65),Z4086,(R Z7566 u64 64),(R u65 Z452 65)⟩,⟨Z1343,(R Z5066 u79 79),Z1343,Z1343⟩,⟨(R u39 Z1984 39),Z5540,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2893,(R (R Z6632 u44 44) u108 108),Z2893,Z2893⟩⟩,⟨⟨Z579,(R Z4248 u79 79),(R (R (R Z7753 u44 44) u64 64) u108 108),Z579⟩,⟨Z1440,Z5178,Z1440,Z1440⟩,⟨Z2189,Z5693,Z2189,Z2189⟩,⟨(R (R Z3182 u61 61) u64 64),Z6829,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3568,Z7120,(R u1 Z39 1)⟩,⟨Z985,Z4616,Z985,Z985⟩,⟨(R u88 Z1641 88),(R Z5301 u79 79),(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u113 Z2514 113),Z6052,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z244,Z3774,Z7351,Z244⟩,⟨Z1148,Z4969,Z1148,Z1148⟩,⟨Z1856,Z5436,Z1856,Z1856⟩,⟨(R u113 Z2708 113),Z6420,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z495,Z4144,(R (R Z7612 u44 44) u108 108),Z495⟩,⟨Z1368,Z5089,Z1368,Z1368⟩,⟨(R u39 (R u8 Z2039 8) 39),Z5579,(R u39 (R u8 Z2039 8) 39),(R u39 (R u8 Z2039 8) 39)⟩,⟨(R u60 Z2961 60),Z6680,(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4336,Z7785,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1468 29),(R (R Z5204 u79 79) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R Z2240 u108 108),Z5732,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),Z6858,(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩⟩,⟨⟨⟨Z87,Z3620,(R (R Z7154 u44 44) u108 108),Z87⟩,⟨Z1017,Z4704,Z1017,Z1017⟩,⟨Z1726,Z5340,Z1726,Z1726⟩,⟨(R u49 Z2532 49),Z6106,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z297 u72 72),Z3854,Z7490,(R Z297 u72 72)⟩,⟨Z1200,(R Z4998 u120 120),Z1200,Z1200⟩,⟨(R Z1920 u103 103),Z5468,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z6518,Z2769,Z2769⟩⟩,⟨⟨Z511,Z4184,(R (R Z7698 u44 44) u108 108),Z511⟩,⟨Z1402,Z5116,Z1402,Z1402⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5612,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2999,Z6734,Z2999,Z2999⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4426,(R Z7811 u64 64),(R u16 (R u8 Z782 8) 16)⟩,⟨(R u93 Z1491 93),(R Z5225 u79 79),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R Z5770 u120 120),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3339,(R Z6877 u64 64),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3680,(R Z7187 u64 64),(R u65 Z127 65)⟩,⟨Z1035,Z4919,Z1035,Z1035⟩,⟨Z1762,Z5363,Z1762,Z1762⟩,⟨(R u49 Z2587 49),(R Z6166 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z3880,(R (R Z7532 u44 44) u108 108),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1304,Z5027,Z1304,Z1304⟩,⟨Z1956,(R Z5504 u120 120),Z1956,Z1956⟩,⟨(R u63 Z2796 63),Z6580,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z554,(R Z4216 u79 79),(R Z7726 u64 64),Z554⟩,⟨Z1419,Z5142,Z1419,Z1419⟩,⟨(R Z2159 u44 44),(R Z5648 u120 120),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u60 Z3054 60),Z6777,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4516,(R (R (R Z7832 u44 44) u64 64) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1507 29),(R Z5247 u79 79),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2339 45),Z5838,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3454,Z6986,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3528,(R Z7033 u64 64),(R u65 Z23 65)⟩,⟨Z957,(R Z4574 u120 120),Z957,Z957⟩,⟨(R u63 (R u29 Z1566 29) 63),(R Z5275 u79 79),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2485 u80 80),Z6000,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z189 u72 72),Z3738,Z7280,(R Z189 u72 72)⟩,⟨(R Z1121 u24 24),(R Z4948 u120 120),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1830,(R Z5408 u120 120),Z1830,Z1830⟩,⟨Z2647,(R (R Z6376 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z471,Z4104,Z7583,Z471⟩,⟨Z1349,(R Z5071 u79 79),Z1349,Z1349⟩,⟨(R (R u39 Z1998 39) u47 47),Z5549,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u113 Z2928 113),(R (R Z6640 u44 44) u108 108),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z599,Z4277,(R Z7768 u64 64),Z599⟩,⟨Z1445,Z5185,Z1445,Z1445⟩,⟨(R (R Z2211 u44 44) u47 47),(R Z5703 u120 120),(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3199,Z6834,Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,Z7125,(R u1 Z44 1)⟩,⟨Z991,(R Z4658 u120 120),Z991,Z991⟩,⟨(R u88 Z1650 88),Z5314,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2518 113),Z6068,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3810,(R (R Z7370 u44 44) u108 108),(R u8 Z263 8)⟩,⟨(R Z1171 u24 24),(R Z4975 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z1865 u108 108),Z5441,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2731,Z6428,Z2731,Z2731⟩⟩,⟨⟨Z499,Z4151,Z7618,Z499⟩,⟨Z1383,Z5093,Z1383,Z1383⟩,⟨(R u8 Z2043 8),Z5593,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2979,Z6696,Z2979,Z2979⟩⟩,⟨⟨Z715,Z4352,(R Z7795 u64 64),Z715⟩,⟨(R u29 Z1473 29),(R Z5210 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2301 45),Z5738,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R Z6863 u44 44) u108 108),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7158,(R u1 Z91 1)⟩,⟨(R u88 Z1022 88),(R Z4904 u79 79),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1736,Z5345,Z1736,Z1736⟩,⟨(R u113 Z2552 113),Z6126,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u39 (R u8 Z304 8) 39),Z3861,Z7498,(R u39 (R u8 Z304 8) 39)⟩,⟨(R u88 Z1238 88),Z5007,(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1936,Z5476,Z1936,Z1936⟩,⟨Z2780,Z6536,Z2780,Z2780⟩⟩,⟨⟨Z519,(R Z4196 u79 79),Z7709,Z519⟩,⟨Z1407,Z5122,Z1407,Z1407⟩,⟨(R u109 Z2110 109),Z5620,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z6743,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 Z787 16),Z4451,(R (R Z7818 u44 44) u108 108),(R u16 Z787 16)⟩,⟨(R u93 Z1495 93),(R Z5230 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),Z5781,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3357,(R (R Z6894 u44 44) u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z139,Z3688,Z7240,Z139⟩,⟨(R u29 Z1056 29),(R Z4924 u79 79),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1789,Z5375,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z6200,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3884,(R (R Z7547 u44 44) u108 108),(R u16 (R u8 Z362 8) 16)⟩,⟨Z1322,Z5045,Z1322,Z1322⟩,⟨Z1963,Z5514,Z1963,Z1963⟩,⟨(R (R Z2835 u120 120) u127 127),Z6596,(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨(R Z561 u79 79),(R Z4226 u79 79),(R Z7732 u64 64),(R Z561 u79 79)⟩,⟨(R u60 Z1423 60),Z5148,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2170,Z5658,Z2170,Z2170⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R Z6799 u44 44) u108 108),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨Z883,Z4526,(R Z7842 u64 64),Z883⟩,⟨(R u93 Z1527 93),(R Z5252 u79 79),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2359 109),Z5845,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,(R (R Z7002 u44 44) u108 108),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3534,Z7066,(R u65 Z27 65)⟩,⟨Z962,Z4593,Z962,Z962⟩,⟨(R u93 Z1580 93),(R (R Z5281 u79 79) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2506 113),Z6008,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z194,Z3759,Z7309,Z194⟩,⟨Z1131,Z4956,Z1131,Z1131⟩,⟨(R Z1840 u44 44),Z5422,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2670,Z6388,Z2670,Z2670⟩⟩,⟨⟨Z480,Z4114,(R Z7587 u64 64),Z480⟩,⟨Z1354,Z5077,Z1354,Z1354⟩,⟨Z2030,Z5557,Z2030,Z2030⟩,⟨Z2942,(R (R (R Z6652 u44 44) u64 64) u108 108),Z2942,Z2942⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4296,(R (R Z7776 u44 44) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1453,(R Z5195 u79 79),Z1453,Z1453⟩,⟨Z2231,Z5712,Z2231,Z2231⟩,⟨Z3207,(R Z6838 u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3591,(R (R Z7138 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z998,(R Z4678 u120 120),Z998,Z998⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5321,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2523 49),Z6078,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z282,Z3823,(R Z7376 u64 64),Z282⟩,⟨(R u88 Z1177 88),Z4981,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1869 u108 108),(R Z5450 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2748,Z6440,Z2748,Z2748⟩⟩,⟨⟨Z503,Z4170,Z7624,Z503⟩,⟨Z1391,(R Z5098 u120 120),Z1391,Z1391⟩,⟨Z2047,Z5599,Z2047,Z2047⟩,⟨Z2991,(R Z6709 u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z721 u80 80),Z4374,(R (R Z7799 u44 44) u108 108),(R Z721 u80 80)⟩,⟨(R u29 Z1478 29),(R Z5215 u79 79),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2314 109),Z5745,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3319,(R (R Z6867 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,Z7164,(R u1 Z102 1)⟩,⟨(R u88 Z1027 88),Z4908,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1751,Z5352,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R (R Z6142 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u39 Z320 39),Z3868,Z7517,(R u39 Z320 39)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u120 120),Z5014,(R (R u88 (R Z1253 u72 72) 88) u120 120),(R (R u88 (R Z1253 u72 72) 88) u120 120)⟩,⟨Z1945,Z5489,Z1945,Z1945⟩,⟨(R Z2784 u120 120),Z6548,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z531,(R Z4203 u79 79),(R (R Z7715 u44 44) u108 108),Z531⟩,⟨Z1411,Z5128,Z1411,Z1411⟩,⟨(R u109 Z2122 109),Z5633,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u63 Z3018 63),(R (R Z6757 u44 44) u108 108),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z4462,(R (R (R Z7822 u44 44) u64 64) u108 108),(R u16 (R u8 Z792 8) 16)⟩,⟨(R u93 Z1499 93),(R Z5236 u79 79),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),(R Z5798 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3394,(R (R Z6910 u44 44) u108 108),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3712,(R (R Z7250 u44 44) u108 108),(R u8 Z159 8)⟩,⟨(R u93 Z1077 93),(R Z4928 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1812 u103 103),Z5380,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2612 113),Z6220,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4054 u79 79),Z7552,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1330,(R Z5057 u79 79),Z1330,Z1330⟩,⟨Z1969,Z5527,Z1969,Z1969⟩,⟨(R (R Z2839 u103 103) u127 127),Z6606,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨(R u16 Z566 16),(R Z4234 u79 79),(R (R Z7741 u44 44) u108 108),(R u16 Z566 16)⟩,⟨Z1427,Z5155,Z1427,Z1427⟩,⟨Z2180,(R Z5668 u120 120),Z2180,Z2180⟩,⟨(R (R u60 (R Z3078 u44 44) 60) u64 64),(R Z6805 u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64),(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩⟩,⟨⟨Z907,Z4534,Z907,Z907⟩,⟨(R u93 Z1531 93),(R Z5258 u79 79),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2363 109),(R Z5858 u120 120),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3488,(R (R Z7016 u44 44) u108 108),Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R (R (R Z7021 u44 44) u64 64) u108 108),(R u1 Z9 1)⟩,⟨Z931,(R Z4540 u120 120),Z931,Z931⟩,⟨(R u93 Z1536 93),(R (R Z5264 u79 79) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2435,Z5974,Z2435,Z2435⟩⟩,⟨⟨Z176,Z3719,Z7269,Z176⟩,⟨Z1095,(R Z4935 u79 79),Z1095,Z1095⟩,⟨Z1818,Z5388,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6350,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4070,(R Z7560 u64 64),(R u65 Z441 65)⟩,⟨Z1337,(R Z5062 u79 79),Z1337,Z1337⟩,⟨Z1975,Z5535,Z1975,Z1975⟩,⟨(R (R Z2864 u24 24) u64 64),Z6624,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨Z573,(R (R Z4240 u79 79) u120 120),(R (R Z7750 u44 44) u108 108),Z573⟩,⟨(R u60 Z1432 60),Z5163,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2186 u108 108),Z5688,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R Z3179 u61 61) u64 64),Z6813,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3563,Z7093,(R u65 Z34 65)⟩,⟨Z980,(R Z4607 u120 120),Z980,Z980⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5296 u79 79),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2511 113),(R Z6028 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R (R Z7325 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R u88 Z1137 88),Z4964,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1850,Z5432,Z1850,Z1850⟩,⟨(R (R Z2679 u120 120) u124 124),Z6414,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z489,Z4130,Z7599,Z489⟩,⟨Z1359,(R Z5084 u120 120),Z1359,Z1359⟩,⟨(R u39 Z2036 39),(R Z5573 u120 120),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨(R u60 Z2957 60),Z6668,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4326,(R (R (R Z7781 u44 44) u64 64) u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1463 u124 124),(R Z5201 u79 79),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R Z2237 u108 108),Z5720,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6849 u44 44) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,Z7150,(R u65 Z69 65)⟩,⟨Z1009,(R Z4696 u120 120),Z1009,Z1009⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5335,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6092,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3830,(R (R (R Z7382 u44 44) u64 64) u108 108),(R Z294 u72 72)⟩,⟨(R u88 Z1184 88),Z4992,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u109 Z1905 109),(R Z5460 u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2757,(R (R Z6508 u44 44) u108 108),Z2757,Z2757⟩⟩,⟨⟨Z508,(R Z4176 u120 120),(R (R Z7690 u44 44) u108 108),Z508⟩,⟨Z1396,(R Z5111 u120 120),Z1396,Z1396⟩,⟨(R (R Z2077 u103 103) u120 120),Z5606,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2996 u124 124),Z6723,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u16 Z778 16),(R Z4408 u120 120),Z7804,(R u16 Z778 16)⟩,⟨(R u93 Z1488 93),(R Z5222 u79 79),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z5759,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,Z6872,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3675,(R Z7171 u64 64),(R u65 Z118 65)⟩,⟨(R u88 Z1032 88),Z4915,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1759,Z5358,Z1759,Z1759⟩,⟨(R u49 Z2576 49),Z6154,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3877,Z7522,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u93 Z1287 93),Z5023,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1951,Z5497,Z1951,Z1951⟩,⟨Z2791,(R (R Z6574 u44 44) u108 108),Z2791,Z2791⟩⟩,⟨⟨Z546,(R Z4212 u79 79),Z7720,Z546⟩,⟨Z1416,Z5138,Z1416,Z1416⟩,⟨Z2156,Z5641,Z2156,Z2156⟩,⟨(R (R Z3048 u124 124) u127 127),Z6768,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4506,(R (R (R Z7829 u44 44) u64 64) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1504 29),(R Z5242 u79 79),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2336 45),(R Z5807 u120 120),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3427,(R (R Z6964 u44 44) u108 108),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,Z7028,(R u65 Z20 65)⟩,⟨Z936,Z4556,Z936,Z936⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5271 u79 79),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2482 u108 108),Z5988,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z183,Z3733,(R (R Z7276 u44 44) u108 108),Z183⟩,⟨(R Z1117 u24 24),Z4941,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1824,Z5403,Z1824,Z1824⟩,⟨(R u60 Z2639 60),Z6366,(R u60 Z2639 60),(R u60 Z2639 60)⟩⟩,⟨⟨Z455,Z4087,Z7580,Z455⟩,⟨Z1345,(R Z5067 u79 79),Z1345,Z1345⟩,⟨(R u39 Z1987 39),Z5545,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u49 Z2895 49),(R (R Z6634 u44 44) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u16 Z582 16),Z4254,Z7754,(R u16 Z582 16)⟩,⟨Z1441,(R Z5179 u120 120),Z1441,Z1441⟩,⟨Z2205,(R Z5694 u120 120),Z2205,Z2205⟩,⟨(R Z3183 u61 61),Z6831,(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3570,(R (R Z7121 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z986,Z4651,Z986,Z986⟩,⟨(R u88 Z1643 88),(R (R Z5303 u79 79) u120 120),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2515 113),Z6058,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3793,(R (R Z7355 u44 44) u108 108),Z247⟩,⟨Z1167,Z4970,Z1167,Z1167⟩,⟨Z1857,Z5437,Z1857,Z1857⟩,⟨(R u113 Z2713 113),(R (R Z6422 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z496,Z4146,(R (R Z7613 u44 44) u108 108),Z496⟩,⟨Z1369,Z5090,Z1369,Z1369⟩,⟨(R u39 (R u8 Z2040 8) 39),(R Z5582 u120 120),(R u39 (R u8 Z2040 8) 39),(R u39 (R u8 Z2040 8) 39)⟩,⟨(R u60 Z2962 60),(R Z6688 u64 64),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z671,Z4343,(R Z7786 u64 64),Z671⟩,⟨(R u29 Z1469 29),(R Z5206 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2241,Z5733,Z2241,Z2241⟩,⟨Z3306,Z6860,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z88,Z3632,(R (R Z7155 u44 44) u108 108),Z88⟩,⟨Z1018,(R Z4714 u120 120),Z1018,Z1018⟩,⟨Z1727,Z5341,Z1727,Z1727⟩,⟨(R u113 Z2549 113),Z6114,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,Z3858,(R (R Z7494 u44 44) u108 108),Z298⟩,⟨(R u88 Z1228 88),Z5002,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1924,(R Z5469 u120 120),Z1924,Z1924⟩,⟨Z2770,Z6520,Z2770,Z2770⟩⟩,⟨⟨Z512,(R Z4190 u79 79),(R Z7704 u64 64),Z512⟩,⟨Z1403,Z5117,Z1403,Z1403⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5613 u120 120),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z6737,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨(R u16 Z783 16),Z4442,(R Z7814 u64 64),(R u16 Z783 16)⟩,⟨(R u93 Z1492 93),(R Z5226 u79 79),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),Z5772,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3341,(R Z6880 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3682,(R (R Z7208 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1039,(R Z4921 u79 79),Z1039,Z1039⟩,⟨Z1763,Z5366,Z1763,Z1763⟩,⟨(R u49 Z2588 49),Z6184,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3881,(R Z7538 u64 64),(R u8 Z357 8)⟩,⟨Z1307,(R Z5038 u120 120),Z1307,Z1307⟩,⟨Z1957,Z5509,Z1957,Z1957⟩,⟨(R u39 Z2797 39),Z6584,(R u39 Z2797 39),(R u39 Z2797 39)⟩⟩,⟨⟨Z558,(R Z4218 u79 79),Z7727,Z558⟩,⟨(R u60 Z1420 60),Z5143,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R Z2160 u44 44),Z5653,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u60 Z3056 60),(R Z6778 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4518,Z7834,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1508 29),(R Z5248 u79 79),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2356 109),(R Z5839 u120 120),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3456,(R Z6991 u64 64),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R Z7036 u64 64),(R u65 Z24 65)⟩,⟨Z958,(R Z4575 u120 120),Z958,Z958⟩,⟨(R u29 Z1567 29),(R Z5278 u79 79),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z6002 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨(R Z190 u72 72),Z3739,Z7281,(R Z190 u72 72)⟩,⟨(R u88 Z1122 88),Z4950,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1831,Z5410,Z1831,Z1831⟩,⟨(R u60 Z2648 60),Z6378,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z472,(R Z4106 u120 120),Z7584,Z472⟩,⟨Z1350,Z5073,Z1350,Z1350⟩,⟨(R (R u39 Z1999 39) u47 47),Z5552,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u113 Z2933 113),(R (R Z6644 u44 44) u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z605,Z4280,(R (R Z7769 u44 44) u108 108),Z605⟩,⟨Z1447,(R Z5188 u120 120),Z1447,Z1447⟩,⟨(R (R Z2212 u44 44) u47 47),Z5708,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3202,Z6835,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,Z7126,(R u1 Z45 1)⟩,⟨Z992,(R Z4659 u120 120),Z992,Z992⟩,⟨(R Z1655 u80 80),Z5317,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2519 113),Z6072,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z267,Z3813,Z7371,Z267⟩,⟨(R Z1172 u24 24),Z4977,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z1866 u108 108),Z5444,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2734,Z6432,Z2734,Z2734⟩⟩,⟨⟨Z500,Z4155,Z7619,Z500⟩,⟨Z1388,Z5095,Z1388,Z1388⟩,⟨Z2044,(R Z5594 u120 120),Z2044,Z2044⟩,⟨Z2982,(R Z6697 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R Z718 u80 80),(R Z4355 u120 120),(R Z7796 u64 64),(R Z718 u80 80)⟩,⟨(R u29 Z1474 29),(R Z5211 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2306 45),(R Z5739 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3316 u120 120) u124 124),(R (R Z6864 u44 44) u108 108),(R (R Z3316 u120 120) u124 124),(R (R Z3316 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3642,Z7159,(R u1 Z92 1)⟩,⟨Z1023,Z4905,Z1023,Z1023⟩,⟨Z1737,Z5346,Z1737,Z1737⟩,⟨(R u113 Z2553 113),Z6132,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u8 Z308 8),Z3863,(R Z7500 u64 64),(R u8 Z308 8)⟩,⟨(R (R u88 (R Z1250 u72 72) 88) u120 120),(R Z5008 u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120),(R (R u88 (R Z1250 u72 72) 88) u120 120)⟩,⟨Z1937,(R Z5477 u120 120),Z1937,Z1937⟩,⟨(R Z2781 u120 120),Z6540,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z522,(R Z4198 u79 79),(R (R Z7712 u44 44) u108 108),Z522⟩,⟨Z1408,(R Z5123 u120 120),Z1408,Z1408⟩,⟨(R u109 Z2115 109),(R Z5621 u120 120),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u63 (R u60 Z3006 60) 63),Z6744,(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨(R u16 (R u8 Z788 8) 16),Z4452,(R (R Z7819 u44 44) u108 108),(R u16 (R u8 Z788 8) 16)⟩,⟨(R u93 Z1496 93),(R (R Z5231 u79 79) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R Z5784 u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3375,Z6896,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3707,(R (R Z7241 u44 44) u108 108),Z141⟩,⟨(R u29 Z1057 29),(R Z4925 u79 79),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1799,Z5376,Z1799,Z1799⟩,⟨(R u113 Z2603 113),Z6204,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u16 (R u8 Z364 8) 16),Z3885,(R (R Z7549 u44 44) u108 108),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1327,(R Z5047 u120 120),Z1327,Z1327⟩,⟨Z1966,Z5516,Z1966,Z1966⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6600 u64 64),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z563 u79 79),(R Z4227 u79 79),(R (R Z7734 u44 44) u108 108),(R Z563 u79 79)⟩,⟨Z1424,Z5151,Z1424,Z1424⟩,⟨Z2171,(R Z5659 u120 120),Z2171,Z2171⟩,⟨(R (R u60 Z3074 60) u64 64),Z6800,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z894,Z4527,(R Z7845 u64 64),Z894⟩,⟨(R u93 Z1528 93),(R Z5253 u79 79),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2360 109),(R Z5848 u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R (R Z7009 u44 44) u108 108),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3536,Z7084,(R u65 Z28 65)⟩,⟨Z967,Z4595,Z967,Z967⟩,⟨(R u93 Z1581 93),(R Z5283 u79 79),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2507 113),Z6012,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3760,Z7312,(R u1 Z195 1)⟩,⟨(R u88 Z1132 88),Z4957,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R Z1842 u44 44),Z5424,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z6400 u64 64),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z482,(R Z4122 u79 79),Z7588,Z482⟩,⟨Z1355,Z5078,Z1355,Z1355⟩,⟨(R u39 Z2031 39),Z5567,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨Z2946,Z6656,Z2946,Z2946⟩⟩,⟨⟨(R Z615 u108 108),(R Z4300 u120 120),(R (R Z7777 u44 44) u108 108),(R Z615 u108 108)⟩,⟨Z1456,(R Z5196 u79 79),Z1456,Z1456⟩,⟨Z2232,(R Z5713 u120 120),Z2232,Z2232⟩,⟨Z3208,Z6840,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3594,(R (R Z7145 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z999,(R Z4679 u120 120),Z999,Z999⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5322,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6080,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z283,Z3826,(R (R Z7377 u44 44) u108 108),Z283⟩,⟨(R u88 Z1178 88),Z4982,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1870 u108 108),Z5454,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2749,(R Z6448 u64 64),Z2749,Z2749⟩⟩,⟨⟨Z504,Z4171,(R Z7626 u64 64),Z504⟩,⟨Z1392,Z5100,Z1392,Z1392⟩,⟨(R u8 Z2048 8),Z5601,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨Z2992,(R Z6712 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z722,Z4378,(R (R Z7800 u44 44) u108 108),Z722⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5216 u79 79),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2315 109),(R Z5748 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3320,(R (R (R Z6868 u44 44) u64 64) u108 108),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3658,(R Z7166 u64 64),(R u1 Z104 1)⟩,⟨(R u88 Z1028 88),Z4909,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1752,Z5353,Z1752,Z1752⟩,⟨(R u113 Z2557 113),(R (R Z6144 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3873,Z7518,(R (R Z347 u72 72) u79 79)⟩,⟨Z1254,Z5016,Z1254,Z1254⟩,⟨Z1946,(R Z5490 u120 120),Z1946,Z1946⟩,⟨Z2785,Z6552,Z2785,Z2785⟩⟩,⟨⟨Z534,(R Z4207 u79 79),(R (R Z7716 u44 44) u108 108),Z534⟩,⟨Z1412,Z5131,Z1412,Z1412⟩,⟨Z2133,(R Z5634 u120 120),Z2133,Z2133⟩,⟨Z3041,Z6758,Z3041,Z3041⟩⟩,⟨⟨(R u16 Z793 16),Z4464,(R (R Z7824 u44 44) u108 108),(R u16 Z793 16)⟩,⟨Z1500,(R Z5237 u79 79),Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z5800,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3395,Z6911,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3713,Z7251,(R u8 Z160 8)⟩,⟨(R u93 Z1082 93),(R Z4930 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1813 u103 103),Z5383,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2613 113),Z6224,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R u8 Z376 8) u24 24),(R Z4055 u79 79),Z7553,(R (R u8 Z376 8) u24 24)⟩,⟨Z1332,(R Z5058 u79 79),Z1332,Z1332⟩,⟨Z1971,(R Z5528 u120 120),Z1971,Z1971⟩,⟨Z2841,Z6608,Z2841,Z2841⟩⟩,⟨⟨Z567,(R Z4235 u79 79),Z7742,Z567⟩,⟨(R u60 Z1428 60),Z5158,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2182,Z5670,Z2182,Z2182⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6807,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z908,Z4535,Z908,Z908⟩,⟨(R u93 Z1532 93),(R Z5259 u79 79),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2364 109),(R Z5864 u120 120),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3489,(R (R Z7017 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3500,Z7022,(R u1 Z12 1)⟩,⟨Z932,Z4546,Z932,Z932⟩,⟨Z1553,(R Z5266 u79 79),Z1553,Z1553⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z5978,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨Z177,Z3721,(R (R Z7272 u44 44) u108 108),Z177⟩,⟨Z1102,Z4937,Z1102,Z1102⟩,⟨Z1819,Z5398,Z1819,Z1819⟩,⟨Z2626,Z6352,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),Z4078,(R Z7563 u64 64),(R u65 Z446 65)⟩,⟨Z1341,(R Z5063 u79 79),Z1341,Z1341⟩,⟨Z1976,Z5536,Z1976,Z1976⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z6629 u44 44) u108 108),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z576 16),(R Z4246 u79 79),(R (R Z7751 u44 44) u108 108),(R u16 Z576 16)⟩,⟨(R u60 Z1433 60),(R Z5174 u120 120),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2187,(R Z5689 u120 120),Z2187,Z2187⟩,⟨(R (R Z3180 u61 61) u64 64),Z6815,(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3564,(R (R Z7100 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z983,(R Z4608 u120 120),Z983,Z983⟩,⟨(R u88 Z1637 88),(R Z5298 u79 79),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u113 Z2512 113),Z6030,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R (R Z7346 u44 44) u108 108),(R u65 Z233 65)⟩,⟨Z1140,Z4966,Z1140,Z1140⟩,⟨Z1851,Z5433,Z1851,Z1851⟩,⟨(R (R Z2680 u120 120) u124 124),Z6416,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨Z491,Z4134,(R (R Z7605 u44 44) u108 108),Z491⟩,⟨Z1360,Z5086,Z1360,Z1360⟩,⟨(R u39 (R u8 Z2037 8) 39),Z5575,(R u39 (R u8 Z2037 8) 39),(R u39 (R u8 Z2037 8) 39)⟩,⟨(R u60 Z2958 60),(R Z6672 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4331,Z7783,(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1464 u124 124),(R Z5202 u79 79),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R Z2238 u108 108),(R Z5721 u120 120),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z6855 u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3615,(R (R Z7152 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R Z1015 u24 24),Z4702,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1712,(R Z5336 u120 120),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6096,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z295 u72 72),Z3831,Z7383,(R Z295 u72 72)⟩,⟨Z1186,Z4996,Z1186,Z1186⟩,⟨(R u109 Z1906 109),Z5466,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2759,Z6512,Z2759,Z2759⟩⟩,⟨⟨Z509,Z4182,Z7691,Z509⟩,⟨Z1400,Z5113,Z1400,Z1400⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5610,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2997,Z6726,Z2997,Z2997⟩⟩,⟨⟨(R u16 (R u8 Z779 8) 16),Z4414,Z7805,(R u16 (R u8 Z779 8) 16)⟩,⟨(R u93 Z1489 93),(R Z5223 u79 79),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z5768,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,(R Z6873 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3677,Z7177,(R u65 Z125 65)⟩,⟨(R u88 Z1033 88),Z4916,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1760,(R Z5359 u120 120),Z1760,Z1760⟩,⟨(R u49 Z2578 49),Z6156,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3878,(R (R Z7524 u44 44) u108 108),(R (R Z352 u79 79) u103 103)⟩,⟨(R u93 Z1292 93),Z5024,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1953,(R Z5499 u120 120),Z1953,Z1953⟩,⟨Z2794,(R (R Z6576 u44 44) u108 108),Z2794,Z2794⟩⟩,⟨⟨Z547,(R Z4214 u79 79),(R Z7722 u64 64),Z547⟩,⟨(R u60 Z1417 60),Z5139,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R Z2157 u44 44),(R Z5643 u120 120),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z3049 u124 124),(R (R Z6772 u44 44) u108 108),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4514,(R (R Z7830 u44 44) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1505 29),(R (R Z5243 u79 79) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),Z5809,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3451,Z6984,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R Z7030 u64 64),(R u65 Z21 65)⟩,⟨Z941,Z4567,Z941,Z941⟩,⟨(R u29 Z1564 29),(R Z5272 u79 79),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z5992,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z187,Z3735,(R (R (R Z7277 u44 44) u64 64) u108 108),Z187⟩,⟨(R Z1118 u24 24),Z4942,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1825,(R Z5404 u120 120),Z1825,Z1825⟩,⟨(R u60 Z2645 60),Z6368,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z459,Z4099,(R (R Z7581 u44 44) u108 108),Z459⟩,⟨Z1347,(R Z5068 u79 79),Z1347,Z1347⟩,⟨(R u39 Z1990 39),Z5546,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨(R u113 Z2921 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z593,Z4258,Z7756,Z593⟩,⟨Z1442,Z5181,Z1442,Z1442⟩,⟨Z2209,(R Z5698 u120 120),Z2209,Z2209⟩,⟨Z3195,(R (R Z6832 u44 44) u108 108),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,Z7122,(R u1 Z42 1)⟩,⟨Z988,Z4655,Z988,Z988⟩,⟨Z1645,(R Z5305 u79 79),Z1645,Z1645⟩,⟨(R u113 Z2516 113),Z6060,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z261 8),Z3794,Z7362,(R u8 Z261 8)⟩,⟨(R Z1169 u24 24),Z4973,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1860,Z5438,Z1860,Z1860⟩,⟨(R u113 Z2714 113),(R (R Z6424 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z497,Z4147,(R (R Z7616 u44 44) u108 108),Z497⟩,⟨Z1380,Z5091,Z1380,Z1380⟩,⟨Z2041,Z5587,Z2041,Z2041⟩,⟨Z2965,Z6692,Z2965,Z2965⟩⟩,⟨⟨(R u16 Z682 16),Z4347,Z7788,(R u16 Z682 16)⟩,⟨(R u29 Z1470 29),(R Z5208 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2298 45),(R Z5734 u120 120),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R (R Z3311 u120 120) u124 124) u127 127),Z6861,(R (R (R Z3311 u120 120) u124 124) u127 127),(R (R (R Z3311 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R (R Z7156 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u88 Z1020 88),(R Z4715 u120 120),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1730,Z5342,Z1730,Z1730⟩,⟨(R u113 Z2550 113),Z6118,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3859,Z7495,(R Z299 u72 72)⟩,⟨(R u88 Z1229 88),Z5003,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1930,Z5471,Z1930,Z1930⟩,⟨Z2777,Z6524,Z2777,Z2777⟩⟩,⟨⟨Z516,(R Z4194 u79 79),(R (R Z7705 u44 44) u108 108),Z516⟩,⟨Z1404,Z5118,Z1404,Z1404⟩,⟨Z2083,Z5615,Z2083,Z2083⟩,⟨(R u60 Z3002 60),(R (R Z6741 u44 44) u108 108),(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4444,(R Z7816 u64 64),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u93 Z1493 93),(R Z5228 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),Z5777,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3351,(R Z6882 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3684,(R (R Z7220 u44 44) u108 108),(R u65 Z129 65)⟩,⟨Z1042,(R Z4922 u79 79),Z1042,Z1042⟩,⟨Z1765,(R Z5369 u120 120),Z1765,Z1765⟩,⟨(R u49 Z2590 49),Z6192,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3882,(R (R Z7539 u44 44) u108 108),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1309,Z5042,Z1309,Z1309⟩,⟨Z1960,Z5510,Z1960,Z1960⟩,⟨(R u63 (R u39 Z2807 39) 63),Z6588,(R u63 (R u39 Z2807 39) 63),(R u63 (R u39 Z2807 39) 63)⟩⟩,⟨⟨(R Z559 u79 79),(R Z4219 u79 79),(R Z7729 u64 64),(R Z559 u79 79)⟩,⟨Z1421,(R Z5144 u120 120),Z1421,Z1421⟩,⟨Z2161,Z5654,Z2161,Z2161⟩,⟨(R u60 Z3061 60),Z6793,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4519,(R Z7839 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1509 29),(R Z5249 u79 79),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),Z5841,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,(R (R Z6994 u44 44) u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7060,(R u65 Z25 65)⟩,⟨Z959,(R Z4576 u120 120),Z959,Z959⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z5279 u79 79),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6004 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z192 u72 72),Z3756,(R Z7286 u64 64),(R Z192 u72 72)⟩,⟨(R u88 Z1124 88),Z4954,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1834,(R Z5413 u120 120),Z1834,Z1834⟩,⟨Z2651,Z6384,Z2651,Z2651⟩⟩,⟨⟨Z475,(R Z4107 u120 120),Z7585,Z475⟩,⟨Z1352,Z5075,Z1352,Z1352⟩,⟨(R (R u39 Z2001 39) u47 47),Z5554,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u113 Z2934 113),(R (R Z6648 u44 44) u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z612 u80 80),Z4291,Z7770,(R Z612 u80 80)⟩,⟨Z1450,(R Z5193 u79 79),Z1450,Z1450⟩,⟨Z2229,Z5710,Z2229,Z2229⟩,⟨Z3205,Z6836,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3585,(R (R Z7130 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z993,Z4666,Z993,Z993⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5318,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2521 113),(R (R Z6074 u44 44) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z272,Z3816,Z7373,Z272⟩,⟨(R Z1173 u24 24),Z4979,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1867,Z5447,Z1867,Z1867⟩,⟨Z2736,Z6434,Z2736,Z2736⟩⟩,⟨⟨Z501,Z4156,Z7620,Z501⟩,⟨Z1389,Z5096,Z1389,Z1389⟩,⟨(R u8 Z2045 8),Z5596,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2989,(R Z6700 u64 64),Z2989,Z2989⟩⟩,⟨⟨(R Z719 u80 80),(R Z4356 u120 120),(R (R Z7797 u44 44) u108 108),(R Z719 u80 80)⟩,⟨(R u29 Z1475 29),(R Z5212 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z5741,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3317,(R (R Z6865 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3649,Z7160,(R u1 Z99 1)⟩,⟨Z1025,Z4906,Z1025,Z1025⟩,⟨Z1749,Z5347,Z1749,Z1749⟩,⟨(R u113 Z2554 113),Z6136,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u39 (R u8 Z309 8) 39),Z3864,(R (R Z7515 u44 44) u108 108),(R u39 (R u8 Z309 8) 39)⟩,⟨(R (R u88 (R Z1251 u72 72) 88) u120 120),Z5010,(R (R u88 (R Z1251 u72 72) 88) u120 120),(R (R u88 (R Z1251 u72 72) 88) u120 120)⟩,⟨Z1940,Z5479,Z1940,Z1940⟩,⟨(R Z2782 u120 120),(R (R Z6542 u44 44) u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z525,(R Z4200 u79 79),(R (R Z7713 u44 44) u108 108),Z525⟩,⟨Z1409,Z5125,Z1409,Z1409⟩,⟨(R u109 Z2116 109),Z5623,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u60 Z3009 60),Z6746,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z790 16),(R Z4454 u120 120),(R (R Z7820 u44 44) u108 108),(R u16 Z790 16)⟩,⟨(R u93 Z1497 93),(R Z5233 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,Z5796,Z2329,Z2329⟩,⟨Z3392,Z6897,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3708,Z7243,(R u8 Z154 8)⟩,⟨(R u93 Z1070 93),(R Z4926 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1800,Z5377,Z1800,Z1800⟩,⟨(R u113 Z2604 113),(R (R Z6208 u44 44) u108 108),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u8 Z366 8),Z3886,(R (R Z7550 u44 44) u108 108),(R u8 Z366 8)⟩,⟨Z1328,Z5049,Z1328,Z1328⟩,⟨Z1967,Z5519,Z1967,Z1967⟩,⟨(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R Z6602 u44 44) u108 108),(R (R (R Z2837 u103 103) u120 120) u127 127),(R (R (R Z2837 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z564 u79 79),(R Z4228 u79 79),Z7738,(R Z564 u79 79)⟩,⟨Z1425,Z5152,Z1425,Z1425⟩,⟨Z2172,Z5661,Z2172,Z2172⟩,⟨(R (R u60 (R Z3075 u44 44) 60) u64 64),Z6801,(R (R u60 (R Z3075 u44 44) 60) u64 64),(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩⟩,⟨⟨Z904,Z4530,(R Z7847 u64 64),Z904⟩,⟨(R u93 Z1529 93),(R (R Z5254 u79 79) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2361 109),(R Z5853 u120 120),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3465,Z7010,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3538,(R (R Z7088 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z968,Z4602,Z968,Z968⟩,⟨(R u93 Z1590 93),(R Z5292 u79 79),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2508 113),Z6014,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3761,(R (R Z7313 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u88 Z1133 88),Z4960,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1845,Z5426,Z1845,Z1845⟩,⟨(R (R Z2676 u120 120) u124 124),Z6406,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z485,(R Z4123 u79 79),(R (R Z7590 u44 44) u108 108),Z485⟩,⟨Z1356,Z5079,Z1356,Z1356⟩,⟨(R u39 Z2032 39),(R Z5568 u120 120),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u60 Z2947 60),Z6658,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4306,(R (R Z7778 u44 44) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1460,(R Z5197 u79 79),Z1460,Z1460⟩,⟨Z2233,Z5715,Z2233,Z2233⟩,⟨Z3209,(R (R Z6841 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3595,Z7146,(R u65 Z66 65)⟩,⟨Z1003,Z4687,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5323 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6084,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z290,Z3827,(R (R Z7378 u44 44) u108 108),Z290⟩,⟨(R u88 Z1179 88),Z4986,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1871,Z5455,Z1871,Z1871⟩,⟨Z2750,Z6496,Z2750,Z2750⟩⟩,⟨⟨Z505,Z4172,(R Z7632 u64 64),Z505⟩,⟨Z1393,Z5105,Z1393,Z1393⟩,⟨(R u8 Z2049 8),Z5602,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R Z2993 u124 124),Z6714,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z729 16),Z4402,(R (R Z7801 u44 44) u108 108),(R u16 Z729 16)⟩,⟨(R u93 Z1484 93),(R Z5217 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z5754,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3323,Z6869,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3671,Z7167,(R u65 Z115 65)⟩,⟨Z1029,Z4910,Z1029,Z1029⟩,⟨Z1753,Z5354,Z1753,Z1753⟩,⟨(R u113 Z2558 113),Z6146,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3874,Z7519,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u29 Z1255 29),(R Z5017 u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1947,Z5492,Z1947,Z1947⟩,⟨(R Z2786 u120 120),Z6556,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z536,(R Z4209 u79 79),(R (R (R Z7717 u44 44) u64 64) u108 108),Z536⟩,⟨Z1413,Z5132,Z1413,Z1413⟩,⟨Z2136,Z5636,Z2136,Z2136⟩,⟨Z3045,Z6759,Z3045,Z3045⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4470,(R (R Z7825 u44 44) u108 108),(R u16 (R u8 Z794 8) 16)⟩,⟨(R u29 Z1501 29),(R Z5238 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2333 45),Z5802,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3399,(R (R Z6925 u44 44) u108 108),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z161,Z3715,(R (R Z7258 u44 44) u108 108),Z161⟩,⟨(R u93 Z1083 93),(R Z4931 u79 79),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z1814 u103 103),Z5384,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2614 113),Z6258,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4056 u79 79),Z7554,(R u1 Z408 1)⟩,⟨Z1333,(R Z5059 u79 79),Z1333,Z1333⟩,⟨Z1972,Z5530,Z1972,Z1972⟩,⟨Z2843,Z6612,Z2843,Z2843⟩⟩,⟨⟨Z568,(R Z4236 u79 79),Z7743,Z568⟩,⟨(R u60 Z1429 60),Z5159,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R Z2183 u108 108),Z5673,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6810,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z920,Z4536,Z920,Z920⟩,⟨(R u93 Z1533 93),(R Z5261 u79 79),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2365 109),Z5956,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3491,(R (R Z7018 u44 44) u108 108),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3503,Z7023,(R u1 Z18 1)⟩,⟨Z933,Z4547,Z933,Z933⟩,⟨(R u29 Z1554 29),(R Z5268 u79 79),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2469,Z5980,Z2469,Z2469⟩⟩,⟨⟨Z181,Z3722,(R (R Z7273 u44 44) u108 108),Z181⟩,⟨Z1114,Z4939,Z1114,Z1114⟩,⟨Z1821,(R Z5399 u120 120),Z1821,Z1821⟩,⟨Z2628,Z6358,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z4079,(R Z7565 u64 64),(R u65 Z447 65)⟩,⟨Z1342,(R Z5064 u79 79),Z1342,Z1342⟩,⟨(R u39 Z1983 39),Z5537,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z6630 u44 44) u108 108),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u16 Z577 16),(R Z4247 u79 79),(R (R Z7752 u44 44) u108 108),(R u16 Z577 16)⟩,⟨Z1434,Z5176,Z1434,Z1434⟩,⟨(R Z2188 u108 108),Z5691,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z6817 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3566,Z7103,(R u1 Z38 1)⟩,⟨Z984,Z4615,Z984,Z984⟩,⟨Z1639,(R (R Z5299 u79 79) u120 120),Z1639,Z1639⟩,⟨(R u113 Z2513 113),Z6036,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3773,Z7347,(R u65 Z239 65)⟩,⟨Z1146,Z4968,Z1146,Z1146⟩,⟨Z1854,Z5434,Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z6418,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z492,Z4143,Z7606,Z492⟩,⟨Z1365,Z5088,Z1365,Z1365⟩,⟨(R u39 Z2038 39),(R Z5577 u120 120),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨(R u60 Z2959 60),Z6676,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4332,Z7784,(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1465 u124 124),(R Z5203 u79 79),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R Z2239 u108 108),Z5723,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z6856 u44 44) u108 108),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R (R Z7153 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R u88 Z1016 88),Z4703,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1723,Z5338,Z1723,Z1723⟩,⟨(R u49 Z2531 49),(R Z6100 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z296 u72 72),Z3832,Z7384,(R Z296 u72 72)⟩,⟨Z1193,Z4997,Z1193,Z1193⟩,⟨(R u109 Z1917 109),Z5467,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2768,Z6516,Z2768,Z2768⟩⟩,⟨⟨Z510,Z4183,(R Z7696 u64 64),Z510⟩,⟨Z1401,Z5115,Z1401,Z1401⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5611,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R Z2998 u124 124),Z6727,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u16 Z780 16),Z4422,Z7809,(R u16 Z780 16)⟩,⟨(R u93 Z1490 93),(R Z5224 u79 79),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z5769,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3337,Z6874,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3679,(R (R Z7181 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u88 Z1034 88),(R Z4917 u120 120),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1761,Z5361,Z1761,Z1761⟩,⟨(R u49 Z2579 49),Z6160,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3879,(R Z7530 u64 64),(R u8 Z354 8)⟩,⟨(R u93 Z1293 93),(R Z5025 u120 120),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1954,Z5501,Z1954,Z1954⟩,⟨(R u63 (R u39 Z2795 39) 63),Z6578,(R u63 (R u39 Z2795 39) 63),(R u63 (R u39 Z2795 39) 63)⟩⟩,⟨⟨Z548,(R Z4215 u79 79),Z7724,Z548⟩,⟨Z1418,Z5141,Z1418,Z1418⟩,⟨(R Z2158 u44 44),Z5645,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R (R Z3050 u124 124) u127 127),Z6773,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4515,(R (R (R Z7831 u44 44) u64 64) u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1506 29),(R Z5245 u79 79),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2338 45),(R Z5812 u120 120),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3452,(R (R Z6985 u44 44) u108 108),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7032,(R u65 Z22 65)⟩,⟨Z944,(R Z4573 u120 120),Z944,Z944⟩,⟨(R u29 Z1565 29),(R (R Z5273 u79 79) u120 120),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z5996,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨(R Z188 u72 72),Z3737,Z7279,(R Z188 u72 72)⟩,⟨(R Z1119 u24 24),Z4947,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1828,Z5406,Z1828,Z1828⟩,⟨(R u60 Z2646 60),(R (R Z6374 u44 44) u108 108),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z466,Z4103,Z7582,Z466⟩,⟨Z1348,(R (R Z5069 u79 79) u120 120),Z1348,Z1348⟩,⟨(R u39 Z1996 39),(R Z5547 u120 120),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2927 113),(R (R Z6638 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z594,Z4266,(R Z7767 u64 64),Z594⟩,⟨Z1444,(R Z5183 u120 120),Z1444,Z1444⟩,⟨(R (R Z2210 u44 44) u47 47),Z5700,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3197,Z6833,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,Z7124,(R u1 Z43 1)⟩,⟨Z989,Z4656,Z989,Z989⟩,⟨(R u88 Z1647 88),(R (R Z5308 u79 79) u120 120),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2517 113),Z6064,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z262 8),Z3799,(R (R Z7363 u44 44) u108 108),(R u8 Z262 8)⟩,⟨(R Z1170 u24 24),Z4974,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1863,(R Z5439 u120 120),Z1863,Z1863⟩,⟨(R u113 Z2726 113),Z6426,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z498,Z4148,(R (R (R Z7617 u44 44) u64 64) u108 108),Z498⟩,⟨Z1382,Z5092,Z1382,Z1382⟩,⟨Z2042,Z5588,Z2042,Z2042⟩,⟨Z2978,Z6694,Z2978,Z2978⟩⟩,⟨⟨Z696,Z4351,(R Z7793 u64 64),Z696⟩,⟨(R u29 Z1471 29),(R Z5209 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2299 45),Z5736,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R (R Z3312 u120 120) u124 124) u127 127),(R Z6862 u64 64),(R (R (R Z3312 u120 120) u124 124) u127 127),(R (R (R Z3312 u120 120) u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R (R (R Z7157 u44 44) u64 64) u108 108),(R u1 Z90 1)⟩,⟨(R u88 Z1021 88),(R Z4716 u120 120),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1735,Z5343,Z1735,Z1735⟩,⟨(R u113 Z2551 113),Z6120,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z300,Z3860,Z7496,Z300⟩,⟨(R u88 Z1232 88),Z5006,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1934,Z5474,Z1934,Z1934⟩,⟨Z2778,(R Z6532 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z518,(R Z4195 u79 79),Z7706,Z518⟩,⟨Z1406,Z5120,Z1406,Z1406⟩,⟨(R u45 Z2084 45),Z5618,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3003 60),Z6742,(R u60 Z3003 60),(R u60 Z3003 60)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4447,(R Z7817 u64 64),(R u16 (R u8 Z786 8) 16)⟩,⟨(R u93 Z1494 93),(R Z5229 u79 79),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R Z5779 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3352,Z6890,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3686,Z7221,(R u65 Z130 65)⟩,⟨(R u29 Z1044 29),(R Z4923 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z1770 39),Z5373,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2591 49),Z6196,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3883,(R (R Z7546 u44 44) u108 108),(R u8 Z360 8)⟩,⟨Z1321,(R Z5043 u120 120),Z1321,Z1321⟩,⟨Z1962,Z5511,Z1962,Z1962⟩,⟨(R (R (R Z2834 u103 103) u120 120) u127 127),Z6592,(R (R (R Z2834 u103 103) u120 120) u127 127),(R (R (R Z2834 u103 103) u120 120) u127 127)⟩⟩,⟨⟨(R Z560 u79 79),(R Z4220 u79 79),(R Z7731 u64 64),(R Z560 u79 79)⟩,⟨(R u60 Z1422 60),Z5146,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R Z2162 u44 44),Z5656,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u60 Z3067 60),Z6795,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4520,(R Z7841 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5251 u79 79),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2358 109),(R Z5843 u120 120),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3460,Z6995,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3533,(R (R Z7061 u44 44) u108 108),(R u65 Z26 65)⟩,⟨Z960,Z4584,Z960,Z960⟩,⟨(R u63 (R u29 Z1569 29) 63),(R Z5280 u79 79),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u49 Z2505 49),Z6006,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z193 u72 72),Z3758,(R Z7291 u64 64),(R Z193 u72 72)⟩,⟨(R u88 Z1125 88),Z4955,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1837,Z5421,Z1837,Z1837⟩,⟨Z2664,Z6386,Z2664,Z2664⟩⟩,⟨⟨Z478,(R Z4108 u120 120),Z7586,Z478⟩,⟨Z1353,Z5076,Z1353,Z1353⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z5555 u120 120),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u113 Z2939 113),(R (R (R Z6650 u44 44) u64 64) u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4295,Z7771,(R (R Z613 u80 80) u108 108)⟩,⟨Z1451,(R Z5194 u79 79),Z1451,Z1451⟩,⟨Z2230,Z5711,Z2230,Z2230⟩,⟨Z3206,Z6837,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3589,Z7133,(R u65 Z63 65)⟩,⟨Z997,Z4668,Z997,Z997⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5320,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2522,(R (R Z6076 u44 44) u108 108),Z2522,Z2522⟩⟩,⟨⟨Z281,Z3817,Z7375,Z281⟩,⟨(R u88 Z1175 88),Z4980,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨(R Z1868 u108 108),Z5449,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2743,Z6436,Z2743,Z2743⟩⟩,⟨⟨Z502,Z4167,(R Z7622 u64 64),Z502⟩,⟨Z1390,Z5097,Z1390,Z1390⟩,⟨(R u8 Z2046 8),Z5598,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨Z2990,Z6704,Z2990,Z2990⟩⟩,⟨⟨(R Z720 u80 80),Z4362,(R (R Z7798 u44 44) u108 108),(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),(R Z5213 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2313 109),(R Z5743 u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R (R Z6866 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,Z7161,(R u1 Z100 1)⟩,⟨(R u88 Z1026 88),Z4907,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1750,Z5350,Z1750,Z1750⟩,⟨(R u113 Z2555 113),Z6140,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u39 (R u8 Z310 8) 39),Z3866,Z7516,(R u39 (R u8 Z310 8) 39)⟩,⟨(R (R u88 (R Z1252 u72 72) 88) u120 120),Z5012,(R (R u88 (R Z1252 u72 72) 88) u120 120),(R (R u88 (R Z1252 u72 72) 88) u120 120)⟩,⟨Z1943,Z5488,Z1943,Z1943⟩,⟨(R Z2783 u120 120),(R (R Z6544 u44 44) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z530,(R Z4202 u79 79),(R (R Z7714 u44 44) u108 108),Z530⟩,⟨Z1410,Z5127,Z1410,Z1410⟩,⟨(R u109 Z2121 109),Z5632,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u63 Z3012 63),Z6753,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R Z4455 u120 120),(R (R Z7821 u44 44) u108 108),(R u16 (R u8 Z791 8) 16)⟩,⟨(R u93 Z1498 93),(R Z5235 u79 79),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),Z5797,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3393,Z6906,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3710,(R Z7247 u64 64),(R u8 Z158 8)⟩,⟨(R u93 Z1076 93),(R Z4927 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1811,(R Z5378 u120 120),Z1811,Z1811⟩,⟨(R u113 Z2605 113),Z6216,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u16 (R u8 Z368 8) 16),Z4051,(R (R (R Z7551 u44 44) u64 64) u108 108),(R u16 (R u8 Z368 8) 16)⟩,⟨Z1329,(R Z5052 u120 120),Z1329,Z1329⟩,⟨Z1968,Z5522,Z1968,Z1968⟩,⟨(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R Z6604 u44 44) u108 108),(R (R (R Z2838 u103 103) u120 120) u127 127),(R (R (R Z2838 u103 103) u120 120) u127 127)⟩⟩,⟨⟨Z565,(R Z4231 u79 79),(R Z7740 u64 64),Z565⟩,⟨(R u60 Z1426 60),(R Z5153 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2179,Z5665,Z2179,Z2179⟩,⟨(R (R u60 (R Z3077 u44 44) 60) u64 64),Z6803,(R (R u60 (R Z3077 u44 44) 60) u64 64),(R (R u60 (R Z3077 u44 44) 60) u64 64)⟩⟩,⟨⟨Z906,Z4531,(R Z7851 u64 64),Z906⟩,⟨(R u93 Z1530 93),(R Z5256 u79 79),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2362 109),Z5855,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3467,Z7011,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3540,Z7089,(R u65 Z30 65)⟩,⟨Z970,Z4603,Z970,Z970⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5293 u79 79),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u113 Z2509 113),Z6016,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,Z7321,(R u65 Z226 65)⟩,⟨(R u88 Z1134 88),Z4961,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1847,(R Z5427 u120 120),Z1847,Z1847⟩,⟨(R Z2677 u120 120),Z6408,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z486,(R Z4124 u79 79),Z7597,Z486⟩,⟨Z1357,Z5082,Z1357,Z1357⟩,⟨(R u39 Z2033 39),Z5570,(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨(R u60 Z2949 60),Z6660,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4308,(R (R Z7779 u44 44) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1461 u124 124),(R Z5198 u79 79),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2235,Z5718,Z2235,Z2235⟩,⟨(R u63 Z3229 63),Z6843,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3596,Z7148,(R u65 Z67 65)⟩,⟨Z1004,(R Z4694 u120 120),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5325,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6086,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z291,Z3828,(R (R Z7379 u44 44) u108 108),Z291⟩,⟨(R u88 Z1180 88),(R Z4987 u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5458,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2754,Z6500,Z2754,Z2754⟩⟩,⟨⟨Z506,(R Z4174 u120 120),Z7688,Z506⟩,⟨Z1394,Z5109,Z1394,Z1394⟩,⟨(R u8 Z2050 8),Z5603,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2994 u124 124),Z6720,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z732 16),Z4403,(R (R (R Z7802 u44 44) u64 64) u108 108),(R u16 Z732 16)⟩,⟨(R u93 Z1485 93),(R (R Z5218 u79 79) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z5756,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3325,Z6870,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3672,Z7168,(R u65 Z116 65)⟩,⟨Z1030,Z4911,Z1030,Z1030⟩,⟨Z1755,Z5356,Z1755,Z1755⟩,⟨Z2574,Z6148,Z2574,Z2574⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3875,Z7520,(R (R Z349 u72 72) u103 103)⟩,⟨(R u93 Z1281 93),Z5019,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1948,Z5494,Z1948,Z1948⟩,⟨Z2787,Z6560,Z2787,Z2787⟩⟩,⟨⟨Z541,(R Z4210 u79 79),Z7718,Z541⟩,⟨Z1414,Z5133,Z1414,Z1414⟩,⟨Z2145,Z5638,Z2145,Z2145⟩,⟨(R (R Z3046 u124 124) u127 127),Z6761,(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),(R Z4498 u120 120),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u16 (R u8 Z795 8) 16)⟩,⟨(R u29 Z1502 29),(R Z5240 u79 79),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),(R Z5803 u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3417,Z6948,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z165,Z3716,(R (R Z7265 u44 44) u108 108),Z165⟩,⟨(R u93 Z1088 93),(R Z4932 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1815,Z5385,Z1815,Z1815⟩,⟨(R u113 Z2615 113),(R (R Z6268 u44 44) u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4066,Z7555,(R u65 Z434 65)⟩,⟨Z1335,(R Z5060 u79 79),Z1335,Z1335⟩,⟨Z1973,Z5532,Z1973,Z1973⟩,⟨Z2846,Z6616,Z2846,Z2846⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4238 u79 79) u120 120),(R (R Z7748 u44 44) u108 108),(R u16 Z570 16)⟩,⟨Z1430,Z5160,Z1430,Z1430⟩,⟨(R Z2184 u108 108),Z5675,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6811 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z929,(R Z4538 u120 120),Z929,Z929⟩,⟨(R u93 Z1534 93),(R Z5262 u79 79),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2409 109),Z5960,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3493,(R (R Z7019 u44 44) u108 108),Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37810 ok37810)
