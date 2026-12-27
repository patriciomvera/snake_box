import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35803 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 140753327554668) (lf 90117)) (node (lf 15772016811) (lf 138550545711156) (lf 15772016811) (lf 15772016811)) (node (lf 48933166964805) (lf 900819986267308086) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941613) (lf 7305649320498383061004) (lf 1941613) (lf 1941613))) (node (node (lf 13490004103) (lf 3473791) (lf 13490004103) (lf 13490004103)) (node (lf 16308953267) (lf 9150341752166807830558) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 117653516222542) (lf 5436448841) (lf 5436448841)) (node (lf 9298276040563618513076) (lf 738671705970737172) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5704425477) (lf 783718705078321192) (lf 5704425477) (lf 5704425477)) (node (lf 101717107974313) (lf 8264925063722461151272) (lf 101717107974313) (lf 101717107974313)) (node (lf 8120967257) (lf 101165472858134) (lf 8120967257) (lf 8120967257)) (node (lf 14020088513050675216444) (lf 108861718052886) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351717) (lf 1144050655733727352) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 8264952088618760306734) (lf 8523341871) (lf 8523341871)) (node (lf 12986944728738600517712) (lf 140754334449752) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3211535) (lf 129753513033766) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1089541) (lf 3408215) (lf 972886377069412422) (lf 1089541)) (node (lf 103915460010125) (lf 117660629778496) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514207752328) (lf 900825484228100160) (lf 110514207752328) (lf 110514207752328)) (node (lf 9298226494919463764140) (lf 1062926485121794060) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 42334217674763) (lf 12080930868) (lf 42334217674763) (lf 42334217674763)) (node (lf 134702322573477) (lf 7084360459103108497438) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 1144031961552699476) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672183) (lf 12349243412) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47832447049751) (lf 918841537910636588) (lf 47832447049751) (lf 47832447049751)) (node (lf 499755) (lf 9371810772940340330536) (lf 499755) (lf 499755)) (node (lf 761883) (lf 891803996086911014) (lf 761883) (lf 761883)) (node (lf 14093884496544365527102) (lf 7305658340891777351716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6641602578041397330052) (lf 94569274638376) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1441187619047702576) (lf 918829987132964910) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 666607517010395144) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162407) (lf 891820483057057840) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 140751984590928) (lf 11074117765)) (node (lf 61026049777679) (lf 123158993305676) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947140) (lf 1135012667535818816) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976881) (lf 90169483231246) (lf 7449976881) (lf 7449976881))) (node (node (lf 43432789794823) (lf 1597518) (lf 43432789794823) (lf 43432789794823)) (node (lf 9002857885867424645268) (lf 8265042151815214858270) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 972852292208517128) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372058511608756486326) (lf 17181081620) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 5972877321) (lf 819754099167117364) (lf 5972877321) (lf 5972877321)) (node (lf 1564827) (lf 9371909852132142661672) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 17181925424) (lf 2056395) (lf 2056395)) (node (lf 141304358772929) (lf 8707755005684329529380) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 127005875314855) (lf 100067101294636) (lf 127005875314855) (lf 127005875314855)) (node (lf 1663171) (lf 819754093462863924) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 9127198728) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 17180524592) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4765048839) (lf 3473785) (lf 1153055659521900632) (lf 4765048839)) (node (lf 26941189365801) (lf 136353804124246) (lf 26941189365801) (lf 26941189365801)) (node (lf 61028331806791) (lf 8265105225299742343240) (lf 61028331806791) (lf 61028331806791)) (node (lf 2007157) (lf 891790796914212878) (lf 2007157) (lf 2007157))) (node (node (lf 1171597) (lf 16912449603) (lf 1171597) (lf 1171597)) (node (lf 101717107859607) (lf 9371909846634584522782) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061472918) (lf 747682759824424974) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956054201) (lf 82468741185558) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 86441664369572064459407374) (lf 109956800512067) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 7527136367765052981292) (lf 12953559221) (lf 12953559221)) (node (lf 6510338127) (lf 140750642962500) (lf 6510338127) (lf 6510338127)) (node (lf 3318163) (lf 91264834207782) (lf 3318163) (lf 3318163))) (node (node (lf 92919941079177) (lf 11677581358) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 1144013269854961716) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 972852292208951304) (lf 7986798631) (lf 7986798631)) (node (lf 3547567) (lf 13289062470) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 108864805060676) (lf 1204357)) (node (lf 26941055131685) (lf 112162400469046) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166964745) (lf 8265060179407863906358) (lf 48933166964745) (lf 48933166964745)) (node (lf 68726792233005) (lf 747674507178983436) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110512261111941) (lf 10603749406) (lf 110512261111941) (lf 110512261111941)) (node (lf 29140480991253) (lf 6715389548831227346974) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1008923970718318670) (lf 1728595) (lf 1728595)) (node (lf 1135043461982748852) (lf 91269397528596) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 12080816274) (lf 92364614426664) (lf 12080816274) (lf 12080816274)) (node (lf 136901614297257) (lf 7084360464600666636328) (lf 136901614297257) (lf 136901614297257)) (node (lf 136904298930391) (lf 747687708499165220) (lf 136904298930391) (lf 136904298930391)) (node (lf 141304224719037) (lf 1098960780235767830) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 88255274414891845003001860) (lf 98966650126366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953575583) (lf 7896026214343152943150) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401323098192) (lf 16846274670) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3522841) (lf 1153051258119880742) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 118760544075846) (lf 4630585349)) (node (lf 1062952877763674276) (lf 139650862661696) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1663051) (lf 8265060184905422045248) (lf 1663051) (lf 1663051)) (node (lf 8523735087) (lf 1153040261258608652) (lf 8523735087) (lf 8523735087))) (node (node (lf 9887797121270128132100) (lf 12214362166) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702859493557) (lf 8264952079822667284510) (lf 134702859493557) (lf 134702859493557)) (node (lf 102762974708232082422267924) (lf 1144050653250650196) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310421719) (lf 107762072190996) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 100615985488007) (lf 1135014320024813612) (lf 100615985488007) (lf 100615985488007)) (node (lf 516139) (lf 9298077839840896450600) (lf 516139) (lf 516139)) (node (lf 104576584825608356753915930) (lf 140754334040102) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304358887615) (lf 891802890870849572) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8412526040113556504708) (lf 105564391079976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197744825) (lf 9371864819434403758126) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876163) (lf 828744803935240200) (lf 1876163) (lf 1876163)) (node (lf 3326247) (lf 1071964470836232240) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3285391) (lf 16509747280) (lf 13221798021)) (node (lf 131403384971431) (lf 688206) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 9298167925027583557696) (lf 112713566560397) (lf 112713566560397)) (node (lf 202317522370608) (lf 8781397854696597929998) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 9961593097067773902854) (lf 14362001443) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 65424633159703) (lf 8265060166213724373022) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415303) (lf 738675560435449868) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693419988264583256) (lf 828752501456273430) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1261056275651919880) (lf 1116991674574110772) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 2056371) (lf 7527055302971760164908) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 138005085356148) (lf 6510321749) (lf 6510321749)) (node (lf 141303956119745) (lf 8707836070477622345764) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8486322024707362447522) (lf 11543363628) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 97926681079912863791333380) (lf 8265006135112823734324) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 972878683709308936) (lf 6778560549) (lf 6778560549)) (node (lf 3424567) (lf 1108004263508508720) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355786375) (lf 3219847) (lf 17181802604) (lf 13355786375)) (node (lf 3288719401) (lf 138553498501216) (lf 3288719401) (lf 3288719401)) (node (lf 61028197523471) (lf 112155823816780) (lf 61028197523471) (lf 61028197523471)) (node (lf 66528305913909) (lf 1071934784022380558) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1204243) (lf 17047249022) (lf 1204243) (lf 1204243)) (node (lf 135801968418983) (lf 9372062969021915398174) (lf 135801968418983) (lf 135801968418983)) (node (lf 66526426882133) (lf 10403037198) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 1107967979624464406) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12819095695) (lf 1135019269370642508) (lf 12819095695) (lf 12819095695)) (node (lf 16980091061) (lf 7527172396562072010796) (lf 16980091061) (lf 16980091061)) (node (lf 8523604055) (lf 16845946950) (lf 8523604055) (lf 8523604055)) (node (lf 3449251) (lf 1107976775717486630) (lf 3449251) (lf 3449251))) (node (node (lf 101166412513444) (lf 136351119769646) (lf 101166412513444) (lf 101166412513444)) (node (lf 98531217821732469624815622) (lf 9298122882434240004148) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911015) (lf 118756383326216) (lf 16040911015) (lf 16040911015)) (node (lf 3293509) (lf 129754720993360) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 118760409858116) (lf 1204359)) (node (lf 59926672416781) (lf 123157516910646) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852041) (lf 1144014369366589494) (lf 48933703852041) (lf 48933703852041)) (node (lf 139104127590605) (lf 140746883989516) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 13087604776) (lf 9597722763) (lf 9597722763)) (node (lf 11363464594523139899412) (lf 7084333437505344225310) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 14430134419) (lf 1117015860944044110) (lf 14430134419) (lf 14430134419)) (node (lf 66528440148023) (lf 972858889278455828) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 2080563219) (lf 1144006675268616232) (lf 2080563219) (lf 2080563219)) (node (lf 136902151184553) (lf 8264961092519480180776) (lf 136902151184553) (lf 136902151184553)) (node (lf 136354476007638) (lf 882795697320525860) (lf 136354476007638) (lf 136354476007638)) (node (lf 9445872513900345131196) (lf 1153040261929697302) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 125905692598437) (lf 112160789856286) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325175) (lf 7896071250339426730030) (lf 17114325175) (lf 17114325175)) (node (lf 141302345474265) (lf 16846340214) (lf 141302345474265) (lf 141302345474265)) (node (lf 3473695) (lf 12348686384) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3440987) (lf 135253218738246) (lf 2483200005)) (node (lf 1062952877763625100) (lf 117661166649416) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15772246155) (lf 105558754050112) (lf 15772246155) (lf 15772246155)) (node (lf 140203773452463) (lf 6051198666989325418510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13758472331) (lf 13087801408) (lf 13758472331) (lf 13758472331)) (node (lf 103915996881045) (lf 7527091324072197799966) (lf 103915996881045) (lf 103915996881045)) (node (lf 48934106488855) (lf 9372062999808240975958) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310323383) (lf 972858889278717972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 819742003734659206) (lf 819750800632234030) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 94905178124558540946620442) (lf 1116985074618318888) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056413) (lf 16844980272) (lf 2056413) (lf 2056413)) (node (lf 9445881521099733975230) (lf 140748494602276) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 88858040197222780681601030) (lf 11274977320) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 17248559289) (lf 1144009971320078382) (lf 17248559289) (lf 17248559289)) (node (lf 1892547) (lf 828752500516749320) (lf 1892547) (lf 1892547)) (node (lf 3457325) (lf 13288128560) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1543577607) (lf 3482023) (lf 140753863868496) (lf 1543577607)) (node (lf 131403384938639) (lf 16912449614) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886822541) (lf 109956800561224) (lf 130305886822541) (lf 130305886822541)) (node (lf 202317387923504) (lf 972855590743572494) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 11745222795) (lf 15033172003) (lf 11745222795) (lf 11745222795)) (node (lf 11437512780695877238806) (lf 963857187447881758) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 118211661586583) (lf 137998104920076) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775554777) (lf 9076536757075279380502) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1302683) (lf 100061195821110) (lf 1302683) (lf 1302683)) (node (lf 9224227824150015983770) (lf 7084360466799689891884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8389369941) (lf 17181925560) (lf 8389369941) (lf 8389369941)) (node (lf 1157564759124213952) (lf 130852890460196) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 1384489) (lf 136350985551916) (lf 1384489) (lf 1384489)) (node (lf 112713432342661) (lf 9298059832039456702516) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547845) (lf 140749837500424) (lf 16443547845) (lf 16443547845)) (node (lf 3440955) (lf 16375513136) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208417415) (lf 3441021) (lf 11208417415) (lf 11208417415)) (node (lf 4362477613) (lf 139654889193596) (lf 4362477613) (lf 4362477613)) (node (lf 100949364644899552838074382) (lf 1135019264605536332) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104933028083) (lf 17181032462) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 12013723795) (lf 12013723795)) (node (lf 135801968320663) (lf 774711500521963560) (lf 135801968320663) (lf 135801968320663)) (node (lf 8120901719) (lf 101165002088468) (lf 8120901719) (lf 8120901719)) (node (lf 1040507) (lf 972878684648833046) (lf 1040507) (lf 1040507))) (node (node (lf 1843393) (lf 117653516222531) (lf 1843393) (lf 1843393)) (node (lf 4362592311) (lf 9150503889449974857772) (lf 4362592311) (lf 4362592311)) (node (lf 8523603999) (lf 2056272) (lf 8523603999) (lf 8523603999)) (node (lf 3178761) (lf 140749837746214) (lf 3178761) (lf 3178761))) (node (node (lf 1400875) (lf 105565196386356) (lf 1400875) (lf 1400875)) (node (lf 127007083520135) (lf 9372080995515052818484) (lf 127007083520135) (lf 127007083520135)) (node (lf 1108016365720617126) (lf 130851011411976) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227975) (lf 1071975470918910040) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1597579) (lf 3391829) (lf 130855037943876) (lf 1597579)) (node (lf 90673421238059478307651596) (lf 109964048269376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119310502125705) (lf 8265105215404137693238) (lf 119310502125705) (lf 119310502125705)) (node (lf 1135037413930598604) (lf 107761535320076) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 13624270987) (lf 11677319203) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740197) (lf 7895990176750040891422) (lf 101716973740197) (lf 101716973740197)) (node (lf 64327135158293) (lf 1144052852273938510) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905775538391) (lf 1107966880112836628) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 5838725143) (lf 864785697394393132) (lf 5838725143) (lf 5838725143)) (node (lf 1116998273120780456) (lf 864783492666884136) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778333) (lf 1071946881670430756) (lf 778333) (lf 778333)) (node (lf 2089087) (lf 17181098006) (lf 2089087) (lf 2089087))) (node (node (lf 99517413499013) (lf 123155906297886) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 900815588623450158) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 630578717843881992) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 130854232637488) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 14496235600) (lf 10000343173)) (node (lf 26941189316623) (lf 139651399532616) (lf 26941189316623) (lf 26941189316623)) (node (lf 59928820162629) (lf 1144019866924728384) (lf 59928820162629) (lf 59928820162629)) (node (lf 139654017663150) (lf 675618014800035854) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 918828891447050372) (lf 13690830915) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 9002857885867424759972) (lf 9371765731446508404766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038939215151174) (lf 17181925403) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9372063017957968363702) (lf 9002983966861419020308) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 963870386419851398) (lf 107214061289518) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1548443) (lf 1116985074618368040) (lf 1548443) (lf 1548443)) (node (lf 2056415) (lf 1269808) (lf 2056415) (lf 2056415)) (node (lf 141304359002337) (lf 140749837729828) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 100617059377319) (lf 138549740404776) (lf 100617059377319) (lf 100617059377319)) (node (lf 614467) (lf 9371954891426951331886) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 9002758780282980319240) (lf 1925283) (lf 1925283)) (node (lf 3506479) (lf 118753162035248) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2617368583) (lf 3375481) (lf 135254426697816) (lf 2617368583)) (node (lf 1071952929991475342) (lf 16643981396) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464460) (lf 963880277192114248) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16443662515) (lf 140747018207246) (lf 16443662515) (lf 16443662515))) (node (node (lf 96217938911371) (lf 16644333688) (lf 96217938911371) (lf 96217938911371)) (node (lf 135802102669491) (lf 1134993975838146590) (lf 135802102669491) (lf 135802102669491)) (node (lf 9076798002144061571270) (lf 16845471756) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905775325369) (lf 1153012774138593302) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10551816850382935736334) (lf 1135012670153392192) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8389140541) (lf 9297969755648862617644) (lf 8389140541) (lf 8389140541)) (node (lf 16980353229) (lf 13154607172) (lf 16980353229) (lf 16980353229)) (node (lf 3195139) (lf 1153051257985663012) (lf 3195139) (lf 3195139))) (node (node (lf 26940786647049) (lf 100067235512366) (lf 26940786647049) (lf 26940786647049)) (node (lf 918844288368394372) (lf 963869282075787316) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1892455) (lf 1153029265873731592) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 140753863868464) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 12282405043) (lf 7084306415907579953182) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 1135019264605585484) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104933028021) (lf 675621313334919188) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1220629) (lf 1116982328389730334) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 7084333443002902364200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 16845537300) (lf 66526426865737) (lf 66526426865737)) (node (lf 2056427) (lf 140749837615126) (lf 2056427) (lf 2056427))) (node (node (lf 1351843) (lf 136352529055828) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 9150548925446248644652) (lf 4228309039) (lf 4228309039)) (node (lf 14967038111) (lf 16846094424) (lf 14967038111) (lf 14967038111)) (node (lf 3178765) (lf 1071947978161913894) (lf 3178765) (lf 3178765))) (node (node (lf 11745468587) (lf 12080283700) (lf 11745468587) (lf 11745468587)) (node (lf 8486466154191170060422) (lf 7896071254737473241142) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 828744804203675660) (lf 16040943819) (lf 16040943819)) (node (lf 3375433) (lf 16376070260) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 140753461772398) (lf 77978150488493595035746308)) (node (lf 15771984011) (lf 139650057355316) (lf 15771984011) (lf 15771984011)) (node (lf 40136939708425) (lf 8265042165009354391606) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501005) (lf 7969732107153134878732) (lf 8389501005) (lf 8389501005))) (node (node (lf 110512261111943) (lf 3506559) (lf 110512261111943) (lf 110512261111943)) (node (lf 16308920467) (lf 9371702681051725103134) (lf 16308920467) (lf 16308920467)) (node (lf 6510223437) (lf 136347495596110) (lf 6510223437) (lf 6510223437)) (node (lf 1135043461982863540) (lf 7305649324896429572116) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5704687637) (lf 810740302842593320) (lf 5704687637) (lf 5704687637)) (node (lf 136901614297269) (lf 9150368779262130241576) (lf 136901614297269) (lf 136901614297269)) (node (lf 8120901705) (lf 101165137092630) (lf 8120901705) (lf 8120901705)) (node (lf 14020088513050138345532) (lf 972859988790345750) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 29140078370853) (lf 92369580261406) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 7084369475098456277038) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 15838961772) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244303) (lf 134151559610406) (lf 3244303) (lf 3244303)))) (node (node (node (lf 872488965) (lf 3424599) (lf 13288210502) (lf 872488965)) (node (lf 130304812884133) (lf 123158187999296) (lf 130304812884133) (lf 130304812884133)) (node (lf 972888033719779464) (lf 8265042170506912530496) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1135037413527748780) (lf 140746884251660) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 42334217674757) (lf 13087703092) (lf 42334217674757) (lf 42334217674757)) (node (lf 134702322573461) (lf 810734799580200990) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 1117015860944044116) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136905775440087) (lf 1062950677062189076) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 100615985488019) (lf 107213927071788) (lf 100615985488019) (lf 100615985488019)) (node (lf 499739) (lf 900812290088566824) (lf 499739) (lf 499739)) (node (lf 778323) (lf 11141341222) (lf 778323) (lf 778323)) (node (lf 115457101795695841518534718) (lf 91270471270436) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8412526040113757855906) (lf 95668786282536) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 175926223028272) (lf 8265060175009817395246) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 81372987424776) (lf 1892581) (lf 1892581)) (node (lf 3211559) (lf 107757508788272) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 15838576720) (lf 13221601413)) (node (lf 91277957943850287122169894) (lf 136353133035596) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 1144019866924777536) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7449747505) (lf 747675606690611214) (lf 7449747505) (lf 7449747505))) (node (node (lf 43433863536647) (lf 1335380) (lf 43433863536647) (lf 43433863536647)) (node (lf 1499191) (lf 9371846796239801221150) (lf 1499191) (lf 1499191)) (node (lf 119311441748119) (lf 10402988040) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 1153051256911921172) (lf 2039929) (lf 2039929))) (node (node (lf 5972860937) (lf 864790095440904244) (lf 5972860937) (lf 5972860937)) (node (lf 2056383) (lf 9150593959243499175976) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 1507483) (lf 1663131) (lf 1663131)) (node (lf 141304224751841) (lf 9076689887159191650340) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 100617059360903) (lf 105564659515436) (lf 100617059360903) (lf 100617059360903)) (node (lf 1728707) (lf 8264961099116549947444) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1098953083654111240) (lf 7315693605) (lf 7315693605)) (node (lf 3522869) (lf 14496235568) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9597689991) (lf 3506553) (lf 1153056759033544792) (lf 9597689991)) (node (lf 35737416622125) (lf 138552827412566) (lf 35737416622125) (lf 35737416622125)) (node (lf 44535523106831) (lf 9150593976835685220424) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329415221) (lf 7969885230639977381902) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1171593) (lf 16913031292) (lf 1171593) (lf 1171593)) (node (lf 135802102669479) (lf 9150593953745941037086) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798001593970114710) (lf 85221681004558) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284696) (lf 972859988790083606) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10671546511) (lf 1144024267454660680) (lf 10671546511) (lf 10671546511)) (node (lf 12953559213) (lf 864785691690139692) (lf 12953559213) (lf 12953559213)) (node (lf 8523620447) (lf 140750642700356) (lf 8523620447) (lf 8523620447)) (node (lf 3326211) (lf 972868784883105830) (lf 3326211) (lf 3326211))) (node (node (lf 101716168335497) (lf 11677630510) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834058006599) (lf 1008905279020630068) (lf 47834058006599) (lf 47834058006599)) (node (lf 6912794663) (lf 9127460872) (lf 6912794663) (lf 6912794663)) (node (lf 3178821) (lf 140750777417798) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 1153030369411907652) (lf 1335429)) (node (lf 33538393350181) (lf 12214452278) (lf 33538393350181) (lf 33538393350181)) (node (lf 48933703852101) (lf 9371864823832450269238) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127639757) (lf 891789696731316236) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13490266249) (lf 13087522846) (lf 13490266249) (lf 13490266249)) (node (lf 64324987412517) (lf 7084324430306089467934) (lf 64324987412517) (lf 64324987412517)) (node (lf 5839167571) (lf 1117010363385823310) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 101165002260500) (lf 2023543) (lf 2023543))) (node (node (lf 98966046916740) (lf 1008898686447255592) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288703145) (lf 9297969753449839362088) (lf 106115288703145) (lf 106115288703145)) (node (lf 136903762043081) (lf 137999715532836) (lf 136903762043081) (lf 136903762043081)) (node (lf 141304224653533) (lf 1107967979624726550) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414894044026257412) (lf 100066161770526) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114341567) (lf 8264961095818015064110) (lf 17114341567) (lf 17114341567)) (node (lf 141302345490649) (lf 16375832692) (lf 141302345490649) (lf 141302345490649)) (node (lf 3359007) (lf 1153052357631524902) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 8781623065464292442182) (lf 1409392645)) (node (lf 1062944631225090188) (lf 112163608428616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5302231115) (lf 9150503900445091135552) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 129751768203276) (lf 7449731119) (lf 7449731119))) (node (node (lf 1207006484530044938) (lf 13087719478) (lf 1207006484530044938) (lf 1207006484530044938)) (node (lf 101716973625493) (lf 9150395795362336374814) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400518164) (lf 1144052852273938516) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204310421687) (lf 8781532965983954173972) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 118208171532423) (lf 1144008874291871788) (lf 118208171532423) (lf 118208171532423)) (node (lf 516123) (lf 92364614516776) (lf 516123) (lf 516123)) (node (lf 1827037) (lf 107762541953072) (lf 1827037) (lf 1827037)) (node (lf 140204310388959) (lf 972867685371478052) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1368103) (lf 109962437656616) (lf 1368103) (lf 1368103)) (node (lf 17248559295) (lf 963865983540903982) (lf 17248559295) (lf 17248559295)) (node (lf 1876131) (lf 675614716265152520) (lf 1876131) (lf 1876131)) (node (lf 3457321) (lf 140750642249776) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7231862348606289805445) (lf 3375473) (lf 2097232) (lf 7231862348606289805445)) (node (lf 131403384971407) (lf 14362001486) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 9372062987713613070400) (lf 130305886871693) (lf 130305886871693)) (node (lf 1657385143260282928) (lf 1153012773601722382) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9961593105863866925062) (lf 14362632278) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 11437260579116744491030) (lf 9298077834343338311710) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441649815) (lf 1130493675819008012) (lf 119311441649815) (lf 119311441649815)) (node (lf 206716307161176) (lf 7305649325995941199894) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 153937533648904) (lf 1135006073083625524) (lf 153937533648904) (lf 153937533648904)) (node (lf 1400987) (lf 783720898397323308) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 135252279517302) (lf 6510321741) (lf 6510321741)) (node (lf 1157564759124410592) (lf 9076770951952484466724) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8486285992611741450374) (lf 11543412780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 97926681115941660810297348) (lf 9150449850652492824628) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 12349145096) (lf 16443613413) (lf 16443613413)) (node (lf 3506487) (lf 140751984590896) (lf 3506487) (lf 3506487)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 134156391448686) (lf 10134610055)) (node (lf 4362477615) (lf 139653010145376) (lf 4362477615) (lf 4362477615)) (node (lf 100949364644900102929465414) (lf 963882476215320652) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329300533) (lf 118756785979406) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10134659219) (lf 756694358199435294) (lf 10134659219) (lf 10134659219)) (node (lf 135801968418967) (lf 6420241649148895789096) (lf 135801968418967) (lf 135801968418967)) (node (lf 5973401685) (lf 16845488142) (lf 5973401685) (lf 5973401685)) (node (lf 1153058410180837560) (lf 140747555078166) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 8191210140077751713934) (lf 117653516173379) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091053) (lf 900814489111822380) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 140750776918086) (lf 6376054815) (lf 6376054815)) (node (lf 3482023) (lf 140748628820006) (lf 3482023) (lf 3482023))) (node (node (lf 92919873962120) (lf 138550143057966) (lf 92919873962120) (lf 92919873962120)) (node (lf 98531217821735768159698950) (lf 9150593965840568942644) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577781959) (lf 8707836055084459556872) (lf 16577781959) (lf 16577781959)) (node (lf 3342661) (lf 130854232637520) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335431) (lf 3260753) (lf 8707836088069808390212) (lf 1335431)) (node (lf 59926403915789) (lf 136351656640566) (lf 59926403915789) (lf 59926403915789)) (node (lf 12101460473106039095364) (lf 963870381587464246) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 139104127590573) (lf 12349177868) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11476770955) (lf 11544059948) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950764785700) (lf 7527055295275178770462) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16309182611) (lf 1135030259721961550) (lf 16309182611) (lf 16309182611)) (node (lf 69826975031351) (lf 9932505108) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3691175955) (lf 783720904101576748) (lf 3691175955) (lf 3691175955)) (node (lf 864792845495992488) (lf 9297978760649094119464) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 136354006221000) (lf 11007123492) (lf 136354006221000) (lf 136354006221000)) (node (lf 9445872513900345000124) (lf 129752439291926) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 99517145063557) (lf 10603839518) (lf 99517145063557) (lf 99517145063557)) (node (lf 12819226783) (lf 8265006131814288850990) (lf 12819226783) (lf 12819226783)) (node (lf 15101305049) (lf 2097307) (lf 15101305049) (lf 15101305049)) (node (lf 3490079) (lf 118759604551728) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3473755) (lf 17181491270) (lf 4630683653)) (node (lf 1433647) (lf 123158724870216) (lf 1433647) (lf 1433647)) (node (lf 1053954476615417994) (lf 963875879145553984) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139654017663206) (lf 828743704826249230) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 11610988677) (lf 13422362691) (lf 11610988677) (lf 11610988677)) (node (lf 134702859460773) (lf 819741998834958366) (lf 134702859460773) (lf 134702859460773)) (node (lf 65426915254295) (lf 9298276029010826690656) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204310192311) (lf 9932767252) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 963857191810515078) (lf 864786796906020910) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1564861) (lf 1144006672785195048) (lf 1564861) (lf 1564861)) (node (lf 1810587) (lf 118757658394672) (lf 1810587) (lf 1810587)) (node (lf 9445881521099197104318) (lf 12349374500) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88859811084653856798556166) (lf 117659019165736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1153027620231151800) (lf 1135002771931168814) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892515) (lf 90169080578056) (lf 1892515) (lf 1892515)) (node (lf 3359023) (lf 1062958370958917680) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2617319431) (lf 3309941) (lf 129756868477016) (lf 2617319431)) (node (lf 131404458745999) (lf 17046683726) (lf 131404458745999) (lf 131404458745999)) (node (lf 1062970472097464516) (lf 963880277192065096) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7986913395) (lf 9529851918) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671480967) (lf 15033720928) (lf 10671480967) (lf 10671480967)) (node (lf 11437512784544503480342) (lf 1116979577060179998) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 135804653068487) (lf 891797947766325260) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905775554745) (lf 747680004737122326) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1269907) (lf 918841539252813888) (lf 1269907) (lf 1269907)) (node (lf 1548349) (lf 810742496161595436) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 891820483057057819) (lf 8389369933) (lf 8389369933)) (node (lf 1157564758855778496) (lf 134151425392676) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 26940786663461) (lf 138550008840236) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907571875973) (lf 918833285265195060) (lf 125907571875973) (lf 125907571875973)) (node (lf 16443547813) (lf 7305793433487435923464) (lf 16443547813) (lf 16443547813)) (node (lf 3350935) (lf 2097200) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355901063) (lf 3473789) (lf 13355901063) (lf 13355901063)) (node (lf 4362477609) (lf 6346436652957855711262) (lf 4362477609) (lf 4362477609)) (node (lf 44535523156041) (lf 1144026463994495052) (lf 44535523156041) (lf 44535523156041)) (node (lf 136905641320629) (lf 1153052356020912142) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14161207443) (lf 810737553727979550) (lf 14161207443) (lf 14161207443)) (node (lf 7010591510958326464662) (lf 7895981175048344272936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287332425) (lf 101165472841748) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072827) (lf 12349259798) (lf 2072827) (lf 2072827))) (node (node (lf 15033958558) (lf 117660831105108) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 9298077842039919706156) (lf 4362592303) (lf 4362592303)) (node (lf 15101321431) (lf 17181139024) (lf 15101321431) (lf 15101321431)) (node (lf 3211529) (lf 107763280150566) (lf 3211529) (lf 3211529))) (node (node (lf 3154485291) (lf 109963242962996) (lf 3154485291) (lf 3154485291)) (node (lf 1035945575462789314) (lf 7527136373262611120182) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16040960235) (lf 17180983304) (lf 16040960235) (lf 16040960235)) (node (lf 3260743) (lf 1108004267937939544) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1335443) (lf 3424597) (lf 135253084520516) (lf 1335443)) (node (lf 95119232770189) (lf 112163071557696) (lf 95119232770189) (lf 95119232770189)) (node (lf 119310502109321) (lf 9150593966940080570422) (lf 119310502109321) (lf 119310502109321)) (node (lf 1135037413930598572) (lf 8707754992490189996044) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 13624500363) (lf 11678277678) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 8264925058224903012382) (lf 101716973740181) (lf 101716973740181)) (node (lf 64327403610181) (lf 1008923970718318676) (lf 64327403610181) (lf 64327403610181)) (node (lf 136905775538359) (lf 140747420860436) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 5838659591) (lf 878307491996762156) (lf 5838659591) (lf 5838659591)) (node (lf 1116998273120764072) (lf 7896071247040891846696) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 761939) (lf 140754334023716) (lf 761939) (lf 761939)) (node (lf 14093884496544902529118) (lf 1153051257046138902) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 125906229502117) (lf 136350046027806) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702576) (lf 9150485876150976970798) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 6051198663690790535176) (lf 843877) (lf 843877)) (node (lf 3227941) (lf 134152767569968) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 1062968266563715152) (lf 11074084997)) (node (lf 61026184060967) (lf 13690847308) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 963875879145603136) (lf 44535388872717) (lf 44535388872717)) (node (lf 139654017630382) (lf 6125057700878335901710) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1171471) (lf 13691805772) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759956) (lf 864777995511398430) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 103366625961301253300994070) (lf 882780298318929928) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 9372063017957968232630) (lf 1153040261795479572) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 7896026205551422750854) (lf 95663149309998) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 2056381) (lf 1134999473396285480) (lf 2056381) (lf 2056381)) (node (lf 1826971) (lf 2056240) (lf 1826971) (lf 1826971)) (node (lf 141304359002305) (lf 107763145932836) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 96218610196615) (lf 139649252048936) (lf 96218610196615) (lf 96218610196615)) (node (lf 680003) (lf 9372062977818008420398) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 101164196954120) (lf 1990851) (lf 1990851)) (node (lf 3522863) (lf 655408) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764852231) (lf 3408249) (lf 17181638744) (lf 4764852231)) (node (lf 1071961176664260750) (lf 16912449620) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854107422429315212) (lf 1008916274136907848) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880275) (lf 1071957875914293262) (lf 16577880275) (lf 16577880275))) (node (node (lf 96217938911367) (lf 16643981379) (lf 96217938911367) (lf 96217938911367)) (node (lf 105015777091751) (lf 1144001175227105310) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191327264458147414166) (lf 1130533258238197772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141303956283609) (lf 101165136478230) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10551960965571011592206) (lf 918844288233209928) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094074925) (lf 7527091331768779194412) (lf 4094074925) (lf 4094074925)) (node (lf 138553499295948) (lf 16845930564) (lf 138553499295948) (lf 138553499295948)) (node (lf 3219847) (lf 1153052357497307172) (lf 3219847) (lf 3219847))) (node (node (lf 1333091880732508196) (lf 105564793733166) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 8412634141899923931268) (lf 1008905279020580916) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927751) (lf 891787498379329544) (lf 7449927751) (lf 7449927751)) (node (lf 3473729) (lf 140753998102576) (lf 3473729) (lf 3473729)))) (node (node (node (lf 4899282953) (lf 3383707) (lf 4899282953) (lf 4899282953)) (node (lf 12148170899) (lf 756691604051656734) (lf 12148170899) (lf 12148170899)) (node (lf 5436465225) (lf 9150548943038434689100) (lf 5436465225) (lf 5436465225)) (node (lf 136905641205941) (lf 82473304375316) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 3556941843) (lf 1144003926154002462) (lf 3556941843) (lf 3556941843)) (node (lf 9076653869361651826838) (lf 7379481348182792060968) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 140747891441684) (lf 5973385289) (lf 5973385289)) (node (lf 2072701) (lf 107762206408726) (lf 2072701) (lf 2072701))) (node (node (lf 1368227) (lf 138549404860500) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 9298167914032467279916) (lf 4228309023) (lf 4228309023)) (node (lf 17114587295) (lf 1062968267570511960) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 140748629082150) (lf 3195149) (lf 3195149))) (node (node (lf 11611234443) (lf 117659824472116) (lf 11611234443) (lf 11611234443)) (node (lf 1035945575395639430) (lf 8265006136212335362102) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040943787) (lf 82472767504396) (lf 16040943787) (lf 16040943787)) (node (lf 3457353) (lf 16510287990) (lf 3457353) (lf 3457353)))))) (node (node (node (node (node (lf 1106053) (lf 3490125) (lf 140753864425588) (lf 1106053)) (node (lf 8633859947400709554314) (lf 105565330604086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852103) (lf 918834384776822838) (lf 48933703852103) (lf 48933703852103)) (node (lf 8389500973) (lf 90169349013516) (lf 8389500973) (lf 8389500973))) (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (node (lf 8929043885775664726162) (lf 6420241643651337650206) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223433) (lf 138546787287118) (lf 6510223433) (lf 6510223433)) (node (lf 1117027414004498612) (lf 90169885884436) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 98966046916740) (lf 819747502097350696) (lf 98966046916740) (lf 98966046916740)) (node (lf 106115288719529) (lf 9297942731852075089960) (lf 106115288719529) (lf 106115288719529)) (node (lf 103972048137830297584173128) (lf 10403102742) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 114852565098911132447113276) (lf 10066984982) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 24741763391493) (lf 94568603549726) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953575607) (lf 7527091332868290822190) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348688) (lf 16846258284) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375385) (lf 135251071254566) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1107994367903793222) (lf 1409359877)) (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 118760746303624) (lf 918839882334961728) (lf 118760746303624) (lf 118760746303624)) (node (lf 1957999) (lf 118756651761676) (lf 1957999) (lf 1957999))) (node (node (lf 1206988890263601156) (lf 12214255651) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 103916265447589) (lf 810734799982854174) (lf 103916265447589) (lf 103916265447589)) (node (lf 102762089264516544363790356) (lf 1135030259721961556) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775440055) (lf 1071957876316946452) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 118208171532435) (lf 1116987276527599660) (lf 118208171532435) (lf 118208171532435)) (node (lf 1007677) (lf 8265042157312772997160) (lf 1007677) (lf 1007677)) (node (lf 1007711) (lf 16845684774) (lf 1007711) (lf 1007711)) (node (lf 141304358953199) (lf 9002758795676143108132) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 8412490009117514285188) (lf 98967321215016) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 175926223011888) (lf 9150503890549486485550) (lf 175926223011888) (lf 175926223011888)) (node (lf 1925349) (lf 1153002877594271752) (lf 1925349) (lf 1925349)) (node (lf 3227943) (lf 972885277557686320) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 15972810832) (lf 11074183301)) (node (lf 91277957943850287122169870) (lf 138552156323916) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827939109294114947084) (lf 9150548936441364922432) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315529777) (lf 747675608838094862) (lf 7315529777) (lf 7315529777))) (node (node (lf 43433863667727) (lf 688195) (lf 43433863667727) (lf 43433863667727)) (node (lf 65424633258023) (lf 918821190637289502) (lf 65424633258023) (lf 65424633258023)) (node (lf 122610110881991) (lf 16845438984) (lf 122610110881991) (lf 122610110881991)) (node (lf 66528440393817) (lf 1153055654958497812) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1261056275651919880) (lf 98966985932852) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 1466539) (lf 9298167911833444024360) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 2056376) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224751809) (lf 11006509092) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 127005875364007) (lf 109962706092076) (lf 127005875364007) (lf 127005875364007)) (node (lf 1613893) (lf 864790089736650804) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 140746615554056) (lf 7852564549) (lf 7852564549)) (node (lf 3359031) (lf 1062968266563715120) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3539321) (lf 130857722298476) (lf 10134560903)) (node (lf 3288719405) (lf 139652339056726) (lf 3288719405) (lf 3288719405)) (node (lf 61028331806735) (lf 9371954905720602493000) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727597867093) (lf 972855590743834638) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1155209) (lf 17046986878) (lf 1155209) (lf 1155209)) (node (lf 135802102669463) (lf 9371954882630858309662) (lf 135802102669463) (lf 135802102669463)) (node (lf 1777753) (lf 882790748645785614) (lf 1777753) (lf 1777753)) (node (lf 1153058410315284664) (lf 10066722838) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12819095703) (lf 112161125417036) (lf 12819095703) (lf 12819095703)) (node (lf 16980123837) (lf 7896071249239915102252) (lf 16980123837) (lf 16980123837)) (node (lf 6510338079) (lf 972886377069330459) (lf 6510338079) (lf 6510338079)) (node (lf 3350935) (lf 11140464678) (lf 3350935) (lf 3350935))) (node (node (lf 101716168319113) (lf 117659421818926) (lf 101716168319113) (lf 101716168319113)) (node (lf 98530627489893313900199942) (lf 1135006070466052148) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16577847527) (lf 1062924286098538504) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 118759604551760) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 13153992772) (lf 1597573)) (node (lf 26941055082509) (lf 12214501430) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 100061195911222) (lf 44535120437257) (lf 44535120437257)) (node (lf 139104127639725) (lf 76971183046668) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900812293645844612) (lf 11275624488) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538661720085) (lf 7895981169550786134046) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839151123) (lf 1135024762163740750) (lf 5839151123) (lf 5839151123)) (node (lf 69827109511255) (lf 891794094777827348) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 12080816260) (lf 1116985077504344104) (lf 12080816260) (lf 12080816260)) (node (lf 136902151184565) (lf 7084369471799921393704) (lf 136902151184565) (lf 136902151184565)) (node (lf 136904298930377) (lf 101166076878884) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304224653501) (lf 140747555340310) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 99517413531813) (lf 105563719991326) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819292335) (lf 9371765740242601426990) (lf 12819292335) (lf 12819292335)) (node (lf 15101321433) (lf 16846323828) (lf 15101321433) (lf 15101321433)) (node (lf 3408159) (lf 107764488110128) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 1153040265150922822) (lf 2483134469)) (node (lf 1062952877763674252) (lf 13422411848) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 9298077853035035983936) (lf 15772262603) (lf 15772262603)) (node (lf 69826438094895) (lf 17181016076) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1207006484530044932) (lf 12886237248) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 134702591025317) (lf 9297969747952281223198) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 1153029266679037972) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 118209782210711) (lf 1144021519279570988) (lf 118209782210711) (lf 118209782210711)) (node (lf 1007679) (lf 963862685006020648) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 108862053597232) (lf 1810643) (lf 1810643)) (node (lf 9445881521099734106334) (lf 11006246948) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 30239724216359) (lf 112161460944936) (lf 30239724216359) (lf 30239724216359)) (node (lf 12953559225) (lf 1008901980485697582) (lf 12953559225) (lf 12953559225)) (node (lf 1925351) (lf 82472499068936) (lf 1925351) (lf 1925351)) (node (lf 3375405) (lf 108857020432432) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1105927) (lf 3408241) (lf 140753326932048) (lf 1105927)) (node (lf 105015105872015) (lf 15033172046) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306960629957) (lf 918844280381472840) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657385143260282928) (lf 101164599607310) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 9961593105864873598982) (lf 14362001475) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 11437512784544503578662) (lf 9371864810638310735902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135804250415255) (lf 747682759690207244) (lf 135804250415255) (lf 135804250415255)) (node (lf 206716307144792) (lf 7969732112650693017622) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 153937533632520) (lf 1144013272338382900) (lf 153937533632520) (lf 153937533632520)) (node (lf 2056363) (lf 8264925065921484406828) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 17181376667) (lf 8389402717) (lf 8389402717)) (node (lf 1157564759124410560) (lf 1153040262869221412) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 8486322021408760414342) (lf 117659287601196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 97926681115943859833552900) (lf 9298023803242437673012) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 1062950676256882696) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 15838576688) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 17181818990) (lf 11208351879)) (node (lf 35737416605737) (lf 138555109113976) (lf 35737416605737) (lf 35737416605737)) (node (lf 100948774286038799349235726) (lf 1008918473160114252) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329169461) (lf 8781623034677966864398) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 7379472340983537303592) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526963769431) (lf 1071941932995690510) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 882806692101259286) (lf 2056315) (lf 2056315))) (node (node (lf 1581215) (lf 117660831105102) (lf 1581215) (lf 1581215)) (node (lf 1135012671898681516) (lf 918828887218683948) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523604047) (lf 138003205521488) (lf 8523604047) (lf 8523604047)) (node (lf 3547567) (lf 12349390886) (lf 3547567) (lf 3547567))) (node (node (lf 101166412513416) (lf 139649654702126) (lf 101166412513416) (lf 101166412513416)) (node (lf 127008023060679) (lf 9298167918430513791028) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 1153040260990173192) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 17181376592) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597575) (lf 3342673) (lf 1153040265016705092) (lf 1597575)) (node (lf 90671650296583557193433100) (lf 138550679928886) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502125765) (lf 1135007169977679926) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307497500845) (lf 1062950676525318156) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13624254603) (lf 11543273516) (lf 13624254603) (lf 13624254603)) (node (lf 11363716799950764785684) (lf 783713201815928862) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1089988771729391762) (lf 1144037459110920270) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 113038991888536552793096246) (lf 1071938082557001748) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 5838659603) (lf 810742501865848876) (lf 5838659603) (lf 5838659603)) (node (lf 1116998273120780468) (lf 9371765736944066543656) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454570696) (lf 16845668388) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 9445872513899808129212) (lf 130851950936086) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 125906229469349) (lf 10603888670) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325167) (lf 9371810776238875213870) (lf 17114325167) (lf 17114325167)) (node (lf 17248821469) (lf 2097403) (lf 17248821469) (lf 17248821469)) (node (lf 3522847) (lf 1507376) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3539291) (lf 1153051260267364422) (lf 4630814725)) (node (lf 26941189349415) (lf 136352864600136) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 1116998268757852224) (lf 1679437) (lf 1679437)) (node (lf 1144045712696983726) (lf 1153002877996924942) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13758472325) (lf 13423370312) (lf 13758472325) (lf 13758472325)) (node (lf 134702322458773) (lf 8264961087021922041886) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426781003847) (lf 9372063005305799114848) (lf 65426781003847) (lf 65426781003847)) (node (lf 135805189939383) (lf 140747421122580) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 963870386419851410) (lf 918841538044854318) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1548467) (lf 963862685006069800) (lf 1548467) (lf 1548467)) (node (lf 1827027) (lf 118755510911024) (lf 1827027) (lf 1827027)) (node (lf 9408965512754617893054) (lf 1062950678135930916) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88859811120682653817520134) (lf 123156577386536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 9150548926545760272430) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 9002749773083725561864) (lf 1990891) (lf 1990891)) (node (lf 3408175) (lf 1071965570347876400) (lf 3408175) (lf 3408175)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 130856380121176) (lf 4764803079)) (node (lf 855780147877691534) (lf 14362001492) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 990904631520952460) (lf 1117002666804363336) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577896691) (lf 1071934784022118414) (lf 16577896691) (lf 16577896691))) (node (node (lf 11745222791) (lf 15033172035) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 1144001175227056158) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 85221547048972) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303956299993) (lf 828753600967917590) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 1269899) (lf 105564055699520) (lf 1269899) (lf 1269899)) (node (lf 4362575925) (lf 7896017206044386557996) (lf 4362575925) (lf 4362575925)) (node (lf 15101305037) (lf 891820488761327684) (lf 15101305037) (lf 15101305037)) (node (lf 1157563659344150720) (lf 135250937036836) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 22542605918217) (lf 139649520484396) (lf 22542605918217) (lf 22542605918217)) (node (lf 125907840311429) (lf 7896125296833490157620) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369543845) (lf 882780299124572168) (lf 15369543845) (lf 15369543845)) (node (lf 3375425) (lf 140753326932016) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 6420223629252828135454) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 963882476215369804) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104664576181) (lf 675621311187435540) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14161436819) (lf 864780749256523806) (lf 14161436819) (lf 14161436819)) (node (lf 9076653869361651925158) (lf 8264916056523206393896) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769429) (lf 138001058529300) (lf 66526963769429) (lf 66526963769429)) (node (lf 2089211) (lf 1062950677196406806) (lf 2089211) (lf 2089211))) (node (node (lf 303139) (lf 136350381572180) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 963864884029276204) (lf 4362592287) (lf 4362592287)) (node (lf 17114603743) (lf 17181925456) (lf 17114603743) (lf 17114603743)) (node (lf 3293449) (lf 108862791794726) (lf 3293449) (lf 3293449))) (node (node (lf 3020251147) (lf 112162266251316) (lf 3020251147) (lf 3020251147)) (node (lf 963880284776317062) (lf 864791189248278582) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906726091) (lf 1153051256106614792) (lf 15906726091) (lf 15906726091)) (node (lf 3293511) (lf 140751985377368) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 17181474884) (lf 1597587)) (node (lf 130303739125925) (lf 12885540928) (lf 130303739125925) (lf 130303739125925)) (node (lf 118760746303684) (lf 9371954895824997842998) (lf 118760746303684) (lf 118760746303684)) (node (lf 1067481769849749676) (lf 972854491232206860) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7453250302387237781643) (lf 11677491246) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 9150368773764572102686) (lf 134702591025331) (lf 134702591025331)) (node (lf 48933972254741) (lf 1117010363385823316) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204444672231) (lf 101165002522644) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 5838921751) (lf 900814494413422636) (lf 5838921751) (lf 5838921751)) (node (lf 516157) (lf 8265006128515753967656) (lf 516157) (lf 516157)) (node (lf 761931) (lf 101166211096614) (lf 761931) (lf 761931)) (node (lf 14093884496544902529086) (lf 747687701318516772) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 125905692565637) (lf 138549069316126) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047702576) (lf 9371846805035894243374) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843843) (lf 666607514862911496) (lf 843843) (lf 843843)) (node (lf 3309861) (lf 135252279214128) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 1071975465952673872) (lf 13221568645)) (node (lf 61026184060943) (lf 13690896460) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162573) (lf 1008911876090396736) (lf 59928820162573) (lf 59928820162573)) (node (lf 1144045712696983726) (lf 738668407435853838) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43432789794827) (lf 1335374) (lf 43432789794827) (lf 43432789794827)) (node (lf 9002839869819446395028) (lf 7896071241543333707806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 103367511432038939215151126) (lf 891787497707888648) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9150697582724241866934) (lf 129752305074196) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1543675913) (lf 1116988376039227438) (lf 1543675913) (lf 1543675913)) (node (lf 1564851) (lf 1144006672785244200) (lf 1564851) (lf 1564851)) (node (lf 1728715) (lf 138004547862576) (lf 1728715) (lf 1728715)) (node (lf 141304358969569) (lf 7969885242734605287460) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 127005338443943) (lf 95669054717996) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 9372080992216517935150) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 74772159791112) (lf 1990819) (lf 1990819)) (node (lf 3375413) (lf 129749620490288) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617434119) (lf 3424633) (lf 1153051261475323992) (lf 2617434119)) (node (lf 1071961176664227982) (lf 17046683732) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472097415308) (lf 1117002666804412488) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880243) (lf 140749837549582) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206178758790) (lf 16644595832) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 105015777091735) (lf 8265105202209998159902) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571222) (lf 1071941932861472780) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141303956283577) (lf 882787994900496406) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10551960982613777399830) (lf 109962102161480) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8389107765) (lf 819749695416352812) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 1071964473856475204) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 101166210220070) (lf 3227907) (lf 3227907))) (node (node (lf 1333091880732491784) (lf 109962840309806) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1026930679425286276) (lf 1116991671688085556) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927719) (lf 108860778528776) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 13154844740) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740205152082650513412) (lf 3408255) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16308936883) (lf 756691604454309918) (lf 16308936883) (lf 16308936883)) (node (lf 6510223439) (lf 9298167931624653324364) (lf 6510223439) (lf 6510223439)) (node (lf 139104664461493) (lf 1153003977911222292) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5704425491) (lf 1144021518340046878) (lf 5704425491) (lf 5704425491)) (node (lf 9076653868811560468630) (lf 7527055300772736909352) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120901717) (lf 738675561106538518) (lf 8120901717) (lf 8120901717)) (node (lf 14020088513050675347548) (lf 8781532967083465801750) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400995) (lf 138551552344148) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 7084360467899201519662) (lf 8523341879) (lf 8523341879)) (node (lf 1843297) (lf 140751985139800) (lf 1843297) (lf 1843297)) (node (lf 3244301) (lf 118758396592166) (lf 3244301) (lf 3244301))) (node (node (lf 15772000427) (lf 123157382692916) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 9150449851752004452406) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 738667307924226060) (lf 15772246187) (lf 15772246187)) (node (lf 3539273) (lf 2097336) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 1138821) (lf 3359055) (lf 140753998643318) (lf 1138821)) (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 7896125297933001785398) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 1153011673955860492) (lf 7315497005) (lf 7315497005))) (node (node (lf 13490004101) (lf 10940039198) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 6641602572536254922782) (lf 1482805) (lf 1482805)) (node (lf 12396644407632502292552) (lf 139646433132622) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1135041812513980596) (lf 828753600833699860) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10000416900) (lf 92369916117032) (lf 10000416900) (lf 10000416900)) (node (lf 136902151184567) (lf 9371729708147047514152) (lf 136902151184567) (lf 136902151184567)) (node (lf 123709622509769) (lf 16845553686) (lf 123709622509769) (lf 123709622509769)) (node (lf 141304224719085) (lf 1071939182068891670) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88255274378863047984037892) (lf 95668115193886) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953575599) (lf 819750795330633774) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457315920) (lf 15973179502) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424537) (lf 17181229094) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 140750776565830) (lf 2483101701)) (node (lf 846771849111306380) (lf 138551351017536) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 118760746287240) (lf 7896125303430559924288) (lf 118760746287240) (lf 118760746287240)) (node (lf 8523735119) (lf 8707836057283482812428) (lf 8523735119) (lf 8523735119))) (node (node (lf 1207006482449645572) (lf 12215148598) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 103916265447573) (lf 7896017198347805163550) (lf 103916265447573) (lf 103916265447573)) (node (lf 102762974726248130400632852) (lf 1135043453861691476) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775308983) (lf 140749837598740) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 118209782145171) (lf 1135001675037114412) (lf 118209782145171) (lf 118209782145171)) (node (lf 516147) (lf 8265060171711282511912) (lf 516147) (lf 516147)) (node (lf 778267) (lf 1071947981182058534) (lf 778267) (lf 778267)) (node (lf 141304358887647) (lf 101166076002340) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8412526037914533249156) (lf 100066832859176) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575609) (lf 9298077843139431333934) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 675614714117668872) (lf 1990885) (lf 1990885)) (node (lf 3309863) (lf 13153894448) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3342691) (lf 16375513168) (lf 13221666949)) (node (lf 96218744414351) (lf 139651667968076) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 9371909865326282195008) (lf 130305886871749) (lf 130305886871749)) (node (lf 202317522370640) (lf 91268994875406) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 9961448981879698046982) (lf 1597524) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 65424633258007) (lf 7896125284738862252062) (lf 65424633258007) (lf 65424633258007)) (node (lf 135804653084887) (lf 698136016963354636) (lf 135804653084887) (lf 135804653084887)) (node (lf 1693419988264583256) (lf 738672805482364950) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 153937533648916) (lf 1008905283517022260) (lf 153937533648916) (lf 153937533648916)) (node (lf 1466523) (lf 9298275998224501112872) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 134152767889524) (lf 1810525) (lf 1810525)) (node (lf 141304224555201) (lf 118758262374436) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6715398561535624495238) (lf 112161729380396) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926090784102505085681668) (lf 864790090139303988) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 101164197216264) (lf 7852564517) (lf 7852564517)) (node (lf 3408183) (lf 1098997064119550000) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11208302727) (lf 3187075) (lf 135255768875116) (lf 11208302727)) (node (lf 35737416622121) (lf 136354475212896) (lf 35737416622121) (lf 35737416622121)) (node (lf 43435743043599) (lf 9372062992111659581512) (lf 43435743043599) (lf 43435743043599)) (node (lf 68727597867061) (lf 9530114062) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9530605704) (lf 17046683715) (lf 9530605704) (lf 9530605704)) (node (lf 100617327796375) (lf 9298275992726942973982) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348821) (lf 891797947900542990) (lf 53332287348821) (lf 53332287348821)) (node (lf 1121531563521802424) (lf 1062931982679670806) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14966579351) (lf 112163272900684) (lf 14966579351) (lf 14966579351)) (node (lf 12685058221) (lf 8265006130714777223212) (lf 12685058221) (lf 12685058221)) (node (lf 6376054863) (lf 13288824902) (lf 6376054863) (lf 6376054863)) (node (lf 3416479) (lf 1098969576328527910) (lf 3416479) (lf 3416479))) (node (node (lf 828755251310133384) (lf 123156980039726) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 98531217785703672605851654) (lf 8265105214304626065460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911047) (lf 140746615816200) (lf 16040911047) (lf 16040911047)) (node (lf 3227973) (lf 1507408) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 140750642348100) (lf 1138823)) (node (lf 59926672416805) (lf 117659958689846) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933166948361) (lf 1135007169977630774) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307900154029) (lf 972854491231944716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 11274838056) (lf 1006739467) (lf 1006739467)) (node (lf 64324987297813) (lf 8264916051025648255006) (lf 64324987297813) (lf 64324987297813)) (node (lf 16309215443) (lf 1144031961552699470) (lf 16309215443) (lf 16309215443)) (node (lf 69827109511223) (lf 81369229557780) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1237015) (lf 1134999476013858856) (lf 1237015) (lf 1237015)) (node (lf 136901614280873) (lf 819747496795750440) (lf 136901614280873) (lf 136901614280873)) (node (lf 123159866687688) (lf 138001058660388) (lf 123159866687688) (lf 123159866687688)) (node (lf 9445872513900345131228) (lf 118757322850326) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 95119098552453) (lf 109961766567966) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292319) (lf 864786791201767470) (lf 12819292319) (lf 12819292319)) (node (lf 17248821471) (lf 16510050422) (lf 17248821471) (lf 17248821471)) (node (lf 3440927) (lf 108863999754288) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 129755660517446) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 13422461000) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 9371864829330008408128) (lf 13758980235) (lf 13758980235)) (node (lf 140203773485231) (lf 1153051256375050252) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 11610988683) (lf 12885450816) (lf 11610988683) (lf 11610988683)) (node (lf 134702591025301) (lf 7084369466302363254814) (lf 134702591025301) (lf 134702591025301)) (node (lf 65426915254343) (lf 9371954913417183887446) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323415) (lf 108861583835156) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 118209782145159) (lf 810743601377476654) (lf 118209782145159) (lf 118209782145159)) (node (lf 417835) (lf 1008898681950814248) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 10402529328) (lf 1810635) (lf 1810635)) (node (lf 9445881521099734106302) (lf 1098968476816900132) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 30239321546759) (lf 11274928168) (lf 30239321546759) (lf 30239321546759)) (node (lf 17248559293) (lf 1116988373153202222) (lf 17248559293) (lf 17248559293)) (node (lf 1990887) (lf 1153003977105915912) (lf 1990887) (lf 1990887)) (node (lf 3391789) (lf 972886377069330480) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1006706695) (lf 3457393) (lf 140753461166160) (lf 1006706695)) (node (lf 131404458746023) (lf 16643981390) (lf 131404458746023) (lf 131404458746023)) (node (lf 121509793800333) (lf 8265060189303468556360) (lf 121509793800333) (lf 121509793800333)) (node (lf 202317522141232) (lf 78070694674446) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10671480971) (lf 14362894422) (lf 10671480971) (lf 10671480971)) (node (lf 11437512784544503578646) (lf 86867056377886) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804116164807) (lf 85221546786828) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956300021) (lf 90170020102166) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 253979) (lf 864791194952532022) (lf 253979) (lf 253979)) (node (lf 2056347) (lf 6715425585324827770924) (lf 2056347) (lf 2056347)) (node (lf 6241820749) (lf 17181376635) (lf 6241820749) (lf 6241820749)) (node (lf 9482770506747171569856) (lf 129753378816036) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 8486322024707295297670) (lf 123156845821996) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 8265042163909842763828) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676901) (lf 1071957875511640072) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 15972810800) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3416479) (lf 17181884534) (lf 13355835527)) (node (lf 3288703017) (lf 139654620758136) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929465358) (lf 1117004865827618892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434528969722038816768052) (lf 1153040261392826382) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14161191059) (lf 878296495940796446) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322663) (lf 7527046293573482151976) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288983) (lf 1130534357884059662) (lf 6510288983) (lf 6510288983)) (node (lf 1024123) (lf 101165136740374) (lf 1024123) (lf 1024123))) (node (node (lf 1843359) (lf 139646433083459) (lf 1843359) (lf 1843359)) (node (lf 1564735) (lf 8265060173910305767468) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 1269840) (lf 6375989279) (lf 6375989279)) (node (lf 3383707) (lf 1107986674543935526) (lf 3383707) (lf 3383707))) (node (node (lf 101166412497032) (lf 100067638165556) (lf 101166412497032) (lf 101166412497032)) (node (lf 118210990497927) (lf 9371954894725486215220) (lf 118210990497927) (lf 118210990497927)) (node (lf 15503777959) (lf 129751499767816) (lf 15503777959) (lf 15503777959)) (node (lf 3211591) (lf 14497022040) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 129755526299716) (lf 1204363)) (node (lf 90673421238059478307651620) (lf 139650191573046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 110514274869385) (lf 1144014369366638646) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104127393965) (lf 140749837533196) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 11476787339) (lf 13087637548) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950764670996) (lf 783713202218582046) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 64327135158341) (lf 1144050653250650190) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204444672243) (lf 1098959680723877908) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 3691241495) (lf 819749701120606252) (lf 3691241495) (lf 3691241495)) (node (lf 1116994424628740264) (lf 7379562412976084877352) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136354476007624) (lf 1130533259848810532) (lf 136354476007624) (lf 136354476007624)) (node (lf 9335178535360133824700) (lf 135249997512726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 125905424130181) (lf 117658348077086) (lf 125905424130181) (lf 125905424130181)) (node (lf 17114325151) (lf 900815588220796974) (lf 17114325151) (lf 17114325151)) (node (lf 17248821465) (lf 140754334679156) (lf 17248821465) (lf 17248821465)) (node (lf 3178789) (lf 129754720993328) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 1153052359779008582) (lf 9463472261)) (node (lf 26941189349391) (lf 138551887888456) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551710789) (lf 1135012667535769664) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407344877742) (lf 675618012652552206) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 13758734477) (lf 13691543628) (lf 13758734477) (lf 13758734477)) (node (lf 6936804533563976614036) (lf 9297978755151535980574) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 65426780905495) (lf 9372081019704308629600) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372063017957968363734) (lf 118757188632596) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 963870385950048390) (lf 95668451000366) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548459) (lf 1008898681950863400) (lf 1548459) (lf 1548459)) (node (lf 1827019) (lf 138003205521456) (lf 1827019) (lf 1827019)) (node (lf 141304359002361) (lf 1107986674409717796) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88859811120685952352403462) (lf 136350717116456) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 9371909855430677545006) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 91268592222216) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 1107994367903711280) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3277175) (lf 134154915053656) (lf 1543626759)) (node (lf 1071961176664260774) (lf 15033172052) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1062962225558880396) (lf 1144024264971239496) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662547) (lf 1107963581577953294) (lf 16443662547) (lf 16443662547))) (node (node (lf 11745353871) (lf 15033983072) (lf 11745353871) (lf 11745353871)) (node (lf 101717107957911) (lf 1116979577060229150) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116066455) (lf 10403020812) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303956299961) (lf 9076545764274534137878) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1302559) (lf 105558753960000) (lf 1302559) (lf 1302559)) (node (lf 4362575917) (lf 9150395803058917769260) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 972885277557686299) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 17181212708) (lf 3162371) (lf 3162371))) (node (node (lf 26940786663433) (lf 98967723868206) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026932878649893058) (lf 9371864822732938641460) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1099008066820014244) (lf 107761266884616) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3408193) (lf 140753461166128) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 6715371534432717832222) (lf 3691421747) (lf 3691421747)) (node (lf 5436465229) (lf 1117004865827668044) (lf 5436465229) (lf 5436465229)) (node (lf 139104933028069) (lf 828744804740546580) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7748434236364146507923) (lf 107212987547678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 9297933724652820332584) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288981) (lf 10403086356) (lf 6510288981) (lf 6510288981)) (node (lf 2056435) (lf 1107986673470193686) (lf 2056435) (lf 2056435))) (node (node (lf 319523) (lf 136347495596099) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 1135001672419491884) (lf 8523358271) (lf 8523358271)) (node (lf 17114587351) (lf 14496784472) (lf 17114587351) (lf 17114587351)) (node (lf 3326217) (lf 11140726822) (lf 3326217) (lf 3326217))) (node (node (lf 7181017131) (lf 12080234548) (lf 7181017131) (lf 7181017131)) (node (lf 1035937878814244998) (lf 864791189650931766) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906726059) (lf 7231790286609372577804) (lf 15906726059) (lf 15906726059)) (node (lf 3342663) (lf 15973417070) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 1153051260133146692) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 12885590080) (lf 130303739125901) (lf 130303739125901)) (node (lf 972888033719779464) (lf 900825483825446976) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1135037413930401964) (lf 9395896332) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 1155085) (lf 13087653934) (lf 1155085) (lf 1155085)) (node (lf 99517816152213) (lf 9371729702649489375262) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327403610133) (lf 1135024762163740756) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204444672215) (lf 972878684514615316) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238650327059) (lf 918828892922937388) (lf 30238650327059) (lf 30238650327059)) (node (lf 499763) (lf 9150449844055423057960) (lf 499763) (lf 499763)) (node (lf 1007709) (lf 882796796832153638) (lf 1007709) (lf 1007709)) (node (lf 14093884496544902398014) (lf 828753601907441700) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 125906229436549) (lf 139648580960286) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926223028284) (lf 918829986730311726) (lf 175926223028284) (lf 175926223028284)) (node (lf 843811) (lf 828743704423596040) (lf 843811) (lf 843811)) (node (lf 3326245) (lf 17181376560) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 1108004263508508752) (lf 10000375941)) (node (lf 25841409253391) (lf 117661435084876) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928551661581) (lf 1116998268757901376) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976913) (lf 7305649321597894688782) (lf 7449976913) (lf 7449976913))) (node (node (lf 43433863536651) (lf 639043) (lf 43433863536651) (lf 43433863536651)) (node (lf 9002857884217955877012) (lf 9371810767442782191646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215052822) (lf 85221278613512) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372063017957162926262) (lf 130851816718356) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 5972877333) (lf 1144009973803499566) (lf 5972877333) (lf 5972877333)) (node (lf 1564843) (lf 8265105207707556298792) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 138004682096688) (lf 1728667) (lf 1728667)) (node (lf 141304358969537) (lf 108862657576996) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 100616656707719) (lf 98967589650476) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630403) (lf 7379517383576880857140) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 972852292208689160) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391797) (lf 130849266335792) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764917767) (lf 3449251) (lf 1153052360986968152) (lf 4764917767)) (node (lf 8781505959233624260750) (lf 123159664394326) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139655) (lf 1144024264971288648) (lf 44535523139655) (lf 44535523139655)) (node (lf 9224480056519836713138) (lf 107761669537806) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9597722761) (lf 16912769148) (lf 9597722761) (lf 9597722761)) (node (lf 135802505339063) (lf 9150548917749667250206) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076770979996205891734) (lf 738675560569667598) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905641107641) (lf 891795194289455126) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10551960982613777399822) (lf 109964249645128) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 9297978762848117375020) (lf 8389107757) (lf 8389107757)) (node (lf 6510338135) (lf 140750642249755) (lf 6510338135) (lf 6510338135)) (node (lf 3293443) (lf 882796790993518630) (lf 3293443) (lf 3293443))) (node (node (lf 101716168335525) (lf 112161863598126) (lf 101716168335525) (lf 101716168335525)) (node (lf 1026932878448541828) (lf 1135006070466002996) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7986798663) (lf 1153030365385375752) (lf 7986798663) (lf 7986798663)) (node (lf 3522881) (lf 140750643200068) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11342520455) (lf 3441023) (lf 11342520455) (lf 11342520455)) (node (lf 12282388627) (lf 8264898036627138740254) (lf 12282388627) (lf 12282388627)) (node (lf 53331750395977) (lf 9298276018015710412876) (lf 53331750395977) (lf 53331750395977)) (node (lf 1135043461982863588) (lf 6125057704176870785044) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3556941829) (lf 774711505823563816) (lf 3556941829) (lf 3556941829)) (node (lf 106115288719541) (lf 783718699374067752) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 85222217875478) (lf 6510288969) (lf 6510288969)) (node (lf 14020088513050675347516) (lf 891795194960723990) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1466531) (lf 1135043456478969976) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 7527082325669036064814) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 140751984877656) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162383) (lf 1153040263003439142) (lf 3162383) (lf 3162383))) (node (node (lf 11745452171) (lf 136351522422836) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453701) (lf 9371810780636921724982) (lf 44535120453701) (lf 44535120453701)) (node (lf 9224444023324234301610) (lf 828752500785184780) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3375437) (lf 1071986466035187820) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p35803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd28ecc45107b5475e22784490a89133e2678544a3ab1a5c2df51d380aa46ea32cc65906a10bbe383874c85d30ba41778350a3a30b741a847e982f607323b0c7610fd1473e1578684a39b0b8c0e651cb8be618da8e4c6550e0e19fa8e3c7250c71458610083508fcb45843f251c582ee178416481b4a38705dc2f181b4a38308e40d951bf81d204da8dec03f228946ee1db85df095e0fa28dcc5970a29425e0028015212d46de0028011020d46d686f87eea36720dc3d351b18a6e114a8d7c5e50d8216d431e51ad847606ca8d5c61b0b6a19fa8d4c3b50b8a126c1e551a782c604d28abc6b90c5e16fa270c3bf082e455a26fc4df0a6a1382879c07521e546961de9096a347177c25b83e88eeb20dc3ba51a180ca023217dc5eb00d20fe217cc2f9067a0bea8cfc2330c714676063919b8f4a1e0e42a8782a33300240028130a32f001409943f78caa1b4c35e43f3877e0fca160c06f07ed0af616083350579437603a90dca32b13241f95193a3262f341af8b50a3270d641aa835716b104e6298852b07221cc209ac139002204d288bc6a1222d1a260bc804103411a0e336866714b1188e34485a70d05187e31185a50c3d46462aa845c8f6321443d8518f83e609128c6c5d50351462e1c682f2a31303ac0995187892615128c2c5cd219d460e075810aa30303ac048801e8d7f1bd4379874e8d771aec2d786be839f17b40e7517f870e43c28bec3bd0aaa0f7a8bdc2cf10fe1f2642f87c8a2f31a3460e51778bca1c9435c517582fa07ec00f47ed80aa1fb28b9c0130b7d45c62f183e7876e0f9a8b7c3b700c20fa28b6c27906a145ae3628feea2d3011c083516782f617a42df5165a0f21dc2261c0f3098612523d0c4070f41458e0f185e900ce072a3ccc07d0f32458643487728f431e848b0807c901b453440647ed876e0f9c03e87ed22c3219c3b8515f83f209528aec4a322b721c440dc85f10352136377884ca2b30ef420d9157807a0f723d0c3b702ee1e843f681b50d220fa28aac3310faa21ec3e6515382ea435c0c5486d86e60e723b3c86d0ece20ec2c1485d86e60e7a3b4c76910b945461ac86fea29f153437e43c9876a0f226fbc02d006a37da8a6c8670fd9061e0ba81868dff1bbc37f514b8dde0d7437f46578dee195a8a4c77d0f35451e31b81f906a1195e32b8544a28b03ac08351438856152c22151418af60e5c3995135a26a160a89fc6f50aee1acc398513d829e0dec08b815ca277053c1bf80c502bd44461b99110a2730d7c3048702a26f161489ac3a12267210442187dc8e2b1bd41c585750e821cc42f283650aae1c542f9810ca25f15d489751318aa6180c426512f8dea1d04896c38b0e6544ae25e912990461e3a893c5590e29449623e8627209d043637987130e2a19542e585be82130424004810ca24705e401d85d3055a07940d3475b808e0f623acc0030eb61d621fdc07307f5448637a86970e6214d432f511f8b0a1c8488ed0831071446e41e878790be1e1a1fdc3bf09ae17ac1fd5119872a1cd288bc3910e5d44561408350a22709e417a511186b20e82887c0eb026d1cd637a873499df0ef40bc8049003d214e0fc82268ec31d844294ced99de33b42a2510d8baa01241ed510b906e1fa2884c8690f311e7e07683508ecb1d943cf409d82aa0272415c84910550fd61df83f4a20f0efc1fb50fd8bce17bc12b50f3877e43f23c5d0f30f154416312825aa20711b4848c76b0f211dbe3b7878a8dfb1bbc37e4809a1222022880c5f30c6543fe37a81cf0bd217b439a50fd8bde0fda87dc5ed039943e60bd81cea1ef03c409850f581d604c2879c87b107143c60fc825aa1df0efc1fd50eda1b21612875c3bf21d317bc1fd50e782f617bc0e7477d90aa1df2403c87b100d439632a867e8f87155422a476d8eda1f0a871c55706d243863798714a1bf21a43f250dd8bde073286dc839103f21ec40f476b8ed620223d7c86f0f5d1dbe3b788390b094366846883a904b210c41248238ed2208a86bc7e9106e1e7286ac55908b5434e1b190b890531f9443488288e5f1bd439750d18cce0d7438050cf8be6186a425c84b0c9943363e0885f10e1432e2f28632a19307e412b50c78b5e16d431950c58b46169431948798bca1ae2425c87910f6212a861c64d109f1dac42750c18de215b4313871aa17f0c7c16750bd85fa0d1412f50bb82fa05fc1a850b983f208b283ec6f10c4e41f285bc42f0a8942d6379836b0c2e1c5a859c371213142c684e839ea15f42741ce50ad831a0d9c11347bf90de1efa855c3c107861512854c48b0979429e14c90a0a14b09e485050a386b228da850c1f906ce0d4284fc6ef0cce0e7437f909da11a1f5a84dc76f103e12f284cc277059d425e2e883dca12b1e5c83cc8670f4118ee83c83a28c7318e42d6863aa1270e743efc76d0fbd1eee3b687baa123214444047b790a21eda3d9c87b0f65423e075801e909b1934381884d211b21bc43650878de2421a845c7d5211321ec3c550878ade053c31383830e42057c842c8830f27210c3c9508390f621e2840c33505e941fe1b38228a0fb0ddc2b6872120f70e8483cc87910f61f52569c5610aca2b4a1d2c47d0ac216121d1c3a5063a0e8a83bc14f0aca0dd40ae507584d618ac3274589885a114a2c3c5890a32161a839c371074541c623e848318dd) (ReplayFast.packedGroup 6 0x43ba16bc2d7026d450e02c9142a373195436792089d0b15542294e3f8be61c1c30d487b88ca43bc2f38f5087d70fac033887b1d9e38fc04680391e663a148dc8f569d0b3d1c09f8e849c7f38fc1f551578b8a0f2a73fc111018d0fae72083eb10f63d148df80e51cfe3b3c79f8f2300ae48d491891570fee045c3d481b704723cb291bc08f2415314e629811d180138c611c81b287d739041f5806710ce3d14718803d1c7e02328e4c33305f921a68e480ca87d746fc434887b1e8a3b3c02b8f23246a3ccc0728e051e5a3cfc047823908c6032c3c187f107d612dc7aa86d90a2548d62f18f3ea41708e489748699e8a46fc4344f4b896e3d2a766cecd095e3b428edc27f01ed473e2cd83c8a3931e0c0014f43896212cc7a151c184e241f28dfc06907e9468e2bd816aa2e310bc04e50bd871a42f278ec75f0f4d38f621d83c890f73c7443d8e3d1e8939fe2318f3e90f721ec7a2803d1cfe28b28abc05b24621fc43c180c9019a023c11c8dfc9cff019473f4f1d80ca0fd273fc3f51c63455c79f487b80ca023403283f51e8a38c4072887b1c7f078c799487b90f638f679f84631c8138c60e8806507ea3d1479981e301ca11ec73f487b83a238fc43d8f1d1c7a468c71882c3221d38f671d83b71c7a3c746fe817722e2468c047802b0fee0b0c8df8762a33742240ae4e7f9c823cb471f8e3b1e4639fc702487b9c823cfc79185e3233621ec8d1519b80b208e40d9919b019946ce3218f50a34745c4840d1b323853c8684083b29cff08e404785e3225d38fe71f8e01011e3c84794823900b239fc06580eb0f0604dc3d282c30361455e1ff8f3aa1ff016c2f1823921fe45c2741c5cd07b539fe7948e3f1e423a0c700817704720164015808f01961e043c187a5036206cc161859d026e03a43ac4e319c763a047188e7f228748c42f1823921fd44e686386b6a263431c904512f8196466c0d9486990d23d1a87fc7f70f5206ca868c5e9039521ee0ab886f858604d2434c4051e7d219e2f783f88f4317843d0485fa156482a42bc5e522ad2156377913090a305ec87f484980a64702423c6df239d210e03091da90830edc8d148378dde44e238ac715225d20d623a914282b3053c0ac415f829e057a382c6ef0e09062e0ba818a831305d40c443c7876a0f1a1e6c3b5079905860a7816082bb053c0ae415b829e056a0dbc177036d06c60bb81b087d30edc1f441b382ee06ca38ec6f10e391c8e37887228e3f1bc438f471b8de21c6a419c6ef21a11c06377870087cb0edc1f243eb876e0faa381c6ef0e051c8637887208fc31b3c8e447958fc21e523c4c7e10f1120764218840900b210c40e47d3908620123b1c7d30ec51dde3e987768ebf20dc3af47f5906e1fd2401c85110051fee42887fa8f5721443d547c190be1f023e7c86f0f9d1d76437875c900321bc40047d190f61f423e2c87b0f8920c6424885690232154408477b90d21dea3abc8670ead168642385a08a5320d4294482f906214a2416c8330a511f4641685288f9f20bc29443318fa20cc23aec7cf0661000e3ae80028eaf1d5c001475f8ebe000a3b1c763000546ae38385cb235548ce2da861aa463178c030846307cd47d602d91f4a38701848e151d38812474a160c3bf058146360bc918c89870f0c261517180c245c26fbc0311bed449e3799126a27715bc89d475b877a1d6a896c6f5225903de0a980f68cbf1bdc32f420582fa0812396c6f50e591cc637a87308e671bd439941cb82f6072a0e4c17b039110ce1e08432835305e40d441a782f2069a0d1c179034506960bc81a4838f05ec0e343d9877a0f621efc3bd07bd17fe37c85fe8e271bcc38947118de61c42387c6f30e1d0fe61df83f8850b05fc1424495878612520d0c179034105ae0a8816a8e2f1bcc38b43db877a0f6a1ebc3bd07ad43ee03890faa3ff17ac8ff513f872244fa8a0c6f52281439e03a90e6a21b0ef488650b58ab242d271dc05b00c238ea917c345067e0bd2916c77f0fc508c60f190dc845708ac19b8230a457105c8835229807a105c046522780d2441a912c0692447179c88342fb88320efc26482faa44317cc30c51d98b9a4762852c38d2149458e0788136839b078c033817b22c617a4124824f0399487e03381e323991ea63e987a8a43b00e48a2521b885e11620e6c1cd24330b541a852098bca482290bc03d0836468290ac577223143ee0bd82f121f5484e36d8510a4230b8c36c8318a41f05ec17185ed039147360bd91cca3731b848dc51958bd64652906c83b103321bc40c520b8cae1514079849487970ed41e541b582ee06d2904c7250d6d073e038817b05e2073a8e4c5cb239143760bd90dca1d30efc0f5807521d146b60bb91aca1bb0b8486e520780de43ba8e6c5ed239948162f987250c65480e0239144a40301d487544cf89a6133a8ffc3bf00e6135c1fc511f8ac6447a337c5c5094219ba3bfc8670efd47f600b80dca3f700e404651f982c604ca3e6c87b0f9a0cc28fbc367057d47060bb81d7238147d62ed846907cd47ce2da8636a3e305ec86e51ef86c6089a8f6c6a709bd0f761de83dca3d70f9c8f4c0cb0f061fc28f3c5a50c6d479629e853709b1478e19b8254a3b30ef402191d8a3c30abc18d51df85ca0c6214dc2a705360d428eec5b10b66007a8edc3b70592468c8e191b3a366)) (q (ReplayFast.packedGroup 6 0x54406e823324b54e3e0d281790b52007a9c6c375073d247e0a98155123e248400f538b9a26074c6915389882e07aa9c3c11902b54e162f7807524f14e0e15681a2a70315348588702a6ff0dc4165839f26fb1f243ec537b8df217e42a2537982fa05ec12a537787a2109a9bac1250256007a9b9c1ff04b54dc61de83c108a54dbe2a58444a6db19d433e85bea6d7158c94d911d0b054da62d785a30d094a6e1be929aa6cf1e2c2c3536587da10729b1c53d0a6e13729b0c15f26bf1e2c2c1535d87120e5c3a9515ba01a378c20190228e0b1544336870522b64d6e24584eb094d4cd61c19334a5ab0cdc19981bb25a94d661ca93578d3e09762bb873084b3097419f8258a6ab06e417c535383724d469178256a62f1d0c87052c58c0a09c498b52a58e3e4a94962531d88ee4c5a439c68d26391f061ca87328f63199c1af86050dfe21c443987c10f624ca20e4c5ed03914d3e2a68832a69b124407b534b86ca43829a4c52d09b94d1e0f980c504894c469888870a68b18a49a1c3830ae21c82989d3130d994d062bb912ca67f0d6c0c18296a67b03143ddc2450f7611ba99dc5530e0547f632e91fca6731b24952871ea66f1c8c99ad08502c1441605d9104a6671f343d682168f731ee41225331863e0b2a997c071038d4cb62e781a2a6571a8439847c78eba1f1c16547b98f261ee2994c26f0306085c1978292a64f18a438e532584ee0a4a991c54909ea15fa990c1a30ba6173c38b529b8ac64a6a98fc4f5094d20de2a98836888b10ac222531d891613a425e531b8e864c6633c8712a62f0ddc313856d10954c562ba8734a6271db443253119036129a987c1c323154b3e2b492cea61b0ddc38f530b8c061c0a968c56d25a14c261ae866d0e014c1e41284bc90c7207443152fd81664bf2982c1f9072a096a981c56f07064b42980c18d056d4bfe3148720a5fb02bc00f52fb831a079a97cc27905754bde29b8458a5eb07e406e52f388aa4bc62e683dca15f42bc380529d8ae24a7294bc5510d924a5c38052ef8c064bb61ce92eba13a1c0a974c62710954b9e29e8458a5cb0dac3a185570e254b8e3e98440859b06ac16650cd86ba433438052e18f921e3a96fc5e903914b7623b9074a5b7420c39052d983aa3d9296bc1c325ab035412a52d38fbe2192968c6270e414b3e346871ea59b089c2e781a6a5970634964870704514b260c682b8a58f09a47ca52c58cd21b22961c1ad05994b06215846ea57f01b400f52bd90ea20742bf52bb83ca493295cc0b704594ade03990f49097212c39052b5a12211ba920c5e524812026404846aa567195c34252b18c5a1c82866d0cd052917f68468832813708b404d85fd08654abe29184a2a55b0afc955c34504514aa62a886650e014a9e36492a58ed221fa951c81b09454a86349871ea53f0474167529d86fa4a6e347871ea533035c12d47bb8f76202a94bc76910e1209641288828fa71f4c43a52958ba6068a949c8710ed21b32948c4330a894a3e087868b05ed4a360dc8254a51701cc1fa52558b924952944c03b0349423e035908ea50f178c0d952858f32495209dc233058612b409d51fd81da0a127a5c06d1e9504ee0b1806b23fa04ea8fcc06b23f14a0e2ba8730a50301bc911527f855604228abc4a122ad3b360368ecca3e716bc8f9527d808e0f7293dc0410349498e2ea9262a4f3175402491baa4ef01c417087e8a4eb01142e982b5034d49ce02183d8a4e310541ee526f8ba20f7a936c4d521dd49ae2ea804907bd49a62fd8204a4cf16d42d28684a1bb077c86e526589961054433526380920f72262c4c509821512416c4350791200e22288031059171e2e39254a35b17748d652618556069a92cc5c9079138f62e48e3c8bb7176c0119258a4bf10b42ff525d84f20bda92dc07d22ca06ca92cc4610fd9495e2f781caa46f016491b5255805a08340c352538ba6069a928c52b09b9493e2d19106a49b00ec046524b86ce42e2918c0b708ad48b6033808ca427039422c47658fd61d940c451f5893a0f2a8ddc7e90396069c85281a4a26317540d34f55867e08b2297c5d50349117601d81a088af115c297845c9ea31c948984f4b84a217a487c4ecd84a24342765cecd09623d2a720c38f05ed381633885be8b8b055c0b940cb81963902064c11701910fae1c283b2819b160c3e7883a81973d141f583fd019a019c7658f5108363cb479d805b08c646cc2f48f570b2e022c07281cb1c0a08cc047802f0876032c91683c90b8a484c7a94f519d96016c7a28463019a019c1f583fd1e8e3cb404580e51c0a023c8fa8f510bd2072c3f4823301961e0c3f883e5237612c47aa82f11d9d47d602d91f5047a47a2905c279056d44e62f681ca8fcf1f9c3be80a69d973b2c79f50eb840216fa34ac4b30d293d0e2d686189d97033403390ea812717ec049820490f73d0c76540cd819a3902437c5e52271033679183eb07fa21ec7a292310fee1ea43f887830bc6016c2318f2d047203340db886f022e3b3a437c86f019921ee79183eb1e8a3cfc1fe841701ca01a4796823900b221ec79d8e05011e00bc21d80cb0f02437c3bd83c90152166c137920aa493055c923c57d02e521be0ab886f036d49163bf80c6a4870e441a85241a18e1b0291fc5570e1d48f615786dd063548ee2e683dea47301948c452358bce) (q (ReplayFast.packedGroup 6 0x20b66828d590b9200a45a5815500fa339c3b9820721be20b405c4d059b0633f62e680431a09337e66f8cfc9a0b11441ef4cdf8206062266bc053000a008492d4cd588a21082026cb4b0bb64e540368cd51a5a34bc2ed804d1a72335c6918d870046459266acd830be6176c9ca806b00da34b45a58cd519be359c6918d051086333c6c74cd599aa35ba697cd67080e35ba696c5db00f201bc0734d2ba1da1c0a5a5cd8315fb07445a58d2b0b9e34642ed80051a86069c1558afd00e24ecc67b4d2b9a7207646894b4b9696330a690c303026934660208d189a3f347c66147618d660bf2337c7610cdd347e69181d51a2534662e782250349344618d8707057d2d2e5a58005006e176a670c107057d241e0a98155120d2d2e5a58ce300ce3382671c0e50bb533869c58d38969707442e781a5044a2d2c2ed808125e1333e2f286369697089466785db00d2019c0318b4a999f150c29984550bb6018c0348d2f19c6333c6958d2d08c633825a5c341069609545a58ce89a1342540c34cef82a605540bd8075003d339e2e480350f331e640c34ce581ca1082670c43b07fe020462645dd813e4e522cec07105c2071a0d8c2410bba1194897411f82ee1dfc83c81b30362031c2ce811f0ead337e06a85da99bb15c40af4cd5880e4e5a669c045271d333603680dc999344ec663d08b073d2da603a92569697359c6b78463123e278257ecd2303ae34e257dc571253a421489e496580da039a49ac69f09b1247601a85c912ba4952483c5a90b56007a2edcd6f0bb6241c0bd89391a72054c0aa8cd7126a07440f08965077e24724b2cd591a26359c21d802f041a17240c383ff12bb435c1e44935920e150c29985db02f624e422a89351d9a34e466b834b02a60ce40aa8d59087625741df801f0076089c689820d138d257667489391ab2054c0aa8d6707fe118c4b38afb189924d62a185db120e14cc0bd893908aa24d419c834b03c2089c9cc808512c924d66b785db120e0d2c1a08935007647744ae49359a72176c48389350a8614cc0bd893908aa4e641a58339044e259457e85ef010e441a57ec5430a66115457e8b6d1ab210ec66b4afd99ba2bf421d808716d20ffc6b34afd9aaa11846ae496582a6055400f85a90b6e187249ac20715fa259449a4afd80764e3a4b2c96519ad2bee043801e92cb08343218d1892bb4e4c0e5493599aa08347a2470582061c12483cd211a72241c48fcce90472348a483c3410696095444d8d6f1a72247c1a0834b04aa241c19c8935044e176c2a181530a66055449c845519ce007c9c5895d041a344a4aec08515d524e60a98155077a00f400f491f86820d2c12a8907126a35bc2ed8d3919a633346638cc903a608e448f49378e6e1c4a48fc3bf02a6055448f91dd003e441c0458900923f150c299803d08aa021c0428aff15f611cc57e4907926a35bc2ed8d390696054c1a081551272348412a8907199a331c66481d308c608e457f8937123b021400f490786820d2c69082550a8624e419c8935044e35bc2ed8d39273214cc670890708aa2d2c21d891d123e08340438b68923f342471d8cdf0bc6118c047823923d524760a98155003e247c6728964920f0d041a5825519c2054c0aa803d003e4e2c483808b123a33944ae490791fe241c672c20d08c6337a670c3ff169600f46704b4b9a22339468f820d08c608e45a54ce187fa4bc249cc5b706720d2c49a8227273216a42a18533077a4e6a49acd6f0bb634e49cc85430696054c1a0853302aa05e4677803b08aa477400f8ce71a42095486e89352396338249ac935127210ec2318ce4a1bb33346638463047224e2690c0e30bb5339e1df85db1a72334c6aa843b01c60efc690834b0682095467382391269337666e8cd28bb734e486e85da99bb118466e45db8a86054c299815519ae330c6b78d67080e49942ed820d2509176e66b8cc31ade359c93284070a86054c29981550bb64a166898cef08aa108451547e58fca0f1a2edd26500aa101c011815502a207642ed807d250a361c3b9859b0ef633b4674925b01ba0944691526580aa101c011815302aa10ec6ac8cef1a260764942859b08ee1fb286ed391198643740aa8153077e05ec00f804719ee04f468292652761437669c8d6f1986335c0aa8153077e4e440bd801f004235649d78d13008a33dc9d9815502a60efc0bd801f0042335c6b793af1a2643746a153b3827a34129d7c40d27664eba8b2c07d22ca46b29d9d0d71c794e461f08d3902a6055466b8cc31ade348c01181d700a6190c6c393911ab233bc68980e7272e4a142cd925aa723014c0eb80230876103403e87730ee2437c83c83c90b3621240d9939119d14ec60a18d76a6c34d846825149a29202a29d7c1d924a94eb683c884919d14eae39d8172a72308cc9c852058bca48129d4c05b23d54e9e02a83e8a74b17cc8b353a38332089a9d0c4a1118d4e7e0a98106a73b07ac446539b88aa18728eec15302aa47729cccd39087b10f46c14ced811e02a221eccd719da10f46b74ced8a8614cc22c8339069608b4676539787fa4a046b3539580f2039a9c9c0e304b54d86170919899fb054c0a8813d1a1a33f417081309a4f15949b04ced8422271a670cce1047a08e46934ce18a8614ec299853f19c208ec676539182aa054406e538f82a605549c7525b82aa) (ReplayFast.packedGroup 6 0x37166e293cf1ed551de2b492fea8eb0e4c85050a989d642a2a39c6a728e304b417b546f822e0b3aa36c50309f6328aa35c571227951a60e490e7038e01c426f545984f250b485286f728b1519e1b8839e90a315ec1cb8850a8cb09ec07582b6a8c70d6438054618d661cd2a2fc1ab04b15176345871ea8b70d5c4e753278d1e4c9aa2cc279214a0e3437c9396a8af14bc15e46a586ce1a9415b5455831a08aaa29c63122315146318862f27e904e639b86a102721c4aa27c67b032a0af2a26c68b0e69512e855810ca893060415c5447872a18c412b85ed2781502e38382ba90a32144a0593c0a88b1c1c15e52b18ada4ac2a21c1b905e951069dc8884a87f43cc26f543da3e2137aa1dc71f287342140ae54378e3e4a3c0ae5435a4c614b429e845aa86705fc9fb5105a686441466e52f78a564bdaa18c33d056d50be37c81fd06a150b61b3819b0cf60ae238ec71d048550ae33082bca85318140f98216a84f19849645425831a07a206dc15304f6428206cc0db01b1508e2668510a52f199427e9296a843279c0d689b4a83f01c40e5455b8ab61512a0ec4eb1945506e33f82baa83315bc89e5417868a095aa0ac6610d91504e1ba8cc723d55046845815ea81f17cc114540d86ce0d1414f822690a3073c428806d1ab1479e2d191e6a8173d2c428807102d5502608e8146a80f06b47ae5405879e4f42a01c345066e0d2c8755401868a0cdc15c40d981b2007a55acc1902322ad29ffc27d0cbd19be3378032a7fb0ae415d804503492dbe3028b6ea7f709f43399120a7f3154c52052158d3e48529fbc27b003d4fd61b390a1217609f42df47b9a2760dfc3dc53bd8d624ef29f9d3d1000a00f48778424a7e3095c9f4825aa7df10b42178204a7db010c21350eba17643ac1a84b8b86e62e2a9f5c10f03560b429f4c06d0fd14f9e97082d0a7cb0c649f1c18d03d52e2e1b88b8aa7c309f41a853df8b4e168c35e53dd86a242ec0fe85bea78b0d9c9e253db80e221429ecccc722794f5e845839aa7ab005c09b53d3835a3daa9e8c427083a01a487753cf80ce071a853c1f906ce01348538226a79b0cbc12153cb812e08129e4d0ed199e45029e3c19904554f1611493c385320d429e0c57b072e1cd29dfc6310b7d4ef635585bea77707f492f53b98fbe0e7a9dbc37502bd4ed6317925ea7670e3c1a853b183fa17fa86ec79521b94ebe090856b02b94eb629e8452a677180c99d539b832a07ba9ccc1f920fd4e5e2df869b038a0bd29c8c27925911a961a2822e8d371a6c35285bea71f09d415d4e4184f239029c5c18d03dd4e1e0fc8228a23f1bc488f41b180b206c29c0c35927014c7e2a4931ea5ff0e0497f51738abe45ca382c35d0e094dbe23a936ea70715ac9c352c986ce4b2271ec02d1c790b5e07882d69c630164718471f8ae21c7a94ec37d253942561b49094a4b300d492c528780c24a1a984c5d32705455e2a89308806700cc8ab526d8bce49b2938c04724e146561df91949083017c420509f86b2427a6aac5cf1aa933be1df8cee8a5f0124297486780ea219a8c6c04923194ba61c1908921064ba29b0d303223a0e92974c5710e3e0574345810f09b94afe1ca8631037a4322955c54b09061612950c56308fa4ba238fc3830e3d462e0dc918aa53b15a4950528d8aea0e4439852858aaa1662932cfb902823b8292dc5630b0541de08b9076a4af11f48ea512ba256057238ed0830e421c7429382c50f9947d619f8333045147ae2b5811902b947562778586a39f15943788585223e20e4312908922fe02ec0af51a38b06447438f517389ce42a2897c38d251943b62bd83970e614376215854f0a51425633c87109c770d1419a818d0451363e12b825b01224afa6c5c367061e063495592c89b0f0d649544d678c2e449a6aec69d23a935661cb91a29aab010411281a89a73111c226854485a7172c9d242d185a60c9c1684d2f80ca443a66fc15302aa337a696c4c90d75348e2f98d138bce18ca682c50b0dd133de002910699af01ac06e47658b9200d43b2404d99ae01340348ce299d302dc30c491f8b9a4562026cd67009a330c69c8b4b06960d046b78ce300ce018c6748255123e118c03f8afe99af01346614765a2ae0a3c3b2482d81ca079a3f6c01522e5014607085da809b01440268d8307fa47646ac840d1add01460268b4b1a7234146ac802900a2348c3f68d67105a178c029807d19ae4eb43b8482d80a2348c029804d1a0a356401480791696360c416807d1a261dcc2e78d19044a06a486f81ed05560ab467b91571b151fb60288d2300a6013469c8d051ab200a45a58d8302aa1fb4002806f105a33a403e8d130ee61dc411290df20f202e47188435239d1fb61df804d02a605543f68d1319bf05e4020801e8fdb01340288d231696014c6828d59005201f43b9910921be172441683cb031200fc0818cf680a301340a887ed077e33bc66f8d4300a24d8266fc04d1a0a35643f683bf19de010468985c9007e33dc03a8029169601f43b990df2212337c1e547ed9a0a35640148b4b1b0605546b380551a5a344c1128041017210d403e8d6f0ee6437c1e480e10b3633a423187ec9a5b01546828d59105a00fc67b85c900aa00a45a58d8302a201f43b987711a86437c884914d22ae47d40c48d8b1aee0a1c2e586df0d0a19546c7884126c1)))) (q (q (ReplayFast.packedGroup 6 0x574e30986770e21512e0a886f52176512a32ec0f10cba0a12167c37b059d4b0e0d693cd258557460a78998ab9f4274436555b822e556aaa3c38d2a8d57363328be2ab974a549968710ab931a9c099557d870a55f2abfc365070a55faadcc6052b71571e1208f6a852b0d5414a509f8c0a427aae2c3590e05570e11a82caab83124407b83490a894d6e081935aab7f51ac34795bd8f1e1f24a374c1d86f60e0c60e55bb83e60d6c3ae55b98cce1bfaa37c27728dd56de03c814aa9a70e0ca6992ceab6b423499d50bd817642f2a1dc38d03720e0c2b8918b28760bd2ad9d08d0dfe0a2e3d7875d0516085aabbd0cf0be655da5b7cb6f18fa181c5bd4b6f8c062dba6b3c36b1acd56c61b586710e2556be1b58350ab5b10b466755ab844e17ccad4c5cf0c31569e04c8432ab4b183430993bcab471a8439a4ca58cd23292a04c4f1281156860c886150455567e31b93c0aad70e2c39f956aab3b54e4388551d87065472acdc28105e956660dc838d2915565e0dc9595871a4322a84c3772a11124e249865ea6ff09dc9bf5593892603daac8c3930b6616e43199506ab1f1bdc1418350ab1b16cc2dc8632ab1742248419104a19b19b42a88103219956262b4856d1911561e1aa9574ab0b040c52b558386ba4ceaac0c17902f607a2abfc7452afb0c1c1d95559865e09d4aac5491aaf252445dc557b8e8a55aaabcc6290c4e2eb2abbc5a30c6945ee08e917aaa97552c3ea557586ee0e7a78ec3b71e3955ce1b88377183955c608c8146aad31564ab450bd821e1a2c31290bcaadf18049a5556d870e55ae18883b2aad3184433b870ea8c30e44a304e058ab2449c389860b0c223812ab3c385060a0ecaab2c66905290a4e3308292aac71cdca3c54c9871e5322ab0c1b9217953ce0dc912f04b24a1e1a294f29e3b018478e9286aabf0e340dc83052abe1e4c441871f26861a2c3129350aabf0c141c1857119ba057405d810f24d349a4897555d87221a8439f8730a82f056c087935523161c94a0b4f21870a1cfc3508f20aab70dec3e29089059605640d580bb04a949a61a2918a8497092c934555985ea06ac121555784aa06ac16542cd8d160b328bdc37d0d2645ec94e555586ea0e6aaa9c2272a93173caa4555183860952aa7c2e704a9553613f8350aa97422466e55498076069aaa3d089210650dc1a29104852706041495545a1664df41cd5105870644129d7c37b275d550e4358832aa830df4968553f809244c2167c1210ad60b3c970815caa7b060c79c553b870e0ecaa9cc22d04520104929553783b2372aa9ac041007e0ada65ad535196a1a4465755358d1e1a4c656553386ee4b42a98c357042d4efe31793beaa5f17244ae552d86d24ff438b552ba28a53faa94c369001a4db4a93c2bb008a0ae2a92c03903cd548e2b8838302b933761c18cdcaa4300f422b551f87fa4962a36d46d18b613f46315519aa324aa2a8ec39f211651aaa8dd50d27f9546627e86652525545e1f68424aa2b213c3c8551383e2097a56ec11d022e2b72a88c62501760962a87c5b50b5a1af2987c129261d54362e5861aaa1701c412c5509a8821c82a79c72529e5541e0be817b04ad54160e1930f00d60962324c84f0c91540e2bb8734aa034b8416554ff856e53740d2547da8fa51aaa7ec5cf0c3553ee0de8258a9f3189438d54f784f219ec3399396a2c31be48b054f58e4a0d44a79c24905e952c62d6861a858f420ca5886f106f6053c844908319ba0b1c05d87cd03e2096aa63d4c704b153c60948123003d53bea7594ed80e20952163c37d0ae21c7c163815ca7c31bdc9f054eb84b609542f487e8926f0da433c893692bb25740c45269812e49a2a74c4fd1935512e2ac91270c16512a94fc691253d539e2488544a9cb0d5c1d054e38f1e1e1c0a354e18cc203e49ad5473871e51ca93dd4dd24f60adaa24c6612891537e4358702a86f15c41c19089210650da995c3912655537615b85d30575059e0b3885ea9b701cc09b53b384f24ecaa6cc1f30f71535e15c8351030207c410b54ab8ad613aca5553fd8572173c9fe54d586be4aa2391c8830e45534e441879323d51c761c087b30e3953461bb83a0a99f15e40b554cd8d420bdaa38c27928e1532e1c086290489051603c8144a99315e4096816a8f7318ac3dc54c78bda1ae2a62c57b2155530e348848b225715ac895466f8ca619ba96ccf2d25b23702031c06300ce0952a60c345054208a2a25c6f321da45042bd85e5289552fe0e38f5ca97b1bcc1b393c5045214cc1568716a64f0de4993549f86ce0a64a4f54bb87be49ac0218226a97316c42db8632a96f0d9c33e86130e2150ee345810f287552d62a886fca967075c7b654b18c4a4d0aa57c661057152b624786990ce64ffaa55c48b225552a68a093c1294f1b5c3aa5439870615c4a1c9342a9170e0ca4554a584f20bcaa51c5030295528674d813d1dd5369609f8da4a93f08741a8549d80ca04c2a4dc345044d52660d68f70a89b1894a265497892a1512a4ac56b07064a740909438a9270e0496754918c56325214fc29f06a1523e13c86a105e95236a328065026d522e0fc8255219202ec312947d19b9522696f81c90e5d521e0e28256a90b019c89c548384b609542f4948180ce1fa2a3fc039057951f68429342a8f71f143c25451872a5142a3cc6a121d9) (ReplayFast.packedGroup 6 0x33ac8a6916f095a469a8cfd6d71ad25b242ec8049077a05e40298d3b0dea35c4203914319d601ac048801f01d633e4012807d0ee241e48cf81b2adaf5b242f38d891a76190c6b851c38dee1bd435b86b9095a0b0c8e153358ae24cd28e1d08122dd04ee83c914d238606cc09d83e8adab01cc265841507e92e763138b9cada75b340f656d189964a2ab67c6610c021bf2b66c1e51a895b2e37c86f702f25b242df8d5b0ba600cc6c656c98df21bdc0bc83bd0baa16fab63cd691ab6100c6624e03841e380ab62c4832d87180c69556c18bd207aab5fc37506aa09dc1cd8add0fa9553e1a2954ead7b496cb5dd13328cd0e861bb854d264509161b9826b07420c8412256b98c52447aa6cc0c529b15ade1af86051a55514637a9450ad6b15942a695f2ac1b0e34b06531b86d2155c98d56b3822e538c89e43cd8b920f32b58c367214250bc31b4ddfad625acc6ef47a59c6233b43be87a4a04f5ad4813902d080e4102813c4090822409ab5acded1bce10146ef56a9ad52409c805840b20595ace805840f20595ac6b588ded08064052b58c40108123762b54d6a9202a0ffc82056a987c21014b5456af885a1162b55c0232d5521264248f9ead5b014cb55c1d700f945be2f1916ead53403c2009026ad4f19147e55061a02a41842508eba831700d40c55441a8824c32b52c5650b0a447438f56a383063c9ab50c5350b31454e0728456879b454c1e6569f80ce072ab4ec0b704555a6e3038af6acb70d84b2d83b2ad330d943885697822e0decb07517b84ee45eaaa5d54b07454ee613894e4a6470d6492d8701a772211221bc4f50cca154c377848b0abe4c8c41c883b1032423425187010dfa0c8c21b87d0a5d70d64138860525d65392b4ac6792cbd5a4e3269691909e20fab47c5010b0d5a361cf95ef0fb95a2e1ca872ead1344742c3525f8c16497ab43c355073d4ad606292b4ad0b1cec89f44ed8abe13b42c147b9818a1ee2988d1570cda4c420d1c1a1034600142d187e8a91f0c0ca4755d3861e50929fcc36b2ba54ed610093b4a56315349fc449387024ac2141c283092549b6039926caa0f0d2c0268601067208b28e7c383239d363ea838d8e823f015c08f52cb86ce4b2a994c35b26511e8603087a09a57153469552a586ee4a92610c4ff09ee3082b41c1d31eed563e0a9958e962b44f458a56818a924b6e2b192db0b05316627784ff09ee31625c6c37706e60dc45c6567f89fe13dc591567d86be1c022ebc19f0bad59ee2b18565150559e641b89c2acef003c00280b8aceb231c471866511b959ce2b185650abe2b82b38c37523d559be0389188acdb58442c2566b8a0213fc6335669a1f613622ffc2030bfd599e7d384031f6159967ee84031fc1598e0cd85d6acc359346f45643ac8637a21fcc5a307f1597e1b48716a5b74b6c41c565d8ac64c32b2dc33d06660ae2b2cc56306ee44dab2bc5872cab44cc1d140ef81de041ab25c1792c95594e21083bd079e16fab28d26b0841593e1bb911ea76705449d954b3a9663e52b26d011080640a2b25c17d045159262a58549174125f62a6854912f953461ac94d0ac8f043c26f56458c020132710c20f041a3882b21c1d71ef959062a685491881011e0c98047057958fe3478693188958f61ab89d0ac7713dc52e50af86ee42ba64fc4f709de327a402c8050fb958e61c2838721cd58de2a58549147953061b394c0ac6b0da49b68716a347158c8d154b3a966372ab19c55908a558be13d962eac631b7415f562f869209f4a4b562d86fe583ab0ec1792c391dbe2b2876f02b558aea9a80b8ac5302d400f56278b9e4a229afc56526be056ab12d20f2c360c62b11c2bd05760d9c0d253dd86ce4f72b10c48f0d521372b0fc54d0a92296ab0ec17b03cd586e1c88734a55b0d9c95656198b9a0f5ab0bc33d06660afaafcc039057d29ce53995f8ab370e44355959aac2b0d641cf561386ae0d644e956118f160572b07c56526be0572a08c375282158369de8734a7870a949e152438dea09e4921560b9e8e37a40ea8f7cac13174433f5607868a0cdc15f56058cca453a62ec50109ee13fc62e560380d601b4a524acb8a9a152c56556018a9a152c61655ffa11244f29fbd0bb27ee0d42afed09d074557ee2d785a30cfd2b5e2808ad6a15f0d648574ad789ee2b5aafcca791522098454550b19b0e0d6485855f79c1e084c79555f58aca0dd4af9c5850f16057a63cc54d0a96152463c4a73abe629d41318a72abe7099c1368a84a9bb0aec32a941ba9ba506aaf8cee31b7e04f474855ef903a161a932c4ef193b140427b8c9c9b7b49946de55ed8a021b2aaf5cf931b76050c74544b98abe12e2af4c4ef0a0231129eac00f27a9579e2dd85b10d794416841908903f20e348824add86fe053c56e55e589021942967c37720f64b3aa25c3972895578e9d78be6abc30dfc8f5424384c2090aaedc1512bb605aaaefc5cb0c39090e0f982429d03060c1378e80a65b14bc996868908ad55be299956f169557360c1826f1e6156f6278811929c647aa56ed0890f8a1f340ac823f05950b561a882d504a92ad656e8ab4994b0decade4bedab9a32945f655cd8cce5732aeec309037248bc89755db85d60d42a27c30f289d57661cb947926ae04da32ec2e506290bae175865caa8b0dc4aa255d7a85e333aaeac5770e65)) (q (ReplayFast.packedGroup 6 0x5b2c1c5873f003a00549ab81332dde23dc44588cf1156228c46384ef2d655bce39f96f187165b2e1b096caaddf0e2c350830705ee0cd4b76c73f2af956d6ada87d6add7230489d889eadd3152446356e7a2821b549e056e5877e0ef48ad56e38e6e359ab70c39902e51e2e277878b2ce15b7e27781192c1d5b76b6d85010b055b6e1ac8700adb30dd438056d788ea1612a62c15129895ab645a857d2d595b4e1cb9356a847508c6ac45fd8bfa20ea47bc5610aca23dab59c1032d651e2e3c58580ad9b1404b4b56cb861a0ecaa18d4310765531637a94c4ad8f13ec03d814cad5b145c6ed56ab829a1e1c3ec839eaceb59c408c94e2a99b1a2c92e444588ee11129d0c0e3084143762b7814f09164374b3850d5a5a61b3280fc3552825403e1ca90c887d70bfc1f5500b86b2504a6ecc3611bb13f7e2ac89369e5f19e4792c36905753ab613c839129990b3e13b8691059d36d67978f2503ae36d2717c3c1077a185c05b90d4887f403c21f8e229bb309e417f82ba8c4322ec47185b70b5200341de80190172188444b88370c1221d480f8e2f103a10ec2c34d6386b2519a6afc27905fe33ee1c282f291230c3c0c682bc893333ec24c85590aae00740068107077a231c46b88bb112212848078475118122468b78eb4893333ec1de93a111c6231cb3a84990cda22d44518891061e3f7a448c015001a0ef4046889100f6376224cc3bd0b26357c00e800d020e3ab46b184e50a8e231cb3a88d70932142c467855f0b0620e480587d0acdb02ec0ad500b877a0efc805900f08be23029d0c01d001a041c46384a10b26235c8d78eb49ac30e0496d4cfb803a00341de8d952156358408393a119f5599e4678119111559360f187e8ab530ddc8d1556b8e7e0eca4b9c9730b05523e1c8948eaabb44742bf54f3a1c21c3c1b486849c93392423484611c8939267bc84631c9150ae2ab85750e7216629f6c3bf077a10746ed88b4a49b15cc26c51438c0618144904fb383a63df27d7d1431f5d3ca62b984da9c173ecc79482131c15457e1c3915e9bb7376c9f6924c9bb74934200840b1bb54fb61df83bd2012101480653858ae61662926c3bd249a0efc8145301872253ca930c0e50455389e1068e26a49b40e41ff9010a3a757bc43a43cdac9a10242079008806b00d41e651c38aca0decb364935a6ae24d439f873709ca142c45888e3116a12141ac96bb0b0d12f62c988d709ca00348a2810f0a8e14cc298852b0b52470c41c883b2112420c40f908d22ae228c18191d302ca04b4467855f091612f434588c1222649344748493113e42940dc8897034a50acb3e524d84f214cc29885b127825ac490ccd89112d474e46b888b02e615940ae955d070623a28e1c58312da1594096888aa237446c0a351af88fa23028d6c55526e1376e1df90229bab15e40b94dd39bb6374c2028dd49bb7102c2008ddaa34f09e41b39300a33f0d8cab54d7584d644426b9c5970b1a164c6b98d75215524d61df83c312694606134864e92db160c2b0855f12d925ce27784f712e525e627b850112f145be23e848312cd459637a85752155453601b93eca2873f2425b8ee29c3b039470e8f45041a3ee216dc2db2431443e2f985f704b53c762d185ad0c3938c608189b08f33019c8fd405580aa009c3cc4d91acce37026c4c35f0c0a1534381491d88762472626c48308fa3132689c0b70a5d341e870855702e50f2e01a83ca98cf012409d8cef270904ee09d8d7090871a8c26c413b8276210c07183429087065c69d413b8276210cb6b8d6890870f8409d8843084a498a421cd451b2a1afe2cb86be8f4314bc05b910c8eef02dc93543a18a020e8209dcd7102761ddc6c286451a750d0e37c834d06861bd431986390bd209523bbc6f90de656a235fc6e10d7d1506022926088a718ac3148c56827704ec2a0853108aa3464229477582ee3c7231ec069249904ee09d81df1a8910e63fb87772d5904ee69d8d710276065e3218d88827735c421c81971a4a074437c86f50c7a344c09d46bf87621afa09dcd3b2d9a07446b4813b2d92470c3ba8d90827735a42f18d3b2d9a331402981d102f216c42f28d911086341c3ba80490f425ab409d87708f4301ac011802519b2460467c47759ad2178c6628d7100a61bd46ad842100525ab43d0877118ce41e48a681b50d2645ba31ecd251a761be41a683430dea0954675863d2286179c6b44439ad9a331421c910f1ab510e61fe9262832f5b4c69296cd198a065c68384390eea356cb6b8d69080e35c23bace31198910e6b668cc500a634ec0e886f90dee05e43ba8d5b005201f43b9877121be41e48d68d8922ca35a41df85e70b7e17042e783c91b0a10e46b85165908605046c886d91af11dd6b6b8d691086469c6c84197ada60c241878d252d9a331469d81d1233e356c0148775221e5ab41df96cd198a014c0e886f90dee05e43b9877121be41e48d68d890bce16fcb658197230633e2887c40d1ae138c62078d950dc235e23baccc51ab600a46928d3b1ad25b1c2f19165221e33ac71887a70eea5ab2887c5e30052014c37a806b2d5a1dcc3b890df20f245340d9916f046612b48d7910f1b2233e48e980331af21b7c6c651659a4a014c69d91651b11467e8cf91a78dae36528cfcd252dae35a4b6480531a7617c48cf8cd91ae2101cb5591430ee2) (q (ReplayFast.packedGroup 6 0x35c25d5c40b0d7e35e25cec21119952e5e5cb862b0c4e2eda5cbcc8f0c522eaa229c453173a2e5a717c1d31a81388e0fc912f071a0d448c5804d00d6180448d82289c0f00341c681f904f2429406d81552a0e54d400f96032aa136de1c595028e571cac35b4db1868a0cdc15b4d73809214bc9259130989b0034058962892fb38c44d2497992f22cdc2778b3492f313dc2758b3e92e700342e793a49237003466f85da8fcb00a43f2807c91fb00248cb48f7801a566c9df48e9886a11fc62648e381ae05ca46bc607139d231e526908714d523062499085227522ee6b386db216922c6346930c91471f549c6488b8d1645ca380c0d7072643c225ec54d06b20efe3808582877b0ddcb0a4015870218b496d400d802a222c00693ed0b2e164c2c6916506821cca006c88b001a005446b84bd077a1d548a08172877b235c44584bd12f2003400a81732282531438591af2d5a235c25e801527820ef4a11891a877b0efc1de93a09117228c9f6816f0b2e4fb400a83bf11d2222c46086271ae6421c23190369147003445188b091570e4c94c48a3801a05cc46b96e902a222ac37988e90ac60ddc45d8559215615e44b988392106228a455c8ab001a22c2455c8d712fa231c47484f706ee22ac96d48dd8aea1cb245dd16f2c9e22ae31388c0913f0e44399476f8c4e417a006cdb1115605c446b816d0ede23f42c2883921060034474888b25fe473c44f476f8ede22ae006817111ae15342a588bb1c5e238a3b7c17111ae05b447b816d111636c40b888d70b0a20e4844838b097a05b400a88dd0a025a5c6db80bb0ede15dc39a86b3115536de006801522fe5baa3b7d6670edd36c60b891af11ad25a62bd8920916b0e1445a496785fe444a4afc56325fd256e1c096b8919f0e2c46749539cb2571c7eb492d870e4322494c1172385248eaae929a92431cec89648ef8e8a425245ac2ff24b9228e96888c08e5f0e0c8f547278a9a59f230ecdf303aa3e1a2dbc3b11f2916c61d881ee8b533ccc7ca81d31ed910f61b2957a87830e2c39740198a9a4af46c4400d801a0ef41e08019077e339200cc8b5087a0064b72443d801a03941e0c3c1077a11544518456803305c424288d6801b05c446b800d087a16dc2d4861d2086005482286411f7500362d483bf001a0ef4477842100323d1404581a4803316dc2d4861d11de00642d888ef002a1cec3939045124224b431389229243083c7dd47278b6e16a430e88ef07623fa22d8c5b70b52187447785b1208510fe109820d1f79006600683bd0032413405c843f0e4e388a48dc01520763ee4320903c91df05c48b788d6912f1d9c38147278426248238dc34d263116ee2a8848b02064c422c8c1d903a636da23ccf1f1e4e075c6d8445b81ae532221ec43d12ce11fc4af443d88ea11e44ad43eba7ae59c21e1c36107d50ce61078e06803b158c38d4015803a235c8d78014803b0054a5c801d117611dc460401d8aaa46b4b229164802b10f41e1801529724fb400683c1077a006400e833908b63a1405c43398aae5c0419c90e0803b16441e1801d002a4fb4272862511ae225c2c388450fbe20ec84692190e4e0f041de88b12c6616ea393c8b1111624a4310c3752771164600e801529724fb4272862502de235c2c3883b211a531431085592432238a21ec3c3003a0054a5c93ed09ca1894393843d0b22235c25e87550ab2188645888970b77188424c443d8dea13940068019298a42ac6c19371017216c421e873911ae161c42287df0b76246c30389528b7722ec2dd860711dd16ee1ba94e5112d12661389692878700542db85a90c361804a5c83c311ae0134b8043c3a972005445194c5248e0076a5c86f527da05c446b84bd0932007430085110aee0134855401d893205c41e1801527da235c272937100391266a5c817111ae12f41e193ed0b5216ec29589690cfe12624b4d4b902e2235c25e93ed002a228c1c583c30a561cc434596e902da1394b4c866111ee160441e87690d922372451c5b70b52228c30e46218c0e22ea22dc6f50aea164c2db85a90c360f041de90ab08b616c46c143c382da52e43a088d70e76587c39387250e7e4fb427283bf07861444463858711ba222c271883b021e4234b07831d2552238a2d8d1431252181c4b4401d8b6e16a430e934b0c410056a5c86f527da16dc2d885a9003a005400685bb2df6235c25e95e702a253141cb816d0c6e07e406b82551ab24144876875506d61c2c114835123760634aa78284abcf5bec0b995e729720e5437a83bf077a5c0c21080e306c607e4b7e570386c607e41ca86f5116a5b9407196fd81ca5bf412a55e78b6e16c431b5051899a0bc4af3449989324142b80c55722c95bfe39d8d66adfb16c42d48015001a176c073822703c246eab7dcd7327d95a4eb498586a63304ec1144ddb87064b6a4b6c369263123f62b1856511f924d62809040919f0d9439d83b29147156430d44bd919e05b445884bd126a376c2d883bd27a222d225ec8cf126a0e5c2bd857d077e007400a83bd097a1cdcaec850f274205aa25ec935119e53142a384e512da21143ef883b211a238c4638d6322ae22ac4518303097a3ab2b7cc359267512f600a801d026e238c25e88c6926b233c1cb857b077e0f0c34f84e3025a24d445556f786aa519ab7ac54d2d2d233e923838b0e7e) (ReplayFast.packedGroup 6 0x24742cc855d0ae646b408c88ca923b13ac9c288ca90f705bc443480384e641f21cececb10f63cf2146c42b100508d6a0188a10036002ca01810519e624741ce88ad046a354485d423584ee05ec009801b02f20dbc1c48387071604c4443889b11ca053c08b946b0de239dc76a8ec90f1a0a343ae82351db50e7648e801b0016500c0828cf302f605f4009817f1aa20d441ce88e5072e0e5409888871136045c76a81ad19e35604446439d86aa5474443837106aa09dc0bd8393072e05a444d88e50de2230c0818cf11d0e38cc11f82390739247600d800b28060414679817d02fe24741a88d0d1a8e2392686c38b1a19351e13b88c3219a237c3a28743115a234c1aa84f70a925af268ec8770fbe5a1a48ec5ab0b7a24743cc4d0d872e340639e817299e7002c009801b02a2500c08293bf0262503467988f3022e3402679c01b002605449df813102f605e468e8d0d1a0233cc164828f1a96351c3678d4ca81b229c9dfc34102a205ec009801b02fe4efaa01c00b003605fc0bc8107056d4fde302894aa3371f5428c919aa7eb1d4c8705219a4320e8a493c925122a199c49353dd8aca15c42b78c94a7af50441d153bf85e64e5eae482f49d3b11dc9604dd38372444a6e3c15302aa007c02893788f43350c9eb80b7272e0e1c0fc93bf20fe066c9eb80db0082343c6ad86250f4242940b68dc708fa120c6028ac528fa31ca6e3c1f9272e4f5c1c383612176036c6e980e501c2336c12a80711dde3a7409e8dc6a77f4f5c1c381f906c24f846e98225057a172c0708e3b84b633e412a47a1a7ae374c1c3836107661e8471d8225288938ee1c3836107661e843a3874527ae4e5c85290a103f24f8485d80db20fe530438b819b008242d41ef852d0a56343c8bb816d01ca038466d8255277e01c421084e328da145c55a8f0e8f4307e49ee907f03364f5c9cb838701b60d8485d87a1016e039466d93bf297610823d0c1f927ba41fc9eb9397070e428471d87a127ae03841c381f9272e429485093dd1c7605c412a94eb00ce01d451993edacca372a9eed3d7016e374c9eb8225057a172c1c3861901c2443a9ebd397214a0e1c85081f906c242b4113819927ae365406894eaa7af0d840fc838727c24f5c06a91aea7af45fc036892c9ba707e49cb8361070e374ca06950706a14efe037807504a9374e9cb803f070e036c08343cd879a374cb3053bd8b6e54dc79953a583d216a447f5397870e0d841d9817102da4e5c1a4813b05721be41a686f70de619fc36793a50e3633a411353a5869204ec15b82b90df20d34379950d274a065ca9a91bd01ca0384083925d03de0044a7553a58df2224c4e58985139e35a42a493a189ee5a5c4e05397869204ec15c86f30dea19ec3a5537584f2381c37b813b0e360b4c15c44e989d2530a663ccc702b94dc60f09480a6db1bbc2a887cea4bf080492f531986b25b62988c69d0c625a2a97ed08b227521b6131886ca5db13bc2c152bd821a1cc295ac55f1fd1129e33484a6a533124409284dca4571abc35485bea43344cc2c151c386b24bb28d7c1f9235d46ee0fc90f1235f095485c8973044d437637890dca35b0dd48cbd4e302b945d61b48712a2e7422489d516f8aea155c398810d0e65459e95a913aa2cb0d549c65155823252aa684c231083906d617093ce80a7009c0ea80531a1206d28a1c21d04460d4221cc5e308724e9a898c5750c7143ae389852b0a661cc485d8d0a99eb16b418182790b5e168c67a50ab8a5e589c22b508f86d656c49fc90e10c1a16fa086c5e521c217cc08650858d424a321e5c5c9093a0f2a828c06f07e940de2f985e70b7d40ae1ac82732aa93fa62a485829f7b0d64954909d1ac53db6245855f097524761a486f3067604ec48e4f278aca58442c046b78d7a490c35b4f1f808633f41ef8e6d8ba21c5a731c5f5012a10ca006c00d211d3966006960c9c6300349ee4e05801a58d26cac00d2865363e00693f69b1b0034ad24d79801a53c26b8c00d1c0935a600694f69abb00349df40d9801a03626adc00d28a1352600693f49a8b00348754d3d801a500a692c00d28b1345e00693bc9a1f00346c74d0b801a357266fc00d19bd33e600693a485a700341694cf5801a4e5a34dc00d0d3533ae006937499cf00349b64cdb801a4bf242bc00d10ad3366006917499a300348b34715801a1c52086c00d021916fe00685be803f003400f4ccb86c250c25dbcbb71cda118c8154bb788c211947314bab80d248aa5cec3032225225e2a68563112d2dae2a89310964700f41ec491d856e1a1a476c86b22951f963ef94668f3304ec6878d49051e33d20cbc13b032e342c66882131a791afe00d813080ab01546a2439da2aa0e7202ac0551a750d0e0e98d2481bf23ac478826111d9015602a80df176d065e09d8197173a345a0cbc20f041a336a06fc0df0df21bcc2e6861a81bf04ec1a6833b044e476438d4055827634546b88d5b0b92037c1038197198a10340ec8ce700aa014c6b490f31a49065e1a6833b0276039411340df9ab635c46ca8bab1b2a037c35f813b1a2a076466281d103a634943cc8cf91ab635e424e826f16d5037e6ad8d71176e36540cb8d710d7e35e409d8d15123a336437c86f30dea55dc30f950d086a363406f849b198a2c8c0f587e504a2013c67540df81be0d0a5dbcd850c8a))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9c45686612c260dd41cf87d50fae42248468893114e237c89e85192cf91c9e39388ac91e714049b54727ac26221c0b78893114e519c3eb908d11be1c9c469470989e21a44364420b82a2082a274c11709d11bb648086ed0de61b0c0a4958101be1c2449783010552341c300804d2176006c009813111e60e544438893114e226c08b82631dd51c2606f86ed2b0205cc39c8709060223ca481ccdd2a224d0a479c887114e2bec472470982921b0c49746ed81be22b40a886c30292560406f817b02f21bb410583970af60aa43848731062a0b94475816a91e337b4788813d1d751bb647c89128293240c0a4816f11a50526376814906d205fc0bc88f3057d05260a4958101be0c54480890311f223c4489c8931136239413183a30faa420c24988bc91e323c448987611196475423e88bc922721143ef839f06e6226a3b0c38f02f605fc09687608ddb15f448181510292560406f8913062a0db41c7820b21761d3c3764913920623e448989012b020c046a69613073e1f7440e88df0a0215342c185611179244e0a488d889eb13d47f44903910e052448188d892231594280890f8a9a160a486c5492d2d240e480890306ea002c00d817f02f2041c15f83691217230c85888de9207240c27e88c29207247448088f106ea05ec0bc96ab00f207aa480c0df11590906120823d1ec123ee34595ec8293037c0a488ac91f305ec0be8393235905260a49581061e21ec06f817291e30d541ab89148293224c0a488a1ab0223c4187887b0612228446948f182f6004c00d81790e6e57646ac88eb81c607aa450c3572b222e341cf87d52106226c4af88e48293006cac0800b061e04140a8887b01be16e42d5817906da082c30d87512b2205247ec8e9b1e623f5414793f68e3b1bc40f986290e391afe3009380866313dc7f442c58d924b4c1d142618c660962105c6f5072e42ea104c56503ab0d7cb6241498292244c138893282930994135891881bf07541c2820901be0ccc18682351141037e450820903aa0e1c1c2838b07120dbc19985b30026006c2de86b901be24ac47d893f13020524098817b12160c2c4878910829323ec0a781f302f605fc0bc826112220c2cb0e808b056e01e435f896301f2045c2818ed51d923bdc6818149058a082c3c3833081bf16f40ea838b070a16cc35c88a104120e1c1c4836f02f6004c00d8903061604c447580df0ae223c4480890d0d1e045c76b823904764cda478c17b02f223c434781171da2074c76b48f1924a098449e48eb82f623ac478868f11f224f4487c1ad022e3b4a478c17b1ed23ba40d6811711e123ae475890d0d1e045c774490b9f3a3b6c1648f5c8d7f004c35f490582f605e449e89010d1e3dbc0e98f36920708240bc81d5066605fc48148a1841207541c2833302fe05e448b88a1120a0c2c481c2b711e7002c00d810691430e141c3893104c20eac7e944799c86395c1648e36867318944a9823d0476392a104c1d5070e0e141c5838906de224c47288a1110e229c44d8277029e1bc4add878d28d507560ea86f311be075423c820902e20ce4376c5ab0b7a1bcc34089451b2d0ce600d800b020a05b42d585bd0de61a0437a83b10f3225244a3894d11e61534280838315f6583c4a0810f19f508260ea83390622252c10486ed11fd08260ea894b08f221ec19c8311060e0824376c17b02f234a47178d1a84131bb437986f502f2240c4878911121624141ae854d04ee0df465c8d1b1a82082410787cd29bd252e1d8833983aa1bcc2dc85ab0c360d0cac08339121e18146c24479929611e40ea494b8616560223cc88d068734ec0bd8179068634520eac17d02fe07541b2835108f205ec0bc8974925f16ac2de868483ab075444949278e4218fc2c2433982f605e49d241d583aa0ce423cc17d002605fc671835086730ebc0ea8db901ca05e423c83391c2211e60bc821304223cc20eacdb9129625ec1d6961d111a0d841d6961d12fe249c0bd817d08f207540708f3d04aa24bc1308f9e924f16ac2de868102f605e447f89271b6925fe1d6961d06c225fc47f8f3d122925fe1b0961d02f605f4009801b111a11e40ea80e102da3cf412a8d51128223cc4978131022e06b476a447982f605e4109847883ab05ec0bc81d5041e11e20eac17b02f238246cc81d51bf925ee0bd817d02fe05e41a889759a3e4e724a5c17d02fe0ebc1a883b102f205ec68f961d111925164a2897f129619a44bd494592ea251433289489b73013476590ba9b6b36d46dc8f6703aa370a8d6c0d704a942be0bc8f569e6b05ec0bc8f4f1f02074c7e64e159e6a3e5c1068e149d9705ec0bc8ecb075a16a279ec3ad02f605e423c8183112525d6333866d12e93b2e44683ad2b013b160be817f06c6592cb2283509b7307640e98db89d0f237c30288929c6711ec9624d5182f6004c00d817f070a4e5c67d4d4d86e20dcc4984cfb82f605fc67d4d4b8e7a5b4a6a3c277219934361bb8cf39a3a455a43dc87b123b2474461487b82e205bc461887b19e61cf445088ad110e237c472915706aa0dd42a8866d215e5474975826b10d6229c4499105113533ce2d585bd10f61a1c00d800b020a228446f866d1d8921ee43d8509118613940b8816f123a232c4569675110d247608188a0851b053c2b7828c90f721ec45088c302e222b43a185570206) (ReplayFast.packedGroup 6 0x198c1818105123a3a4a331c20b02d2052406f81d11da21d52153c0df03a2002c0bc8149041605a418c86dd0626006c0bf82a7066633822decf3501bd0a9e11a80df041607440b48319054e1a042de42a781be07440a4820b02d20c6433183430dae0c4c0a893c121760da40b78750846b0a9c11a46639d3e23e4331958c8d03232c0b946638292082c06f81d102d2340418c45bd841605a44a78013003604c447a81171dc90a9e13780de8417037c0bd81790b5105a606f834302920ea44854165827e050c6d34149922a037e446817b02f2037c7b483b103d1037e06f8f3d1e6e22340a485b90b6605f42de817f02e6054447c82a7115a0dac492820b071e05940b486350d722362153cf3d02e6037c005801b0d021d3c3318cf104160a9c082468182a23cf4446814902fa05fc9ae89248cc73cf40b980df1e6e22340a485ab0b7a1d3c10583670d0224744a28e9681bf3cdc7b68f9f111a05f40a4882d215a037c0bc822706d6198c005801b020a3cdc48089549edb05e444680df02fa0524416822706d63cf40b988f90b7216cc7b486d72b3e1d424aac91d04da3a5c4ac866d12a93da679b8fd2905b22340bd81791ed1037e446817b02f2037c188882c9e7b05e40be888d02923cf41b5822702f63da607281ea9ec315cc8774f3d82e222b279bc88d0292081c11a4f318d3e4f02790c3552a39037e0be817923de037a77bd2fd22212136302884c864311f431580c5064257d276bd13d211641ca426c47d0a9a2132465c8cb04d93b560f994ca9da30da418d4ecb868214ec3994ec9811e061a762c37125d53ab62a991c28c3b18747ab4e9f8b7216cc31b4e8786ce490a739c3931249398e0c893869caf47c4b344e4b8ab21c5a71ed2df03921cb271bc743247d38be0cc8d949c2307b401d81e89c1b0bb417383509c130ffc71e486980ae023c4344dfd84fe4d323cbc5d50a81047e08f87969ba70ab49294dc98012001409b4841908246d40194dc3807648b26dcc35f04e257f43814db586ea4ee48cd92ea9aa3054c66d950685030e349bc81f904aa070c1408d991b6a541c1a890f11aa235a489789b906c626a44d288a1136136d61c6937903f209540e182811b32336c0a9835106c60d4c05980af016e43c46a88d69225e36d44c1816f1af205ac2ae89b9135a5b144da4db5937226a41ba89ad134a347499d4d99871a1bdc37a90f10df207e412a8d97a18a3342140c38d066a09fc1408cdb237535a61c681f904aa070c379836b1ad2336c0a9954c9ad30dac379838d03f2541c88a91ba9aa30d9c9ba4d4d9d3e04f46e4443f887e38326a0c617216a49d41154d3d87224a1a5c6c303171934ee2738f6c9a5304ec8a144e986f613a2458c563116134960a894749a3f0cf4aa74d1b84ca53624a4c265129134562bc92989a0f0d8ca9d4967870a259a681c3031d59062e2e4818a92670cfc4994cfb8e7a4212679c44b1cc51c6e19d871a99d3183c9dd428b86b60a2a16ac38d05a9338e1bc92c299730c9caac4b8d871a35a21a3c3472c5d26061ad95b892ff0d54aa2497b86aa4dfa4bac37b2b7d258e138909e929b002ca94494b8276527a4a4c35f2851251e1818d2492875b2493c494182764f0a49fc37b28dd24f61838f2092670d3469e49318aee446492f922a925f15dc9158730922f4c0c4d749058aee23fe1b2838b1015226e140865e90171cec95e89208f770e2c39f935688df2da417c432186e6146428e846f0f76202c1909092875745cc41c43a78e7245ba130c36b0c2e4ae211ac8ff0b7216cc0bd817d02fe05e4130889b06c6592c1138601009a24bc48b89250c6a0e9c1c283ab046a038419cc3391ce608e47c5423586c6592c300804d125e05f40bc82270b6616f449f893101ca08d4b0e86b9120924be0be817f0dea0e2c1a8491786c6245a456c26d1159226e13088ad04d6226a492c6f32b5d098613088ff02f605f40bc88ad06c624948af426191fe16e42d9817b02fa05fc0bc826d0de60dacb2582270c0201341a8839501c20982495c39506a12496070822691ff037c48c814904e623fa45ec8bd2719245e2dc85ab02fa05e41138ce92c95061e0169149030d24560bd90af12273f4c0e98f8692173b1406f48e584d618ec9a248df86060ae246cc17b1ed63bac7ed8953059224c2469c38d05f9232e98d887a918715348e1466b8c5250e2331c26d1285168633586630b41229e9a48598910f1cf49ab4761857e1b7c15b46bf8602374a136c6bf11ca0ddc13646bf8d7e232c4438761114e0dc4136c26d12162362443c26d11b2221c1ba890a8d7f237c1ac86bf2826221a35fc16f0d7d17161cc85c4917b1f548449083120522de1ac938c84db237c35f887b04da0e8c3eb908d116e3a1cae28551118522de1ac826d07461f5c846933b116e05f40bc8367016e089a136c27304da22341b3830f28051afe46f835902f2234c45e826b04da226c47c888706ea1594b6288b7016e1afc11548bd91be234c2a683a30fba20741d288bc9127074c7c1426d84da224a276d0d909d909b613681491119240636e9580914333cc19390cc8e4f159489e46ed8a9a518a0a4c6ed11b2037c45680df2b020c3c0a4887b02e622844494149ab021bb40a4830f11b105260a485ab0b7a1a1a376c1490cc2560406f85ab0b7a1b0c37686810602)) (q (ReplayFast.packedGroup 6 0x11c42b484ad08260ed41db854909720fe46ab8d530a1e10643fd8cba87f311c425c85490ad212b420983b709c2143c6b283f90ff63302270c471097215242b483b709c21fee2c183b507760edc41c883b103e206425d813d094913862708d65083632f2270c415082e33021fcc06907f213823cac303129d12e62a485690de20eec1dc80cc88e31e5420983bb076e0ee446a88e71112157c25c92b50d1620e49e08807103e189425d810f1ab202ec23888be89730eec1db84b921b64ad23cac41307760ee40a7856b0232328c41388230f2a0574196882f0a9223523fcc37f1965104e2098171115d13e640284a8882724240b78889117e13e41db83b90ade140c404847b0826239c3fc87fd0ff6201c3ef886108d622cc36586250e72223a459c8b711c1104e1da83b708f6104a447c68b11b914a605b861728a913e646d816f111e13e4670852889f313e42aa88b8911f1394284888e8a53239c29488b3117e202623d8808928f010c8d2493b8e86359a404c56d076e0ee440449098a5222ca451c3d907ae0014927488f9112340446644f9911e228c2a784f909ca25bc29483b5076e25842408d0112e214244bb8afb12a2104c3fc87fd2112420c3ef8cdd2a464d0c38f934516d602ec08786250d16242449d44f9886a13e44b74909aac22422451c88f0de20ee41dd896f0ae2053c3e887ff128e21f49a188a30faa0e8a680c56b194644a4b38488f91ce14a4459848112de0dd41db83b91a0209ac1398271113a223c44a839503f222fc2b78957017643c48978625115211ac848913c9a0325bc29488b3090210d427c83751a021a544704d018a5222cc27283b5076e1ce420983750ff21ff484487df23d6233489f9073115133c623b846a996703144ab44f9996622e468584f92856238227cc8e1029e14a41da83bb076e0ee42ab88b3118a239c240854f0de21f443fc87ff088218043038413112a13e41b5931711b533ae1ca83a6996733c41ac8529076a0ee445988b92676180c24092e28a5314a44b7c16f111125ae18f929e8e8f09e4a3945298a5225aca15874692af0edc1dc856f2206057a3a3c8e70a52255c3a388af117e4c0c44287df0c42189ca1c83b9076e15c4440876b08e2031408b8b6b112a227444795991151255e45f896b0a52155c2cc85730ae20e0c4ab88cd23d613ac675495792d614a42ab85990ae60e0c4b78793110605c4a99895692df47ac4b848a3876a0ee4320864308812026a998627101120863b5846a8a53238429488cd118a15ac0a783bb077213ac9b688208a53228c4b585730b32151c29688e10a52342c0a788c511b613f465945298ae62384377896b029e0eec1dc8d0112de14a43ca913d11521a9c26e810f2a46239a680c57311c21bbc451896b26ae1a7c1b784dd021e3404685c56f117d34060a783bb077214a43ca815c9147228c4704ceb8f1e208c65148a399d625bc0b888af1146154446248219042328a675c73d0e3233ac1ba88db21622312451c3590dde053c1dd83b90fa2228a67ad36d0f1925be2b7857112dd33c62a988b899d722bc3a088e699cf19942a8915d1b0d33862ba873d0b3125ae28384e5119a15ac65188270f2a59c44b58ce111ce05244574ce18ad6328c41387950e5d25ae283896b119a15ac462814f07760ee49b688e092d7141c670856f0ad625aa670c82109ca328c4664cdb87220e9a659c3b507760ee43778665254620ba651c3bb076e046425d44ab86c245b2254c4a90a3612aa09cc3690cf204e2164c147251e1b22029c2c900a531367d98f468437086c4a046ed8cc242343764bed81b205aa5c6c5012cad2dae13983a292b34074201903292ab0b841719362929f09e4792494787720eec3e749458c16037a49cc4f722ae2dac43a8523103a0cc2498c5570e2d10fe710843e925f2fb45f58ca30cda32ca493c38d060a4d4a48ec38523164d540dc83450d1653e412b49198c5a447a405c38b06ca156440549159b924682485c1ff0139230e3ee881d0faa420c1bb85630a9a249c461490581ae0962480c73f07811b1639e88dc8d2b180c75646538ca61b1434a48ff8cbe14b429e845924d523e60f08dc291ef172c2fa80de8017002c6b448f580163542405c00b1015236600588fe9197002c48248ad801624ba446c00b126121ee005903690af002c915410d80160432416c00b211d0e9e00583a68e9f002c67a47158016381a34dc00b18991a0600588f6801b002c00646638016396232cc00b1c0918d600596528b7f002c6c645bd801635e22dcc00b1ae116ce0058b8c8687002c6ae40d980160362153c00b128d09b60058d16846b002c685420b80161a6a0bfc00b127105f60058cea82f7002c67341798016336a0b4c00b10ad0526005871481bf002c2df401f8016007a02ecd290349006e02e91c480271964389400b81be0d0c10581d102d2198c340831b054e05f41368235002605e40bd92d91f7616e42d980e301ca176c92182d50c6a002c3a785bc8017082c0b481490d02037c0e8831b02fa0a9c00985db24861d34005801b02fe05e43838ce08e9f08d42d5c63f1f9d09b610580df03a205a4340831b0b7216ac1b3836904da186c48c89590c0a16f2340c2a704160c0c43d46638026037c0058179046a05ec96c8343054e082c0b4801b01ca176c0b9838f2176) (q (ReplayFast.packedGroup 6 0x3d0e2d18f42a7774eec7dd53bf870e07e41b190d3275a443c30c53bba086411632090448f3f054c3cf517f8bea18627c1c18d280242b26f6cfcb1bda075c7bf4cd1870e0d8c8bf915f1f06431c862916119a13e0e1c381f929d645fc0088f829bc33ac46f0813d1e054ade2969251256e13629d6c22d0b9e089a7bdcf7b03ae379a9d2ce9f247d4e76ac7923ea72f15342a58ba6a72350bc06f538786ba289a3b6c4f702061604148876d10894e163328a24a6eb120c4ad43ab87560e92797c67926ea3cba9bfc41d007a10929bcc2790d4e0e34181925d05764dd6a939144a6af15dc30686131ab6215c88c53538a5a4eb29a4d19922894cde83d9094a5371c9499b4ab986ee0dc455c4c87990e320c94d8c0ca68f255c537533f8ab2196299bcce910ad4c7e86c83a4a62f0d0c44653138a92287a97fce9109423e9297ed435045539ce0fc8e72a5c71cdcb6952df86b229c2969c03d1d054b160a994e690c3123c91f467786d619dc43052c386aa328a8a3c1fd045924ae37a81f912550a162d185a70b4a0a148a352bd8aca57ca95cc735124a17a40fc8636a567356c68752a98bf2569a951cccf0e6547f6398873323fa575a94cc12f024e007a947cecd249d4a1e13383a2a4f3189c74e474786061d1a928c52d24a1493e13c82fca47f185430780de8fdb1ad435687eca46719e485a522d8db61b8415d522b8d9e1b5c15d429f82760a7a62fc4ff09ee317a5f6c39317d924e60818938a3df410478681411bcd25664ac8df2a3ab4dec67451c5891e197a8ddc01709224a428dac6130d09469628084f71951466e28084f71905463e13f8924a2e70d64b2c4ce38d1e338a8b7c1ad0595457696f81c91b6d45262a685610c5615fc8a1d6910c9d44a621992b2a22b0634856822b0e0e5002085c011000a042a888d4371071440e09e8ea6995b4994a748cac91a7071446950db8cd21b32078c0f104a90eee27e8103077543369fc8234a17708d4b4550af86aa27ea34bc737228243b4ab48696a13f1cdc9fc91410d2e43b234ec73727f220b4ad883430d3a5a2a253c4fd094d1a5e34b8342a127040c0a3509181e6536a847c66902064c7a845c62b231d42162a58a3ea0f7184c30680dea06f49942888fca9fb70c2433c93909fb319a408182949f6718ac74e4f8b988e58fc5fc4f83a18e0a127b7c5a724653db61e884569ed336244e64f3d8d6e0d14b584f358aca3cd279bc54d0b0a436441b4f358ac22b42025c3d100953c961b386b69da31544ae24db5822e36d2756c56d2a113a7e37b91149d2f0ddc1ba8ae090d31d8c2d043b5876a21a22d0c3b50b41000e1da80028ec70ed43b14757876a1d5a3afc3b50ebd1d661da87589cb307ec2de4e218372381e8978e0581c607b26e1d13d141d36e62aa850d19c1369e9c593e3060221426c6c0db214a04da426c35f109935fe2808c8a9af34364b4746b7a7c21ada6b5cd6b14c135c61ae96c49ad720cc4fd4d65837235926b4c1b9060a359698080bb282d17f62a685fd12213576989933e9aaf22d4b3789669aa7420ca2e4d518f1a1e3c3ae87c92b85345e2b78d169a3b0dac1d34d178c56031489d90911d393296652913c91b70da4300870711b5129e08184a69a170ddc135907b25fd34060fc9597225e1894660c0bb1d3932f623e897784d62e32078c0f112ed32ee1bb83570926098c83d47678ece20ca461c26b118635d2659d2a921b213d2651c26b06e644da4bbc071026d25c618687a092df179437991cb199e5ac484a82792a1d258623a862d2c9d255e23e86272c9d254623e96b6864309ac190490986fe11f406296b491cf19e43a2965a91c309e4180943a91b70afc0c0953091b3230ca6848d583020a5a466c78d10fa1c7ca91868b021e22d242ac35904d62152462c47b20e922ce2f588b2917f043c92e48b98d6622d2459d0ef07f601bc6ac46998d461a6406f48af83fe16f2454c2ff0f41227678e91ca912b0d9439d8712911f0e4435587349113123c9ff48618c261c5a402c0d71ab11ff6315837f268d0fe62bc817d02d50ed61da83f88ff707f40fd92908ff33474ae243b5876a13dc462410d8e4a043227cc6051b7111b68998d62882711f4b44930287770d5433484f9073d0ee61cb86b328e10ede41b82632b9d0ed620988d510c2104c46a83b50ac61bc41dd83b908da0edc0b688ae88db104c46a83b50ac61fea1dbc7fd11110ed61da88cd082623541dd83b70772239c2bb846d1112053c2b287f9115e0e2c447880511c21cec39880cd1ad613246bf480591ce0ed446685770ff222bc447841311aa11b444485651009223e20988d50a8e153446c88e090c3152446247f991ce11b44448375082623542b283b7077222fc23e87f90b0e255c44e8839108a02ec1ca88070fbe11ac310862521e22252236c8bf08da104c23e88d488db0ed4466816d115e104c46a8587117e0e5c20988d50ac20edc1dc8839108a201c3ef846d08d602ec312862b2992227445490f106e24ee444a446d876e0ee42b0846c904f43b426684d72059201637788049013034c067801e900b0eec1dc87fd829e03321dac3b511891fee1dd83b90b061fec41c832506461f42276c54d09da20ca3fdc3bb07720efc195832d0199138613883a2897315ec40544718dbe1b8438943b5876a0fe620988d4876b) (ReplayFast.packedGroup 6 0x256cae38d1714a5571e4ad899eab87570c54f8baf26c22eeaae1c95b2b8318ac64b55bf8ac24ef27bcc3b11fc92a7e54a8627153d39a64f6862713c1332e4ad862b15aa5a5c60842a39f7e3de411c8e6884bb099c2bb873b07161cc435488cb0a6644b42f287bb06ca1bcc12e91cb0b4a17ecb4c868506a20a84151829d1995505639d907b282a5a62adcc16d04cd537e5228a470742290a8a7c477229d06fe04181bea8d3054cae049618a96258202ec5cf00b94ef62a596d6a5830ec49de52b5a9be51a2822c47525810ac63229044853f0ac414f50cd8e6e4332473c30d11cd3b561328ed489cf139c95a49518ac22542255c385095556c61ab91c08b7713ac2dd472b8bca1caa9c3c355270d2ae61ba8ab8ab5f07e489741b583c606d235fc38d0d7d1d3e1c6874ea1d71cdc8754cc786ea331a6e3c3411b8d1c561b387148f1715ac3c54bd189ee5a025dfd68717a2358c5df55a781f253faad2c357077d567e2a696dcaaf713dc2a4957aab3722dc528559189ee2922ac7c4f72d2d563628083beaaef11f451d4267aaee28ec23e8266ab0313dcabdc355077d55de2418266aabb140496d555986d205ec38954af88fa2872a31c47d09063092a07c6032b894e5e1aa9508a2e729c44dd89d5142e280ca31818d061e09e41b394ae9d3b26ec4ea8fdb142d0b266d8866101f20b226c5d13b133d217642287df10b92b3e2c285870ac213dc5674ba18e4a52dc42b49778602063488981c1281d099e1339246888309ec0598106877b13dc2808a5884cf099c4bb8441077a2e9c9cb8b9f0ac2161441d8845211a1f7c6b18b851742361c49c8ba50e8e2dfa1dec26712ee11041de88558ac228ea1decc7906e6161442287df2c2a2912133c44112ee215413383bd13c2152c2b096d7107642344f5883713790ef61de8a5114a627241319172877b0dccb09854b0ac2258489b826313a9099e42a826713c2152c2b096d7108a1f7c4f583bd13d9099e2a583731d3a2944529835922e6158caaa82670b0a293c4d7883b108a42343ef95c528c65a1c30086611b1627da74ec3730a9615844b096d71076211484687df250e5a1c53889bb14060d64ae294632aaa18043308d8b14dd215674e89e12ab23cc4312885514a155661b98a51149e0d64aaac5012d193a762a585612dae20e442288070fbe3a74a88955184d635d48398a14aa2327ac6b189d892ef5444220897713be28ec523862d2c6e593aaa7c3572ae925de2a5951112ee2784aa6c95b14a525dea8884410a961584b6b8839210625dc9a3854b0ac25b5c42287df06e62584b438a0304d61d1c8398a1692ef152c2b096d71072420c4bb9347aa6627b24bbc54b12ee4d1aa88d51108822784971952992ee293aa88d51108824b8c4ef8977148508be87686a90d5e45041cb92e302a20daca30907b0e2209742fd9267285e0a8411755118a961584b6b8839100e3a7442287df08825444a9489d9137a55161ab9466aa6f09c45c655118a961584b6b8839100e3a7442287df088254a4a88953193b25bdc4eb55118a961584b6b8839100e3a7442287df08564b8c4f49461072e1bcc2bc8151171a2764a338273064a0c8c4d195110fa154a622092e30ac2152cb6b88450fbe20e44038e9d12ee284c1359072aa231224a2a90ad0bee184c0fd870b1159453e31594f08883110450e49198ac2289c4a889c28883246450d8441092f13dc50f4441ac0215842158581107642344008a27143e4cec3018323229e110424b936ca9ef20ec8469679144d51861cb80b3015e03841fc4e9d8af25184a64862529ed246650d89db1d3a4b8c48c4e9d93b63a7448cc54b143a2464514550386d219f43884e9d943a28942a585612dae20fc427862b29e220e44038e9d2a06270aa78c60729e1540e28080bb1ab2043c41e8787029601e405d8d59025604940bc80e692330e0448c486d86ae21b21dbc359076d53e6aae8492a9ef02ec96054f184ca1932491c5010ac6248a8b9c54d22e553a6a56867b01bd17fe21885fea9cf1b5c37084dea9cb1b5c37091e4a9c71b5c37084dca9bf2da490782e109bd536e4a582ad0e215366a5c8f44a82300f41ef515d86c615dc8ae94610d6617a4a0f81cb281e18dc45a80052821534608788b89ac318a46b054598d4e5162a07d40f0c6d014e2f08052a997075c7c3540d83b23d5a881c1f9038a503416d4953a2063be219cc33912a553161e884209ef73dec7e04b9b89fe14045cd42d98d5a1ad416c52c18ac24b02a61ccd9044d52e6b418fbaa78b1c6c1b193c5076552ae1c588ac98ef140427b8c76a81f07f4a07425d8c72333c12e52918aee1c942714c7f8a0231fa385c70b0c1a4a42a4fc06b21ed4e464a0822685b30b649c8547d8d66259a00ec68b0c4a0072a3ac50109ee2ce28d8c52b236151cea598b69084951c61a280f719b1451e8e59146a8df15dca30546d869a089aa2ec48f1a715166359874aa88b51144f4545183f602728a3d1470c6d51164f5883313ad50ee35680dea853123ca145435839e136aa19c3ef00ed50c611693ad0c3106fe1f781bf00ed37f60938dfca8531ab444d542383d65b0487c5417832207aa626cc4d1f8550462d281a68dd74fdc37552ffa5fe3f1aa06c6f7247e1c6aa01c52d0a56210a9fbc41d084a4f0e01e926ea59b07e41b192cd21a5)))) (q (q (ReplayFast.packedGroup 6 0x15946028ba5211244f462b83072a8e07544ea4c5783aa2702602c5650f760e1c0fc8971177a35c45014bbd8aca562c5d2c83925552e6e18394368edf11d44c94209837e2e6c1048501174a2ef44c284830edd2ef628086f5070e152c48896971076423441b934f138226fc301913f28de09e417f8361009a53d25d2c6f5070e2e9c41d8801211a4d3c5d289891326180c3d0936f013e429a5d2cba7107a1da42bb8387174a1e841d888fb0e612e962a585012d2e2e9c41d908d269e20fc42789f713de11d4301946f0c4a191a104cba5133608244e84ba58dea152c0fc8ad320e2161441c90891336180c6b8913d009a27fc2558a12973715f437d874b037e152c5cd8501174a20e441d908d177a20dc6028984977b42349a78bbd133e26249b58c118786262a5cdcb9b14de158c0ea89d0980b14042a589112d2e20e441d908d106e4d3c4ea89c1137e0bfcaa34bbd83f20e1cac58e4f1152280a5d3c501174b120c2c34ba1ab16550a5cdcad3070e2e6c9de8a4e973707e441c8a6f2b16266a426c62b04ca2132121c379035a090a5c2d2c5003d2dfe13281f306fe10ac315933c9693060c9994241907242241204acd8aee0e2c39886af0d52232c299912d174241ec0fe93c48dcb0c34a5686790dca4cda565c08503d52a4e27b96b2921b27d4b598a088dcb1a8c372476fa3a63622133c35f196506fe0df8267177a1dbc5cf8ba90ac211f43dd8ba52d1e20e441d9089211a24345c2816d227a2a4a486c7bb174a0e2c5cf96850d6651bc5d3934f12a22dfc5a4836112ee376a3b7cbbd037e099c3b7816d0a9a14642a3851d121a11f43159167159a232c565476f977a06fc133876f0f7631cc1d28839211244ec5cd476f84ce06fc5de876f02da26425f0c26922911dbe1bf81570ede243406292bd1a4e2f4e2809070921b31c4639968512191dbe1bf890918de31cc28089112d2e583c41d8c05021e4234359876e977b06fc1338bd3173e59249b08bbc958b151c5628a4697a706fc133816d147623044c84bbd82da2a4a5cdc16d15992b164658c78921b2b146348c0509ee2432561c7bb148d2a5e316955c8edf22d49a78bd285470fb4a01425d88ea27820dfc48304ba06fc54b826684bb099c12e87bb037e05b4151446f8ac2158c56a42a38a96571a12ec1bf04ce0a8c0df825d04ce05b42c3883b211a2674301899b2c0a265211ec99d17324cea0dfc23d037e152c2b285851072422412082670f7609741c2830708a627842b2854b26c22b0c5de445384f250dc4f6423d837e152c2b285851072422411e8565048344f44ec423d84ce09740df823d0a9615942c2883b211a0904359946f04ce2b6c5cd8dda84831acc45a8ada847b15f43a583c317c106fe2a585650b0a20e4844824104ce0dfc89d92bd02ba043c22987bb0c7244f40df8141047a256c608423d8a160c1c237808b1b7608f46e7446f8d4e0c1c23791ec88a706fc2a585650b0a20e4844913b23350be62a58453106e0be20dfc26704ba09040df8cca88a75a5c60742f9ad2e2d720dfc4530aca152c2c2883921120dfc0ae810f257a44eca3786b30c4a22d43b781bf16a635c45bb41bfa27e1acca3780bb07160d8c1d882f905ee17a48ae827f228e06fc0bc476f907e213ca7844538aca152c2c28839211244ec3b742a382da2b5a120c24104ce0a8c54b424184ce090415187bb13da0a8c62b854b0aca1614229883898af152c2b285851072420c38f868b2112548c087826704ba0a8c45a8be18aca27ac561cd7113ad2a5e0b6898688a74224a3589d88547099c12087bb0a960a8c229895b1585114e2a5837f257a03142298a96958705b427f8ac2952f13fc62b42a384ce09041518a970f762f8254bc267054605b454b42a38546099c12087bb1cd2152c4ad4be182da267a151c26704822f840b687bb05452f8612082670d4e152cb16810f116a161c41c90892276159412e87bb12b632646b88be09ef3267441b89849cd3152c727d697142d332e2a58cca9c8b20dc527934f16a523a6b4b89d88edf152caa6424198ba09043b742a3952e267a120cc5d11d108ee15182411c9e08ec7224ddb87160bfca3e925d1b1717a4a0f407781ce01dc0bc4ccb8b0e20e4844913b192f5a5c5054b9b86160d841c58977025e51f413c81c10c6e17ec92181552c56176a5ccc35d13112ba604280e695b7152ca2248e984ce15f428b8f788edf15f428b904084bb1dbc12e854b11d2317c9ba84ff09ee2e62474c76f11d2099c56d874504ba0d942a5816d0c72413c574957d199627b2574c54b12b6161c41c908315d12b6e3b7825d0a962b6c2418b9b2cd6114e1c0911f09fe114a0cec17920f608b411581fd19b2067406f4b87a86a136256dc76f15b6099a574c9872606278256dc8e90afa145c7bc9040952f152c4ad89868edf120c3b74a9582f64ffa3b7c25d04ce2a5428595b90e8a2b6cabf854b0ac6161441c908912b62a5c27b876f13c12a5e54b946b170d1dbe31c876e95b71d144f6854b14a618e42b085851072422489d862b15b613dc82f4a9d94a6362c4f64a9584ba56e454e850115292a762a58ad30b0a20e484195c315d22a749a18bba95d3152c4ad8ae91a2e325a54aca95176339a4315862914a52a562a595c92b9e2a546ed8bb0ab9f161c41c908313da4c0c4c355c98a96) (q (ReplayFast.packedGroup 6 0x5a60df893502d20e4c06b94cf02560494a6481f906d643c40bc8255044e17a448c4169926a06fc06b94c90afa03b42c28c790eaa23cc0b48187158a13843ee881d10aa100c5e98582958b2dc45b68b7316b615841b8959e830f30b45b08951184905a61c980d7299e04ac092810f2992081c0fc90f102f20954a7581ab03a242b418a8e171cba023c56290ed0d5205a42e08191030e3ce2562cc2f181625ec5eb48f398f224d40df80d7299203b42c2871929be30ac4798bf2958731dc2c349358b0a491a488c74512d916160b680ed0b0a2b0c07689912c6e03b49b08a3a921b244486c8d888b0b161407695768b0b2434076899101da06fc2b28ac50b0a20e441d9089227a28245218935115228ec52389c72d0a25445224935a11a2b1452389f52d0a20cc522490d81da55dc0768991148614042c38839210617769818a3a88db28f427b890c880716142c3854d18fd03b624180ec859b59541d240ed88da03b42a581bf01ae53242ee82cd25c6100cb09892306e2519c3eb87dd211a20742c2856117e230149c08b769247248c50585611e6e2852491cb5f16ba1584b61440381ae3564095810f29920e4c0fc946129d6095485681ab080625ec4918d631401248e2a587d70fba423440e85850ac2503c5ef44038a96282c2b093bd1076423449142cd8bba03b40df80d7299211b449a82cd2a6e293c2b093bd108a1f7caa28a12859b035c6ac810f0af2532425689d10a022e342c38839107620f442288070f8a20043c387df0296051c01289c90ac210ac4e0837128ce0c7c16682cb0c4a2efc235809f0872100c41a493581da11b40df80d71ab204ac0b694c9072615f40fc946129d60954a2390ad062a3fb43aa836b044e24669b880e68bbb11b407681bf01ae3564087816d123224d450e8561277a20ec41e88010f0e28942808607029617749b74bbf8a022efa48cc0ed037e05b423692e3143a15849de883d0f0e125c48c80d71ab2043ca308bbfa72a052a49ac46d01da06fc0b68935177e270c0df85010b0e20fc42780d728c24c141b586252172191e3008646977f05b4512493582da035c6ac857d0eaa43b42668935144924761ad827702065592442c19303dd11fe182891c88db120c0df80ed1ad211b406b94c9177e0e4c06b94cf021e53242a5856306ee593c2c28625107221143e287df08fe4ee44e0447f910a06ac482446d8726035ca67812b024a53242a581f921e205e412a94eb0c4a42b4665847f08d9332e2f494cf024a04ac665446d81ae53240fc8393299e0494095817929d642b412a81ab021e11b26b4c48301da05b451481bf01da05b406b94c90a96158c2c2883921062814aa08a1c99970dac863819c97e320dc5284bbf93aa0d5c50b8371073e1f74b1d95ee910b0ddc165831f2ae91c860b68a1c88ff158c1bb964f0e4211fc44280e70fbe022c5df446d942e25ec5298bf10ac211b49de4c998116039a638c56306ee5632637c371142d31a6312946e859b4464166825898af0c2ca9d4c058c062dda5dec1b926aa0bd4087966d1a3d2e961d895469737420c84495231206043ca1e4acf871a45b2549c7570ee129de06880d5003d24a618481b9011607b2076c0ed248d1c5618187149247503c50a492186b22672456c8b714291c5e1ca85770f8218bc45687310d5218c437981f906d61c5c83d8e632b391c5e1b5839503f2036c4908533009a541c30080b320fe1c5c687819b0cea0d0a490c39503f24d5c925907f0166066c9594863aa8229da2bfc6070ca107562b28a9281db03b43dd81d5037e15fc4cf857f070e158c4ce8745087a5b2c08489952556260c4c484f7020620f475d87870a165b1c4c7457f8f76152c4318387177a0d14490957f0a964d842bf49218aca4aac41c9089173644f450a486394e255fcb1d8e4e8aff282cac78a4881db07540df83870a9603b44cd899d0906140400e899f0aee1cec398868b159e20f43b486ca803b1404241854b0ac6248c2bf898b107220fc8418807109e082400589850c0e19444c181b9060a44bc12c801d245d082605d9279132503b60ea81bf070e152c2b2820901da218c14589290a025a5c7278583138215dc39d88cf107e20f430384830e62283442787690d161b243288669134e0c2c4f748638aca218cb4289d514de181c24192ab0a0220e441f883d100e213c3b48651137606e4182892103720e1c89782570176294c3129044924348bc34586ca8ca309bc32848638aca0e1c53889d314da44fca3786070a02120c95586252d2620e413790891ad226e2076c5650a9606fc076828b12521404727858310c62482494c54b1426120c494428b942a5b3453640ed83f20d8c1c380ed2d0a002c05d80d52556294c47a8839124a3a7c403827f208a0674312948681db0d8c538946f255629443128839100e411405d915f277e070c47a8179125603b46fe42098aca06fc1c3854b177a082441c883b211244f4145936114150a2e841871f0d164224a91810f03f207c42a5955f116a4d845d289f70c0e152c9b083830de2053c4d787bf0f5e0a2a5d2c54b26c22722145c26f05164ca25ccc0db297a1804309804d214e4f840bc80d51c7524861c385770e76248439886310d161aa4a0a42098aca4aaa0eac209037e1eec0ea899f0ac6120cb6296b7173225c44c241d58f76) (ReplayFast.packedGroup 6 0x26323bed08d00161dba246c003003a03b4246816d003a152c277855f0b0620e484481f906c61bd43be800b0e76233c05d80d500a2038cab3938305b6120c7bd89828efb152c277855f0b0620ec8468839211207e41b18391047a4e0c05d8255277e070c0bc88f504fe24aa246c48d02da3cd2246c54b177e20e441d8807211a292c23a8d0106c65bb40fc86f51ad6298c4d9800b0e76233cab780e305b63dea03dc0e11ab1000e00e80ed000601ec2a5855f09de160c41d908d000605b424695630edf27c4ac18a26891b000c0b689f10887152c2af84ef0b0620ec40c8a25014a287a12eca9300f90296334935a80f705b451040038a962b0c0278bb50005013e4c6871513b5000e001876f0a96157c277858310760d8c8468987047a1cecab3898304d23f02001c54b0e2a246412e854b0abe13bc2c1871506c620ec846820715b61cecab389e109de152c38a88990abe160c41e87870232052c41c90892706013c54c80252dbe0cb40a787691076200421580bd019a123400187570efa1f8c01289a3014a01ec221803380661b32561cac31e6a2efa56fcba715bd2efe2a58583277a35fc6198bb586c65bb2561c8392112265c4f2913b149522be41e8769107e213c8c0944d2bd921760ff8ace90ab13bc1df42c984f20c040c682b729c24b2200ec0ed003a21542a582c914ca157c2778583108a1f7c27089d48593152c16488af14ca157c27785831072211484487c50fbe59c442e899f13da285c0fc839301ae0dc408e825528ce06ac998485d8abe13bc2c188450fbe20e43e28373250e217418f8a1713760474165929f0356574c537485d90ba160a457ca650abe13bc63788ae8593152c561827914ca157c277858310724224b3882c9176a1bcc4cf8d2513d92ed62a5855f09de160c41c90892ce20b2441d908d04f2267c4f68a711a4a0d6438186010e350b262c188450fbe20f43b4878704f20d9c1618207250e2ed4379899f13763a741c793b3031a0c0496482c914dd2ed62c188450fbe4a1c1b9883b211a0a1c1038a7122e6567c5374b7184f20e3c0a8892503f60d9ca178b709587152c5618a650abe13bc2c18839211259c44f6899f01ae002c5018a7111422972561c54b06e629942af84ef115f160c42287df2d0e280a42ac01d158621545df854b09de496c42287df2b521a4c457954f138122be2a584ef24b621143ef8377277209e42a584ef2b521a2c49a8bb517ae1bcc1b48c0b0cf20c0ca938985137a390445793b29817152c27795a90d1a27425ebc54b09de496c42287df2c2655d2561c855003a03b456187dd103a158c5f84ac3aa9e27324adc4f714a9215600e80ed10aa256c2a584ef2b521a4c92d883921060ddc96d8625176a27640fc88ab15852ed62a584ef1ac12e96841895e92b7158c2a584832556593c4ad88390c4a2794844870112c3370c4cb485592c22efc00e80ed0a962e94277925b108a1f7c41c90832b521a3413c836707322dac4af8bb50cf23f6c18187952a4e21544d14bb589de1bcc2be87530a2235f485289e8974b2f5c2a58c0b0a022e945b589b304f21bcc1b383011c463f6c5da4ba58ac6257c5d2888298170ddc92d92db10721894841895f16d626ccacb89e4980b39647204bd78ac61f745d2c81d2555258600e80ed0a962f5c27789350a96496c42287df06ee4b6c312896106ee0e7c1ac89eb0e0226724b0c54b12c22e945284bd78ac62f5c3ee881d17e74ef41988c8097e30cc452a4bd786ee0e7c1ac8a62977f00740768bbf0a962f4e4ab89f6977f561c2b187dd103a4ef41bb854b06aa0efc27b84ef19012e961bb93228f2b19e43ca4b778d264c1a5b9c8ef0cf24ff2496c1c512592a66277957086df2e2489e8a98803b00741b78a2896e30c0c33c942d2a4e082c2de925c86df152c076816d2ce629942778583107220fc844881f109e267c24196df02321c549c18e4f06de0c744f680bb2d8a29c400589d50c0e19444dd8305177a1a2c8548a5c92071bcc1c381f912e21e84a5e83b10c02429c28880e523dd0cae1348f90803b03b400e8a210a96158c27785831072201c841883b09060cac50e42098372241200ec5630a9605b448184ef0b0620e48418ac30a96158c27785831076423441c8807126a120c4ad898704122dc44c28f37133a0074abf899a96e322a4005823c920705b42b1854b132e120c955895b2d4a20e441d89e50d164224841908d070e473ca91913d1206562c4e68f69021e283c0dc833714c622d45d289b313f6572cae64b6da9da36325afc08b0ca226ea195c6f10856189c86092d108d612d419587ce96bb58fc3468bfc96b702040734ac5942a3cdc4e04ac3926a4a744c5493587065b7a48cc9e914c21c544cd48f382da28a238ac37f2dbd0d3e153834f0e29161624285868807153497541bf8c4e50e20c3c755227d05a61ba93d881db05a40df80ed0b0a24d41c980d72992533c0878125025623cc20189c7030e1f5c84689191b12291c9718a44923303b40df893501ae53242c28393299e043c092812b11e6100c0c387dd103a158c1988a3c91e728240fc817904aa53ac0d590ad12f627d242ac6f3071a07e41b587150f3f1e7c082458581da161450d4169837e03b42c2893501ae53240b48a1b0806061c3ee881d2aee2b0a201c357138d061ea3384e116b5))) (q (ReplayFast.packedGroup 6 0x462c4ed82f9a29e2872060c54b018108f692380bd82da0074050800301da02f411e873b09de0e2c2be828b06560be4788811d18210cae2be84ef02321cec1c5828b1e220be6b65851085170d8409a88fd04f20bfcab3952a847b08f400e42418e7e5b2a11ec54b09de157c2c1883b211a3de42a584ef0abe160c41d908d10724224b6f93af063a1b2411e82f908ea248a11ec54b09de157c2c1883f109e20ec846883921120e2c17f83c31aca08f4120883708ea2942120c6071e6e19444dc423d8a965b7c18e855f2d8a274a05ec0a10006007405e873b07165b2c00e80bd0e7603b4932854b132e5a5c1e18a0e817b03b447440a3907642344e6883714c50286001801d01da02f40b6823d144227c44e1854b0abe13bc2c18839103e181c241883d0f0e20fc427883b10021f1450e914f26de276c05080a301ae356408784432ac61cdc50290ed22821a2c3128147029612fc168864d01f6075c3ba40bd8afa02f40b9423d8a962884060c55f09de53dc2c140bd80060074076823d06de1cec1b2854b09de157c2c1883d0f0e20fc427828b017a030409a82412ada22bc2a584ef02325a5c77589c104de269a120c241130d03061b296ec817b0dbc2a584ef0abe160c39d883b0f7e233c1958135062e22640e880bd130a262c4c4899b123a265205ec4ef0abe160c41e8787107242242be81192d2e4e0c54c814b1e2222944f780c1017a009428a80fb07fa0972195c36f0abe152c277858306ca1cec41f884f107a1e1cab395cb06562614241857f13050cae277857d02322a640a58511206e25f40ec8f4c8517152c38a8985229e264a11ec0ed003a0dbc2af854b047a5b7c18e84ef0b0620e41969697029e201c145832b085611d43e889230e7e1a8418391170c4a11ac25a900686575b14528428b81da00741b7854b047a5b7c18e861f09de157c2c1883f109e20ec846883921120e2c145832b086e11d4b6289d30c0e19444dc83051aca40021b7c8e90e760dba481c9fb020629521b7c8e906ca3cd41b795672b9627344fd95cd136523a64cb8565255620ec8468f6914c522be4c58989023a424c4ca4899992e264a17cc2f9132510de2a585831076423419584751ef25a5c562432b9c8a2942145c54b0abe13bc2c1883b211a3de438a9444827320e48448138809f0de48b740038006013c145801d0a9603b4923832b1442157c27785831072201c502811d115e0e5c0a886f5086e07e406b8b6c886f0d9c4288899031a0c3c21b48df86ce1bd439b8679212a4fe430690ea913321442a58a210abe13bc2c18839107a201c3c388991352052c03c94b300f2237c87686d91bd9237e03c86e12c863f0a457cd590176518c50e8f03208a1894b73432b803a491c1cb81510dea03b4195876f83f2035c5b68d58865703b4af4801d248e15ec1cb83670a962144510855f0b0620e441e88070f0e1dbc1958899821e04746ac8b8301763ecc5fa476f8a96157c2c1883d0ed21e1c41c87c506321dbc08e889915f22c7c1bc94090e124a7c07c8661271d22660a5807929651dbe5c18bfd11be2c3221bd48d03cd0cae0a580791b4d0a2e0b6889901da15f409a832b0516120c481428b8f4225c4145811d09060ec4786428b8a9613bc2af8583107642344c596df063a4c2c145432b81da04d42a5889909de157c2c1883d0f0e00741c58367086e262c08e832b1dd60ecc185814b2912260c0eb8ed88657226421b898b023a03b409a848307623bba027c003003a03b4195854b1442013c2af84ef03f20e542c1883b211a2814b4b898d02a2035c6ac82550ede01c48b18924809f152c510855f09de013c2c1883910761f1440f908d140a04743b788af0e6e43b434590a911d22f1a457c54b0abe13bc2c18a05023a20f43c388390f8a013c2bd8851072e0c540a5807912322f2c5be8483115e07b45844919823a23a43488a2491d342641bc89da8657000c19588990a96157c2778583107242241b1801d071603b42be816d026a246439d88cf11d21bd408c93831e2202ec982862f0a224fe436f90ea923305b42a5855f09de08f4b6f9697063a5b1450a489981da05b479a836fa55620e484489608657000c2a580ed003a0cac44c873b02da04d41b788e98906262c08e8f0c913303b4195843702da08f62a584ef0abe160c41d908d047910de2a5836f89de1c54474432b82da3cd45f9883921120dbc09cca4b2276265a001c01d0dea15f40018279027222a4692817282730cac00180ed1442152c277855f0b0609e41b3801d072210dc09c889902a215eca17848d13b628944d488df890622ba246c27907220c0424644378a9613bc2af85831076423413c836711321df42418a27143e180c21b86fd144a198446f48998a96013a3bec18d0dea0d9c9d981fb072209e40a8942f0336066413685bd27824a3c6ac448da59205ec35881c122250cae001848d0a9613bc2af85831076423417f8279003a233c0b686c9130e2674241860306561bf4a1389828d93152c2af96df0e2a0c74b6289ea891b000c17f801d01da2ed40b6848d177e159456f448d8a9603b44f28a610a021234b168996891b03b45308501003a0e44087925d0d16279441e876904f2152c48c86c909060cac33092c91365000e00180ed091a28842a584ef0abe160c41d883921121df405d80d72706) (q (ReplayFast.packedGroup 6 0x286c21b8d6314111b4e08e81191561152e192800301da31e451f844389de2644b4b8a08864b0b2400183250a96558c36984430dea0da49d9873b12d20bfc87685fb0d6209b40bd95030b9e5002369c3250592152cab180030d92110e5218a1b088655dc5c6444384e609c413589ad138e110c4ef46c98592000c076857d0e7631dc28881091d761a4e4fa81031479152e192857d0a9605cc164857f8e760f0a2a5c3250592000c0768a3f132258dc4fa901f14360d9439d811909de1c549af89df0176002cab389c72b9657344d6432585921bd400180ed18f20c9451f8025107220ec4229089211a1f7c5228a1b2ce226440a8854b1b1235d44e390a513bd152e52289f5114228f228ac10f2b6d12fe35093c1291e17a413c815107221bd4b5844838a024862192c16d18f203b40018a3f004a20ec8468325148a26446c48715138e22a44ef432598f203b40018a3f004a20ec84682c9000629141928d8914862ed44e3432382da2b1a164c2c90006291a164c2c90646000c076848314120f8e277856306fa1a4c1f1851b2345126634590a88647126425f84ef05920c8c0018515071e152c1b482790606286cb1b8f2f299a56a22a5c5630006286c4fa83552a12189c51d451589de158c28a879501f2264408c8383232d14564c88a1b203e27d225fc2c9000658dc01288392106290c34688b12182309224cc2c9000603b4241cc27210a255c63542c982da0b22191cc7901da000c51f8025107613bc1918a45211a120c50d432382da0c8a241c37711b2571432092da88eb0dec348912a87c74a7408e8b7686df14043b3432b83fe007a192ca4509da27d2164c23d000658dc1644323847a000c63c82c9804a20e484489910e5e291a11ec0ed000628fa066d58f18e9030608e90a8817b0d541cd40a586c655f2051c277009d01f608e8119155d00ce1b38151071e0c0c13c92f92a4e0ae4a17942d053e082c60240258abe4bb200ec2711509000e00e80a3004a1cdc052800301da00cc1ab836f2ac64504312807d09de120c303849880fb292c50785612d764ef2019c7370a9627344e4855f08ea4ef43c58839108a26143e287df2ac643b44e0868b06e2047485f9466804b0294001801d01da03042a5855f09de160c42287df09c2152c2af84ef0b0620e48449671108a1f7c41e87690f0e20ec4008807130a27244e8842b017a26f45b580d71ab2043c0a3814b004a189447d93c0804b009423a842b0abe4114235805b07c601f43b9877121be1dfc063808f006620d205ec55f09de160c42287df107602f419283230f9e122c4e540c194c2273452584752a6d02f61b9886d2b1a2742051c0a50006152c07680a30abe13bc2c1883b108a42343ef83a3281e09c44e940a39496158405193bc814b03b400e8003073202f42a5857d0182157c2778583108a1f7c05280cd02e60e5cab1909f11be54c2066c54b09de157c2c18839211259c442287df107620641b58373250e5a1c1359073019a0e5cab188df13dd03364ca898913160b244c140a58a9603b400e8003017a0304277855f0b0621143ef88390f8a03345b5836f02a20e5c052848d13d2268c11e813913b108f61b5832a814b0dbc0a880ed003a000c05e80c1019a0dac05281f9125608f406b84b5872e03c46ac423d82a20dac49581f90af60e5c74f827f288e41ec85c822900822fb406c8d1e814b152c277855f0b0620ec40c89d713d202944f1413986e225aca3340cd8a9613bc2af8583107e213c24190752a51030606080cd047a427c4f240cd8e6e0dac11980cd02a20e5c2bd9563228243b446f91fd0bca240c8e58ea70da61c42066cf3502724aaa060c4830182033411e89e5091b0e5c0a886f50edd0cae13c942f091908f679a89e5255620e44229089100e1f7c5b58997149626cc83b8d01141d03361358b8d14c10306060837306e20dd44cb8a0f13ca035c00540c1a15e555453040bd8006007437a854b01da03042af84ef0b0620e441e884521121f143c387df2ce2033405e832b06ce08f40fc899d1a4a4ecc13a8a1516d60dc408e82cb1372052c0d5830f00f24bea11ec3670a96157c2778583108a1f7c11e839713d64a1caa889b90d4225dc9e0432b8a96157c2778583107221143ef8807086e120c5b5832b14a234044dc444381ae56ba195c9eb25862802066c0ed003a000c060854b0abe13bc2c183990afa1d54221832b02a20e5c8a090ed0bca03340fc8f25073215f43aa91410c4a43b442287df1072201c21b8b6b14a2411405d8d5905ca0a02221c0c1017b157c05e4437908a1f7c50a96f714010dbe1958002847b152c2af84ef0b0620e48449671133903360768003018208f44f5854b0abe13bc1b98a5114da10acac68325064603342458a5a847b152c07680030182157c27785831076423411e89e91b0e278a11ec54b04790cae1cc9246847b157c277858306e65b6a060c23d1076030211ed08d047a298a17cc561194508f62a5940e818356fc52540bd86b25b12050cccf0c6e17a44b340038006007407680a1017a08f4510854b0abe13bc2c1883f109e20e440f80c11386120c17c8a05023a0cac512873721da222c50f432b8a96157c2778583107a1da434895ec85f3181c1b4839702a21bd413c93b30ca226a4180832b05f2276c0ff91610d7e16f4358894c8657) (ReplayFast.packedGroup 6 0x559c94a86510c7255e44bb81831eb50e6e0b980a704860ec408486512b0a18e4abc8ea484872ee468d8c9482030464a1c40a7939e266405382090e760e2c08082430aee4d0440587310c4a1aa412e8343119e540c18586011482284452689b508ee15bc137864b2a2a44f212ec79511b1090e104838b0e76029c12196cb14cd090e08086c311d104362788cac8203029c2bf820881fb156435f830112d60434b2f40a7939e04042ac80a701fa090c5e48aa91786232c44a865117ce25bc33085b90f1e2fac3b48708848705cc4cc8559101615744658a1114be271c65286910b72299a104c0a7144504064e780a7133227f407e8a231482284439d838b0f2a29342b78ca50d160f04398862f0a564d2caef889481fb27f40538a2306ca1cecab380bfab9657344da40a7939e516c4fa96e1017e029c138945b041229042ac85b901fa0da4444944b09c21f543eb87d90f8a1ebc3c387691422299c52f80c38e12030c36840fd8b72284453389fd28ce1f5c3df891c81870dc494f832f0d2d02fe053945b017e2e2c9dc87d504e229ac4f3871d142102fe4bc96e1014e2e2c138945b07ee0e6c3ea87db0fb21ecc42787870ab224dc5c5827111a2279c5088a671526293431580bb017e030c1218d59021e231452b84fd028e052c08080fd04b91b46330965e87ef25e42ac96e10af6029c0a882710de62a6439b92e321da4504ab481090bca08d48e5842d0e1e0fdc42f86d11ab2038caf54a99814e2e2c138945b07361f5c3df8a1113fa299c48ec91d14ad25e61048a408d2f502494f80f904ea236a053d45b2dc2082452080a70d2e27d24b4c0d7037244bcaee8905111b0804865469781ae53241c7815104e215ec6ac888d0d2e0da413c924322c207c40ff85bd12d225ac35f83a30e0e180413c8369021e1bcc3eb87d90f5e1e1c46d94d701f20aac01c82e1028e4b644bc49698ab2597c99f867d0c62198a34bc2710d2e0e8a446c0d71ab20e3ca2590ed066e0bc412a46978fb21e1c34b80d71ab2043ca648a5f14ce27f42789585028d029eb7080a704e2516c4b4837327721f543d98a990176532444640a7adc215ec1048a4128b6029c54283690de615642bd815124864fbc2a28215025a048c24a4215a7de15646ac93cb01c2182c22c40a7aac609c446889e713fa299c1b981f310da1f543eb87d90f661ebc3c38769149a2a4c05f80bb018653246ac8a5f021e13c40a380ff01f61d5c3bc80a7042a0a3c3664ab1830629fa46ccac911b22e8a328c65115512abe1b4969527e904361b483950cfa043254cced521163252446ca6b2b122232549c9e721162932542d1f3111d27d653591c1149922365358d0b13cd2226446860b0c224c5c42b8675111122362ac965f276a4cfc33e86311119043633a810d0686444c92f81c502f5277e0ae90890faa4ee2086c559021a497c13649c793ce346c52649779602346c59745b9872a1cdcab489770b720cd44e3834324be037a4e3c7370ce244824bbc5ad0c6242ea4b7d5e3178525ae305861104d925a61ab8bb923822eb2452c35104920bf2328cb811a362f6a326c611267d17163ea85252bfd08264e788a50b8a08244cc857b04e2181c2708a110faa1f6c3e2884f149a11dc8a7864d13ce189406b91191ab21a2c9f589048413273c2e282710c0e0e8c3ed884f149a266423b914f0c9a19444f38625041226d2452c8a514d52586086873092471a34953949292330cf447dc34504fa38ea474c9991422299c52b84e914bd236668d8c6c91af180c13991c291631c1c9fe48af9aa62e6a452c8d7139e2934138931c913318a41358fd68d3b1cdc34e488b86d607e411490b9072a1bd406d819b1a1e18c43178d5b0a66196241bc3912b451e564f389cf0f2a293234ec3950d3a14ac3e087310c5e4332028c1f9072a0dac00580e101aa014485c93ad1d3e41ec1a181c5201d20d6139826b160120063148800874f0da41d3480191021edc43f87c919c51e5623b856f16fd1e2ea9380ee8eeb09b49464773a40209623b8c1fd02f508be1cb914121da0544a5b8d5b045e25ba3b7c26d0e691d9e13c82be8da75304a9c46c9a01a40e42078de28d8b0c6c56783188a97190c801451b83f20e348c7446d8bce43cc12c4443831a10de0e081e8864b001406e423d8e7a4d62060c69f0d89000e22181d506460c941648003047a157c21b8737126e43b42a3868b004a20e440f80c0886f10dc11e8443019a0754164800301da290c50d846d0a3609c44e3451b891a09ac4ef446d8d220474277855f20e6120c3ea851b2135110e92380cd82da075419182c90e7658dc192800301da15f409a8a09019a13bc3698f112de21442066c0cd158d0c8e11e8c790646000c21b8a45004a21143ef80031ac6286a191c32303aa5bcc1644323800603b41918a3f086e31e401288450fbe20e43e28a430272286a21bc003064a2822191c16d18f203b400183250886301c63d85012d2e0c8a060ca09018228f20eac3250592000c076843703aa11b439b816d21da1a2c51f89f51412286c08e96f726fa42ca236c437064a000c07686c9147e27d4504827714360dc4b7b87d508da290a23ac4750a365a5a236c7c5253d075619280ed000607542af846d132107566038ac717aa075463a443798f2152c1928003047a009442287df02da)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2a3a086c0070649029e0438081003d01ee497900480a3029c1b58051016e185c85a90b900f65bfcb4e810d055a524431c8f991ffe19147f5410d80f605b4053805100f60dac05b861721725bfca4886391ace0ec4084825d17b62e0455488c117dd01ee0288559014e42d430b80b702e601ec130822b068a0cfc0fd810d246610dc15682b525ee116429e8441088616f41cf410d814e014485a80b70c2e08ac2e9826103f607f403d817306d642e46b3818d11761b7433886cf0c725244084810d01be00ec0d3808b00fe078497e94710be205f4945418d814e014403d87531acd04367f88ea50286373a03dc0a702e601441b580b70c2e42e485a822b00f651543be82ad059e08ba03dc0a706d6014405b90b50c2e42e40b98d670e6e08ac2e993690d0a451c32a93c080a3029c1b586f300a204340a8807b03f222ac06b83931ce64f848d7825501b602cc0bc85e9037601c483d8bed0da614acb2f407b821a05b40e380a7021a014403d8b71031a072450882cf13ce26d40d68dc51ed64cbca5041c7831a029c028810d00f62dc40e491b7038e284416789e727a626d20b2d5f102ca39d40a08d9c839301ec0c680a700a204345b882cf0cf20dac4da857f039249ac1ef86770c2614ac114833f071d0726053836b00a2063403d810d16e219e416789e7136a28440d6857f0b7e0aac7b290e70392071c9e780711b2218ec37094e7084657c463084eb18b518ee7cd8f8d1db63a2c7c788411f390aae08382ab002252fa2dfc0a706d601440c6807b021a2dc433c82cf13ce26d450881ad0afe16fc15e86e11eca439c9e78d91084628ca2dfd145020e004413d81c705723d9c7af8ed30dc21b5c08e8f631a2a126c64d457f800a02cc0cc81c7044e0d1415f803925b1110e0a88925088207ec0be439f8d76144438e839f18323fcc8bc8c1a888303dc404816a886f02cc9e3407b80f606341678fd2873f1aec65a85110e3a3fca1c7c22b255a02cc221407b831a0434167875300f60c64117c8511eba5084508407b821a1d4c2bd935d02a20144053836b0de609e49d9877d285e07ec03d82bf0e0e19f4115826d01664ae42de924e80f7029c0288753021a1df4117822b016601ea117c0a70ea618042df810d278218940c682cf14460e8c32487da831b029c028818d045e19e41879401088108be028839f014e0434117838f1422279c5338a2314d64c9c135863a871f06340a8836b04f20e3c180942f259210dc0bd4443a28a03840b5439f814e043402889e70ea60e7ca2a80e51b4d01ee8a2807a873f1804053810d00a2288c520826b07461f6c42795e51466022c6d3410d80a2029c1b586f302e604340fc87a1070e2e62086c0a702e60e7c028864b0afe043447788e70dca0c349358225026a2ad47768df91db61c2c21d8eee821b01441cf81730c960434053857f08850436053857f06d6233c1c58acd033a5224a6d8511021a1c746268a7f16862cdc2748b3e821b144460d8b11021a31322bfc36b031a0c2c1d9833f0afe42b2325c0a702e60e7c028864b0e8a1cec221ca1108862a6c5728ae30f2a29fa325c30b222a06342bfc0e503dd1106856830f11221104964444394ce2bec535439f814e01441cf817305fe0f0c22188cf0afe2a6c9638a7e8aff014405383c3073e0bfcabf844306d60e1413c864b0cc215fa385cba304d22c9a2bfca6b0afe50dc42c464b85fe09e46ec9527228a041c6af88b5002244e2221c27908864b2c3b892c8873f1bcc00590a501aa23d2167c835172609a458e419d8a6614ec4b08eca80a31c2c1cf80a702da01443a28387087a55fc34e8a6b142229044cc89b5149a4f74a35956f0c4e1e44668876b198101461cf80a70e1601440ce8bc317d62aa457d8bef0e761c5c5f384e917c506760ce80510c950676028870b014e0e7c39d871714ce28444cc82cf14bd0146053839f0e1601441c381f90016035447a836b0a3629ac74f819d038a522c4cc464b94d6192c508470b873e05b452089e71332345c526439f944627f40538801118a1a743858a112ae607e40b988ab01ae0e4c12a81ab19960e4c1aa839f12f61f5408e870f2106550464448c590021c2c18a88c50ea628440b980a703f222ac06b8393218e21e412a9007199632d2462c8010e1628444fe8801072a029c0fc817301ae356412a810f10bf06ac4bd470b814e238c005409b8a8a1c2c04d471d8e3a32b2400ca231482279c4fe83732d0e1f6c42792dd14991e56993826910011c76278941c8e1f043c08e94cf195d1c261c1868d22a91b46312945e8d2f03449b94651a58a1a6a325c99912ea299a1fbc1351df10e6e5208a4d08e628ca104c4fd21b5029e053816d0411090e2788922814f029c4e740bf84de5a8c1d895cc814f26640b983f7138e0e1c05387452d95029e05380bf183a0e6c1218c1b28d61e4c44192d119210fde05f817306ca029c4e3838707ee1d1421e95cb021226d44fe95851d010fde5358a6704872bec50840bf82e60d941c280bf04f20bfc12189c707860e6caaf954710b222c41fb8e4b0cc215fe5338a5709c313f436643f7936a290413786071f2d0e6e0538a6a84870d9421e8b72817f05cc053824313fa29acaaf8365017e29acaaf81092b0a0ec44da826f1d150976ac28ea48487029c0b9824306ca09742ac839b0e26) (ReplayFast.packedGroup 6 0x1e4484487b70faa09121f5d13b08fa4d9a145c26b04ca2a2a0eac54913c5030e245811909ee15242b2814f08fa1604793883910760cb4844881f0f9e07549c1403393ae005401983b9019a0c8cb798987018627ac2a685650b060a2c41c830d070a114a18ec38b2ad50a2e4c389eb2dea2762019c015077227a44c380330a020a2c1c2827905fe15944f189ed22223fa2145c9d915f627b2019c0cd130e14042be828b0aca14041f5969713d62764019831d2dbe583ca6889e485170d842ac873b2dfe232c893828b0a223c4408c8117171225ac45a44038232140423a43eb8a9a15245d943b9802a491a1d0c47d13c10e0613889bc864715644884033864627a200ac16d002a00cc4ed401582da005401989f0846f19944fc42158b521174a59404f916648d49e04019939200645284015802a00cc1d083810afa05b41b38003077208dc3aa80b70c2e515410a9313009d0ee62c2875507d50e860b6931307020ee425f83a1009f28745028a21135218ac1d28379023a06b413488390f661f1402743b9897e2144ae943a182da125c00183810e4215840b693130b0620fc427847d1e62189425f885102da0e84300969304d2574c4d443a19e62189405b816d28aa46044d4438f88fa18ac1329692870305b49898a1d138611f431583a504ca450a164c11d0d22426c41c40a1814217ec2554237872e05448a090ed199e17940fe86b683ab119c69d414796ba3e2a00ac03302da0b245148015028e289450f854907022a5c50e41478ab228a41c092332d2a270c3008a1d04ca4a8200aca271452287c27b8a1d0a9a0052096c62b187100ce01989d7025a32f401989f6825b00cc0ea812d028e0dcc019823713fe27ec39b826b0abe27dc4fc944b08fa15241a99136846f4b8c4ff4147806628042a683590afe27da096c03314060dcc4fb89f90c5a2f42019c033028e000c2808237071e278c2a4812d13ca157c241827104e626f429489a2825b0e64096858513b227844de83710ac256921c7c237073215f44f689e30a9231c41ab8403137908de4f58359046e27942af83239966278a11bc3a113d60d642a6812d13b20dc4ac6856113c108563be822a828f00cc4f4814713ca157c2778215064627ac11b890f13b220ec25f908d1b1226f210ac14713ca27849a3911d24ad051e3a3814725c627aca88854d0fba20741d289e0828f27b44f1854912ae2782061c4f713c500ce01980030772051c28080c30c2e42d4330826b171a0e8c22187d72462152440c83c5255e120a061c369071e512c2ac857b0dea054413580c324862a1410a93ef0246525a061c3a30fb21da43c387d70f5e1f543e28b8d08fa292c50580c31391051e1c7850107320ee42c2826b06d2512c2ac83970dea0dcc0a88b8d07461f543eb87d90fba1ebc3c3881d088613d429285270ac227241ab81f30f9a09d41a8821527de043c092812b028e1a6c07c88db08b1110e23e8a4887730e3c1cc857d0d861d54876868b06e60fac13596130772587c94b91c30c0a272a1f5c0b706ce43b48a085e5228d0e3e164838f07321b0c2be87531ace0a8c1b983eb13aa29741ab85492b190fae1f58549139632ec52443eb86e65634aae83570c5a27221c7c6c306e60a8c65e83ea8547158c2b08a5280670a8c019432386d20e5c33c873711be0c8a151c0030546110c1c78399016e185ca2a84370b0a29844db802522664a1a2c2d0b5016e185ca2a86490cfa0da4a25838f0af60e5c096929b063216149e04649816e35022c2c0b70c2e0da4352819904c2451c0fd85e70c95110e15184432c7a0dcc1358a4f0ac211f421b913688870da433c873706471c448a0944b11390a8e191844306ce0e5c37a839902a215f41518755228243b42f28f3d21da45042f280b7073204b43548851247e515418c8a13293226da151c649054615346ba87dd103a13ce01283a514950a8e2a6837304d635d48e187dd0c0220741d282a3149213cc516404fa79a013a279c4f30b09192625f8a1504d641cc3ee881d0a17587c1d28a5088870dccb09961f077209ac22191350ac24bac4e4444389ee4bac4e543b9ac3e584c1b9826b14b613dc89a856114a10a8e798869f0a1634541318d5902561a6c22b83d102fa10bc8b8820308b20a8c31b426381a6202434d8f6c825b0e5ca64946f07721acc096924f06023b32019c2630065100e2ac8617155d098e13183990afa100c3a98d670005100e919800284c7100c00183990afa156455789d50c02098c4368a530fb611f431590c28807100c2b1963d1a15100e1b486790006392c300856306e609ac68592a1088500ce201864914e229bc2a6867114ca009411b883b0066285a338ca710a9a1d1c50b8d630fba20741d28a528c970fe40be84e309222022324c8c30ac629442498883103a0cc452d463b89ee32aa201c3730c9218ec201464993a627544e4854d0c5a4b6c27b89ca8807100c538463b90da2e943ea43a193d60e844f645bf8a9a28022bfc56108fa328a221c357139110de2a48a5887d7293cacf8a50873f15349758b52871f0e5c46f40338dda00ca192c55912d908de2af837106b2153442a4159829e045c6a88159047208dc3e342ab86ea0faa12ec35d0dde56ca090c277035a4ebc0909500845f071c6f441c9866a47220e3c6c9081610446eb418d9562)) (q (ReplayFast.packedGroup 6 0x1c2c1c981510afa144493284b51b0209e40948123159e1a6c0ff80e70b7a548485580390a4e0afa273c029004212b414380a10afa14449328167000512d618c870e82cf0da437984ad072608cc2ac91270e26182c38e867502f640b42ec84b502ce05ac78884b720c61cac376416782a2059a25ad02d1cde111c22596a91c52160409cc08f275100a6014800281fb0d1413c84b480530a1c05080d7004212b4932857d02da1d5414380a10ea600a40a8839306d203f46ac80f122c219f46e48663228a0afc0ef8139090b139c22185868273156414380a102a20e4c1b48021095a03f46ac80f122c219f4b2f857d120a18946e48511009e20e441f88450f8a213c3ef8647090a11f43328c1f18aa04e46004663850e02842be816d0ea6198c402477d9f86415432090528cc7058c01084ad050e02842be816d0eaa1d4c01480fd072603c46e486628cfb19f433a817b068653ea331c369228a502c3314029850e028406b8287014215f40b687530eaa0da421a8771004212b40a88d59009e1df418c91df0d8a429413c812305c204a49e081ff0402007c318817b0a22499434d8791189a0afc9018039084659840148aed04e22c5a3c8c03b01cd1df62be87531ab21d541b483930e16198c38782791161064e0c995251b611dc637a86f30e951d1e0de81ec8e4326e44d7895113411c3e6e4952b01e30d1407846c1876252cc96091f10a5e1082010c16d0041192e59d895115e100a66df8fa51e5600a4a97425f86c2315a076c8392106321c52985490c95008612f802101da0a1c05086c10e1e1c7606b83932402241412a90c7218a179c499470f8afa1d5406b8a4b195a1602385c0d7072605440fc83670e0202dc9f091ae8d83097c076857d0a21149e887950c81db15f43aa82870142035c1c980ed299e532409581250d360ee41fc8ae9097f0c647fe448da33a06da20fc1f906ce4e8a010c25f050e02842be8755004212fc246841f01ae356487683fb0a4e32742c0ce6f205a118c8204527850e02842be825f0eaa0084288441f991a30cc27c8b748153500412a402181ae356487683fb228218bc1c9823301da133442b812b024a10d42e0869b07720fe401083d5033e02a462e80a7083d02a68768d59099a055c4138e6f1c5240547a6805b011e031c3c090df0ef60f2470480a91c3a377a12fc0030a4e0da414380a101ae15f42ac825f0ea62abc5258713195a14443058e6f02f61604820425f8a4e0a1c050857d0a22097c331c5592cbe4ed433e867502f60d0c385425f81ae35640278369289615ec1c981510e0e184430586c10e3a18c49e086630bda372412f83450e1d1c761b4944b0e0e184430586c101ae356402785590726054406f827d0e1e02d46e4896b113614f438bc0e70e2300f422a470fa28a0f7415f82bb00ba07941e68a308d831b04318870ba7821bb62f689048d83035c6ac804f0726054406f93f304fa1992027c073009d19968a282bf057601740f284248a4f0a1c05080d7072603b4a6788890256049434d83b907f2149c2728c5d010e4dda293c39301ae03b4a67812502561a6c1dc83f90afa1d4ca64852715d20c647fa458188ca118c82f85e72059149e1c980d701da533c092812b0d360ee41fc857d0a2e021c07343b983fe45c2164c5a70b461b020cec5f70c3502862c083b90066005400180a10646067438a854d0a92199416485268ccb1c542a4854d0006028419196f31956525460a42c986c25bb20cec00307720054019858101420c8c0ce84ef08ea35844cf419dade60286001819d06fe47ac38a879311060284164457f87d62942050c5492c3e02844af8a5c85930674256813506fe47ac3c988830e2a15242a6811909de12b42be85111e220b2439d857f28ee32a22bfc40329a6305a164cca7080630520cec57f09de06742a68025107a1da44ca899b0cca1b320cec00305922674050c38b0dea0d842ac873b033a4d2c050896b07810b26256857d0a22000c277855f026a1bb423a8ae715b22adc012848b05911bb627785592dfe1cec9a58f110c020474544838f15651a963ea8b6a8b0300cc00a83b90b021bb43528997097e0eac52546a5932e000cb7f86a50a4a0fac6b08c8e8ddb005401985810dcb265c4e68d1b14951adea448f6a8c97293c505919b26d516061dc85810c9600ca33bd61f2d2e2852325c64b0cee1adc48495908d6f15341bf85651a4e160c0628839192e0e1413c82ff286e294a33bc6b70cee03142b285250b0620e4841895f14a519de33b86b78d6e13dc29346b781da1a96191919b1182469233bc37f0a4a349a325c7bb0c9619dc062919b0a9a0dfcb07810f1172325a33bc64b0f760dfc2a68d270756466a338c47d14a1192e076857710161eec1bf961f0c9603148cd960f2d2e043c45c8c0e8c97349c95e847d23351926315862915a916061dc8033002a16043dd80ed064611d44cf85859ac213dc4ca4581877200cc00a85810b0a03b423a899b130a267428080b7132611f45f083a5130620ec1859455211a5b3c7c145858b02267442689928b0303b42ac88cb0aff2b5c2378993133e265423e854929f114a68738b868a4f32144608caa8a4b152452e88c11491099e61a8c371862099c5b144f58a92265225fc54d14c5120e4c28d89133911d62a6854915b1114e27b8d60848b) (q (ReplayFast.packedGroup 6 0x123c8e2804d098e34e4356857d0a2e34b4210408381161d1c86391010c6624cc216858908b20f4405881ef0106337c6c740b58afa145c3a582c90ab21d4c1d883610ee20a1c05080b504f222c4174925f0cb2071435a896685d309e41b0832507a254aca7f8d5f116a4e7c12482e8864b13fc67284568593168c2d2864c816b0a1c05080210afa1d4c1b08387076212d428b874b0ab20b2405a850f2a5a0c942de450f870e1a5c13d80a70d8102d61d88387016a0c968ac86c085930a1c05080210afa1d4c1b08387076212d43a585592cf616047f488391076420c40c82c90a1e0c941a2952d0cc216f41e283d12b4e12a22ded25f0e0e19d40bd96332362115c1f6853d01c2531c271450f80421604312850e8b032c3c59c8b3d15f629f2287d67b1fd220e484182c9268626ea05ad0c7016a069427f842101c6020407294eb08ae46aca0044ff87da348c273c5890c6502d605a808708ae21ec21044b5a33254ac1a2949f29dd0b261648a7a864b4224ac58b148593218c541429d92263d5a041c1bb010607b2133c279159e04ec15c42018c061112010c021000504de87e92068247101c81440fd8a5a4b9a027c93327e10086027813721da0a1c05080d71ab20e4c01093fb22820d0ca3c96d31b924514a2790fb064a1c2c33d88b301fa53bc19b952b057e1b642978201122a0fe462c9061024504de010804f026e0c0c7fe42018a5e10840cfc0e52155064e8b085b2826f0a7414380a10042064c385830f009e080437181370592490406b88ab04b20d1419b91cd000a46dc33e41378dc6035c187830d072652b4a67839d0d4653bc87d8345066e24cc273819f04ce04dc82d4201853a0a1c050857d0042064c38580d7061e013c192839309fe143c25a91f10b020394a419481083608042d1861b08ad1606210852f0e42149e7e9940d1be512d638580d70726241412a8201096a039420d8457218a186a25ac70b096913fe14380a101ae00841878393299e04ac092839d29de1a6c1a2833701ce139e01d95f8896b1c841fccdf329963f4a14ec287014200840c9870b009e0c941c981510dbe0aa414e91612a1a0fe433784b487f3035c1c994cf025604941ce869b2a42039a1cec0d70726533c095812507f21a6c1dc432b810a22120f0c9531ba1064e0278ffc8247192c595404f80420a1c050857d01ae05b4385804f04f20c0c98781930af6340ca478837024606e43178d3d0d3616cc8b885bd01ce42aca3f4193860609e4385875106d2156455789691161013e02782870142035c0f08d5900423f7c38583930a4e443c30d94fd032653bc1a28337057e45148de803901cd04de610967f04e64b62027c287014207849da8021009e0c3c06b8d59032608d49e083430ce652b414186e7026e4b541954193861e513c90e939a809f0a1c050839301ae07846ac94ef066e00847ef870b02da1b0c2be81931b92013c9ea80fd228a0e74287870f24561b74a5491a1057e09242978c592cc2139cb21872089cf1604748439d873a0394a4180a721560cdcb189464873b109421086e10db6515a0c9d3b51ab20e4ca569215025604943188343032653a41ea85d683c315f40b687510ab22abc30882870142008433c83690e16035c1c988fb09ce1c740f086e1061e1b5c33286bb02d614dc2ae839d01ca191c979439d8c0213fc35e82bf01f2198c07384512cc228c44d58faf03b20e7235ecd1901cd1aee6e491450cfb069415f4665850e028438580d707260544212937f0cca01e407290ab02d60afc2ae80f90cc7198c337c4ef12b5198e0a68787107a3fa42428a5483c30a1c050857d02da1d442ac84e70e3a0e4c557861101ae23ec010867906d21c2c4588f2f0572549c33192f101ae198c62c857d0a1e1b9c902890503c259847878fe5176e314a331c08b19aa3262273c28701420e4c2be816d0ea21bcc0a883690ab22abc30880d711f60d440ff860b004252b4a67869907f224cc0928f2f016a1b84273846d23ca1c5a323c0b50e2113fe62f8c212cfe13dc27f837704e64a8462845819f4a3f1c3378fc889cf029ca8b432b861e0e4c0a886f501fa0d446ac96e7245a092469781ec84cf0e4ca67812b024a135c0c983d10845064e19594ea8253080412d40299e0612dc8104021850e028406b8287014200a41338021095a04a46ac871d02ce1aec256857d0a2249943314167860249a2094c28701420e4c01084ad04ce15f4014812901e237242889265206e059c8a2914121da013c31893df0d7a19548a08d811a4a064c1b490cf096b4174b539040832739bc81691411b0207441c9815106a20aec15f824903ca3dfc2c0902721fd04a60dc912f02520c0409181ff0326007a0b3c0030052008425692650afa144414380a10abe059cb0f858324ca15f4288871d0b0203b2133c2870142035c1338d59005243b40b691df050e02848a0862f004212b407e86310dea34941c990fb04aa0cdca95894d096a000a133c2870142035c00182870142191c01084ad0e3a139c0b680290e16099a331cf11205a12dc83142678abe12b42be851124ca1214788902d0b0220e425b82672106597452946478006139c14380a107261c2c323833704aa096c03885e929d649dc091869b0772039c2de9521215600e429382bc8c8f0a1c0508021095a00a40b684e7096b) (ReplayFast.packedGroup 6 0x152452e412d8c5204b228eca1d295e0eac315851d0d791b7e2a689f726320e9236dc6f5072a107c06d888b14ee18043098919009a428210ac1d10429051e38c81468db30e349a846d3868a1b4a360c4ad16b91af62b791668cef0c2433b4037806e548235dc56910e5071e27281c68cdf0dd4337441f8166107a28dc1530a35028614380a08d7315243b646a383a251ca16cc2df05b102b629592b68157054c8dd40138dee004a000c0ad000202aa21fc43f1e8919263248a9e8cfb19f4afb82111c0519f67a48e271f8919e61ad8183264919de1ca86a1288519ce5518951155919be1c1837f1729199623e8b528cc7096c0e289328c9b043c663464b9a2e2d8a323c7dd103a0e94551463b80660eac5e242e994ba0a2e17489ca803b0a2c00e463584de193ca2686ca85fb0e4417e45d793ee4b4450145bd9dc23ee42588fac8b033c2c81f84b12049143e300884a859b09c416644ff86e22f02269c46f1429131e2af8561149512d64de818313450e06135838088df298c94e8a70865718040268d38864752545fb42e9ab622922164c46709750b1e9c28a1e80d701aca85425f82aa2172054c75521d9013e37a839501b60d9c05b804f2a0e24aa027c36703f202dc0bd841f045a4eb4054801e8043000c2be828701420084027817306ce07e41c387a1016e541c9c84241a5b6468c69390bd2c1d03b61bb84bc809f000c010857d009e05ca05ac37725d5013e14380a1009e02d41c38240816b02d4076825f058e587c4e6893513a90b1e12f80ed0aca02d4163961f14e2362443a881d0662009465042c784be03b4027830d016a159414380a1070e587c16388cd2a8e423441c8d89193e160a163c3832c3e5b7c1648d8906be18144358897058e13dc60942c9993e19da12fc0ed04be27542b2828701420e1c027830d059209e4a1b88390662272a164c0b52c3e4e844e5425f809e52b40768287014202d4164825f0aca0ba46c4886b10ea422440e87270662305a174c63b0ced0b2602794ad050e0284164825f8e9e1a9c12f80df0df2131a164c0b52c3e4d841648d8906be18144358897211213dc3938c0c859319dc27b8c8484bf0d8433d937881db00844c280b5004216044ce40b58006013c1918021248d013e001804f050e0284010857d016a05cc1c6836105fe0eca05ac57d004205cc05a857d0a22013c932905a816b0a1c050804f04be0e1c07695d50aee13fc317873129561aa416484e518ba51d41e7841d016a47c407290ab05390b26027857d0656013c14380a1070e03b4aea862f295613fc12f83cf05d2013c076828701420e1caea862f29560f3c2bb87310d52222427f825f016a0394855829d0e4103b614380a1009e097c01080ed09ca2b5c8d288af233620e425a82c908dd12d6b0f83a488df0a1c050825f234a466c1c383610766449c2ac87130cea0ab42378cf9224911be14e94748657145c82d42e9a3e2520421040ed809e0084076904a809705ec05380e701aa012c00f40ed8bae0ba42b280ec85d311bc076c58308fa03b20bdc1ff01a210bc058809c8153035447d40838abe3cd2027c04f010649942be8771050e0284054888928de1acc3aa896706c20ec41248d43159d02a6932802115ae15f43b8828701421d4c3a591a52abe134a041c021009e3174932857d0ee20a1c05080a90116020c44487550762143a041cc5d01160a1c050926509ca15f43b887530e960d841c383b10ab20b243a3808302f6497c35c865b267e180417440a998ba4994272857d28ea12d41ca88890eaa0ec427f85bd0d82038c072832b2156520405445bd87621b04a4085bc896b1d4c3a58361070e0ec416484b50b7a1b048f894810bda137a2ded4b30b52021c0d2432ba356174422b404f809e16f42be802127561d541d8857d0655175e2a4844282f70b242ac80830e8e497c06f817b04fa2a543c582ba8b7b013c2be875307620cae2888fee825f423424140b58c6a1324213404f8afa1dc414380a1016a22243aa83610762013ca3788b91a7a049c0978325159d013e14380a1016a15f4444875507621dc4010804f0b7a145c27f83610aee2224195850f01c601fc07292270772365400f849109b2136c9a494dc8b7b013c14380a1016a15f4444875507621dc4045850e8b0325444c9450f86c20e54195939b03da06ec6e3850f04fa36541a186968a1f13fc1ca8d4506a21aa41248db6809f0a1c05080b50afa22243aa83b1009e145c7f7404f809e0f3c14380a1016a15f4444875509fe0ec42c0827b0b7a115c8d585cf057a041c043857d0a1e1d522dec5a50b4e039434d83ef0c6916061e785a70afa1d541d88361283646dc3f4858127fa115c072850e8b03174c2d48720809f0a1c05080210afa02d4444875506c20e541d884b509fe15dc0278db70686123c26e85810a2d013e1ca87250d52013a2c0c287014200841b08395076212d42bb88891b6e0d0c24784dd09c61064287c6c10e4113fe31886af1b6d134e1d88279059215641c38361116254b433a84c70d6a351406f81530a86162422c916924f5131e13c838706c2259c45a81c50386049c6a283258d36176a174c04d084e10942698d38816b02d42be875307623fba05ac57d0a2e1d2c16485590ea60ec414380a1070e0d843b880b501161d1c041925f0cb205ec06f860104fa)))) (q (q (ReplayFast.packedGroup 6 0x20c50086df131102860198083004a028423e89f68143000c3888025014209c44df40a1800616e40128b8d13fd020e012801913e100ce01280150066020c050818705122ab42a686471ae90a2601280330106028400a818704d6000c1b9828915565b8c543875315460d5c2b091370a922a92144c0250066020c0508015030e09ac3a98b8c846b0e7c5ef4187810602840128033064227da041c0250066005400c8083000602845508187179a153431d4187adc61d3a041c0250066005400c80a115422f2c28083eb1789009614989390a9a009414480d71ab2043c04180030b720e5c11a8355030e292422180b703f215841d28d2b04aa211430081ab0fbe42e44bd8b6b066a283433b89b08527009414480d71ab2043c04180030b722944b0f8a5b074a13dc081911a851308d41aa82890a9a24e44f18a4908860be2144c289046a000c149850a8513009411a800301061bec97182930e3a131c5f842358006020c00c8289003208d44c6828101061b0c00c87190e6e4b8c3608a20846b00640018083046a276c144c5b90503289c49c8a1e846b006428e4187ac3e061c49c84f91395061e52882cd13a502a61358ef6810702a421b82350006020c1438281030e27441668a4e850302a421b823506aa2b4c4cd8375077a0efa11ac0a900322892054c02501060a1c0018187046a0a042218501020619a40548523211e206442d820885030d5428095550b0e2e34193883b0f7e3f6413889ca846b006411a8019295d08d62808587143e20f43b48208830f0dac05b8617216a42e493393690c6e4f0432a86850ba608aa054c54906aa0cc41df883b064e1efc14a40a58dda2652041c083014a24e452c40a5810614043339293269d020e5368287003215f428080a514c6009404180a9030e035c18a8d59099a1d547fa40838032020c9c38a5113d60dcc23e9554814b020c00c9387050e15f480f8755133a43b438e80d70ce23564aaa8b8d0cba0dc41388273142a0a044e940838032289a012d24700330294001816d003202dc02796ff004a030c04185bf131227fcb6689ee818702dc0fc8363045a183c11393ad009e0e2c39f919f046a1cc4a9f852b0a6e1152041c019014a000c05b81f906c608b4300816d010615341ae8703263e15fa041c0a502da000c00c96ff016e0094a83836307161bd40fc835104ea19c450a899d14da5a3caad8838804b0e2c066863112590066001816d004200644058577004a26244fb89fb018627e2012c0190006156444a86610e760d948938601101615dc05285b902da009453089cd1496265c280847d0b0e20e441d90890f5e1efc3939329141e559c4d94025800602942dc8559112a13bc0128549090a20f43b48082804b13bc00180a50b72156444a8661004a20ec41e88190ed24d6c041ca590cc21b3200cc02100321eec04185bf05120e3e1d0838f00490e860108b5512a22f62144c08302da008400c87bb155a2f7c5f480c317c9020e00c87bb0106153449c84f3107642346c489ca81071eec3b68a628033008400c816d01061d4c33283a1121a0a221d0c47d17bd020e00c802101060a24b47838f907642346c489be851300845ab895117b9020e387801982da0064338847d0afd00660b680190e162b4c1444019803215dc052816d0716274c4ce8a6d0aca1404b478839107e20f4844884f0ed21c9c50a86b30c6a1c841828bbc803305b400c85fd14c500660b6808309de161c41d8019211a120c0618a5b05131c2cb5b89d0842f19cc54340cd83f20d8c86995072749029605283650e76033400a8033000602844058d67224e15dc3008217154e1e2c5aa421789de085c27783eb13ed085e551838f150d033605280cd0972000a066c0cd014a1cec1b28559101615dc6b3828707161b942778217087a1214ae58839211212d47a684711ff9085e05280cd0ab22254330873b06ca449c3008d6709de085c4c38993071e261210bc4ef042e27a41d089bd0806161c4ec883b2ace1ebc3df93291345085e0a784ef0e2a0dfc1f5851f23d6293c4e4878d2b7a0d6c13281f30f5e56ec1448216814b0284052801500662624500890913ed029605284ed07561eec4f2816d0f76265c4848a4a875705b427683ab0afd17f653085fd132d15fe52785fd13250eae2a6847d0e1627a41d5899a89db029453189eb02da1eec53685010afd02960b687b70a9a00943db854d09da1cfc277883b211a36243e38987137a5a5c05289d88f8f20ec84688390f8a1cfc38a8483233e02944c1898b023a028a276c4ed0f6f27ac0b684ef0aff15fc4ce470b9af24d3a276c54d09da1c2a372c6e513c91e8603281328f2b038c065478b9a362f623b8c62519711db60b68a51133a030c52d475388fa2a8a3a7cbc51a362d42360c0a113b6289451489f109de000c6b389c3143a346c4c6947921da28143458a1f023a0de4849947b213104861bf8120896b12d4af089850306260a348c6c118961a445ff47478206287a395c9c313e2060c4d4471d8006005414984ef09090a4e1aa883b108a1efc3ef968707460c9c1b9838113d602dc14947178c2e48c2149c61704560a4c85a4711816e185c1b590b88e1f0084500470b93361c544f4455f8e1613bc2af8583108a1f7c49a958713191c2e514901f133d1bb62af83310a9219a4906935a8d7b) (q (ReplayFast.packedGroup 6 0x282a0afc9d906b20dd46648a0a817f055c1cc8173072a0a540fc8d1d142a282c1ac856f02be269c5b5827328264f5c3ed8a0f0176213c11e930504aa0c6431281ab0c9e118c05f429582ae0e640b9839506ea27049dc87d5211259c4507823d14260a541d38a152162283214aca13138209c41cc89ef062a258c50a87391f3d057e0ab8399072a05cc2b783751a3a285414a87d50fae4224846967102be5be450780bb141208f405b804f19320c54503847b1fcd0a560ab839902e60e5468e88ac852715c41ba81172a3a44f418f95008323267cb388a64831f4f441f7841c826f01cc03284208113064404581b90526064404481f9215a56bc1c681eb14ee594409b81091bf902260c7808903d506461499597051656bc0dc8191044623aa0c8c293045644340c8959705160c841b1833b2a0e56bc95480d7059a05cc14b862f068609b414a928c852f06e40f683092b5e565c940874d12b20a5a190c18f03722b2a17cc48108f628ea166c0e32b5d0a8e0848dfd0a250a5e4c7959914710a562ca858f230e29da149c0e12b5d0a2e0fc95ab21710a260038005083e0372012c6b300490a0635794528483027405342358f2615c4391422f8aae1d0c2cc42178dee1be406f41d58aa60dc446b40198aae00620e3c3952505061e1998f54828b385410782111bfd04be3b1881481db000c51940bf9eba47c47c740a1a16228ba041d1050fa901ee7fc916b1ff5012e11781c70d92103480840338006188c03d402187c2136a00cc7431059005631482808007008401980150066000c2df801917a6280a001c033000600564f8816d0066012c00a8988809713dc4fc4015803200cc501841313ed000e019801500061c444df8019140656c44fb4033809600cc27b808306ba15340018015030e158c524844312a2255c69589cb143e180405f408389ee296a025c033002a012c1c3836500061c440418745087a572c27b89b12b9a272a041c3bd0065012e0258033002a000c388849709ee0a2a025c033003258ea019c0330ac6020c0258003002a0514050816d133a11d41ae88970b06180441d80bf025d02860258083006605142b18015270e03b41be83e303aa085c1c980d7299e043c05096412a121b444bd40a1809600cc04181450ac6028210bc99d097a26320eaca63097a2882076c563142a03b45024145828a07540b684f483ab07541be92db02da189c4c941d582da262a0a2c5630de200540a2852103aa0df413b83e3042e08d41c980d7299e043c98983552b0e54244bd87d50c4a06aca8987cc846b00540018711130a2634ad88992842f000c00a871114422734ad88a4a83ab05142a48a0c828b158c2c188450fbe561c502837d25b6189c50e4033810600644cf88f300660064538835d0a9a012c0a28a168067020c0258019142e267c15188f3002a000c388801913aa0d6c1b88033077d020e025808303aa587c10b41d58006156400a8083009649241c3836503aa1d141d9847120b507560ea8afb0826293a10bd69703ab104c50540a5814a283c7908a20814b45ec80f8a048107012c00c8a170e4e422441c82890b0d012e02580a5010605b411a899c817f02dc8694083802a029402581d50ac602fc02581d50ac60e0cb0f85831072420c9688082817f0c1caa388392c3e160a052c04b03aa158cb0f80a1842e160a025c01500061c440ea82932afe012c0b68563002a13d44ca89851336160c081835b0cd220ec6ae87bf0142260a025c293002a55fc0018365014a04242ac871103aa557c9908295009615244e580bf1361012e6fe8383000600542be91a32c1e0904345810f03861a6c0258517287d0a564e689031d0226ca149c0a503aa158c00a924708b628841bb8a552af62882052c1d5052655fc14a816d014a266a14ac93529a610da149c003002a1c440ea856300320a4c2428839108a420c3ef9587143e52bc4e18a1d0dda0d6c9688a25064e25a439586b8852700642af9313203e13d20eac1d5030d0a2623e8a5283ab006400a80030e2227541ad8a5d05120754514816d06ca267cabf856514de0cc4334883b107a35743df878713760a5c0a69567030201e42d841d58066006400a80030e2227541668a52830f006452e893914e1028646a80a0828b0dc415183be814320f43c3883921060c1423f81b9021e05140f34015852607540508015030e158c14a95870fba207419889e2852b07544ed418783aa061a140c627171d020e5288083149d085e42287df2b0e0a020eac0a102da075405080150ac60a541988a1f042e292214ac839108a420c3ef84932b0e2872149c16d01410a260818a5c83ab02840b680330032028400a8a5d14520dcc1519580814302840ea8986846b24e44ca41d583aa028427a8584842f18b49cb41d5814200644cf40a1842e02840ea936113c1085e0508187803227b2050c0a11182006429284531491028600c837f006658ec69380c514a5020e2a6856306dd00ce00c86bc804b4a6426e4019804202840418025003216fc0c39193051200cc10b83a512a221143f28b4e842f13fc11a40338066020c05080250b7e061c144821701ae53241c74289804a2d641668bde842f16fc10b8a0106ea4bac4df41878066009405085bf0106061c06b8a0106b227dc1d288450fbe2daca3389a52b5e27ba0c3c0250142) (ReplayFast.packedGroup 6 0xafc13c831888d70c64743831a88870e443b74441895e12c478b4243944a28844ed8243145110e608c8a2088633c1478083ff1df50f8e15b876106310f5639a94a70e650f362e8893087772ebc3138bba876f0edc5d4862b18e50ede3148627173d0e76ada902a825b456c096840d07fe3772096cdd7080e402200ac015025a2e52198c34b0ff502760fd80af013a10c4a18431f8aea0cfc0fc81fd25464a0a167c4eb2ce90b36346837728810a5e2ab917484130b3421b826b09e503c66ac83970dea05440fc90a129de42b4a3080f082af01443a881570c720c841df88990779055e0288751040608cc1c980d7063e4314863829703f2095471d90f302ae082482683a70c0613b20abc20702ae10d405b969d11f239c48198e2d1be6016c167429780a20a5c101431f84061c040288297852e0efc18f8194852f11d419884432b620a5a18fc3271c660ef2166c26504e20b32167c02319da023c9228778858b0c3c374424b864e189c1de420988f6120426d4147828e1a44623420382de03b20ffc68d0d762094860419389d6064a0cac0bd130a05bc1f140bd87c602f40b889c2817b02f44e881ff13aa06544df8afb138223944de88e113422dac3ea90832a6627220ffc9d1040607fc4e6420386ea0f8cb3894130f1e0c7c1a996130f924a7c66d89c083ff0f8c4e8837504961ce44e990b1139502f61f181ff13aa1cf405e89ca832b0dd41f196870fb21da44e580bd1a1a274c3a1820913a102f60ca89d1017a27540ffc57103fe26fc1aa95090c4e27220ffc57107c64c6cb098d0b02d226f44e0838d11c20c0c13c89a1286e1a9205ec19513a20f8c2ba932b017a27044e6823d137a0e040ff89bf2636274c05489c883ff045c1d185c52d7d06561ba82030d160b144ea819503fe2732162c4fd06ea0f8c38489cd058a26fc084835502060eec75d96ab0a0e3ad420689c4858b080c34789c10d160f8c1ba90b113a6155c27e83690e26198447289bd0d7e268414dd0d516d5080e1f183752162274c2ab84fd0d8645544e6824b13aa15c495282032671092e1ba89d1139642c44e984fd227e270408b81ff0d160f8c125838119d60d4c4e4856f198d092e1f18557058a25fc101c66122ea26fa0ffd13f13820f8c0e383811dae15bc4e4419587c64554274868b251a27020c9c1032ce902f61f185750e7a4cac4e0837b0ad659c484487d5116e274c98d89bf194a02f434581c7070105ae1af870302c715441d0415f873e1ec41d24139870e0d8413c8193057104ae2d194b081a73bd4751813d1b99033e6d48ef1028639da023d10109cd00ce1a4813b056d009e028816d095a1d548768027063200cc0b184d7099a43ec72e8fe31fea3dc42f180471ba203947cf8fed1c2e08e423184050271011e2f18409274e1fdc3d4884880670e5ca6780d7059e3e7a013c05102da1d5487691410bca0e5c37a857902a2057c01394cf01a6033c06b80e104963d2c66791cb0b4a17e4095845708b24394296816b03ce00cc023829f1b2a11020b5c16b062904ae3aa84f51e3640046fa8315053604f47614027804e2144028816d0eaa43b4095815f22820e5c0a881ed062a333c2fd816b9282508a013c05102da1d5487684cd09ae04940b1812b02be1aa48a083970dea12b40a88343004e1a6c64c839d07aa377c076402780a21d5427a861f20023f5481a905d1bea0c542048143032a3b0c7ac829b004e092421c8f8882bf01440b6875521da0e5c2bc807901c60394042808b02d605f40af839d03fe13d430f8255243e40020afc39702d6043c3aa90ed2282057c8b88203199d057e1e687d90f0e0edc1cf94a302bd0f361e683b789da0f8c19083b7077d0f3627784b91ac611aa1b7c3cd03da52cc1b7452583da52cc1c7452386ce0d446c78e2f0166147a158c2b12776190c83245219e46075c6d9451f866a526a28ec0b708ae498cb4e45178ade0572285c86703d90e6e1de88c1064d000e001839a859f000c167418d80060632028c00300a1141600188c68a03000c55a44ff8006574227bc003183913d60018b6e89e7000c5a644878006121a277c00318f913b60018a6889b7000c63644c78006141225ec003142112e60018c08896b000c601449780062fea249c003187912160018a5e8907000c560447f8006266223ec003155111d60018c4888d7000c614445b8006308a22ac0031791114e0018bee8887000c5bd443d80062a3a21bc00316cd104e0018b3e8807000c57a43eb80062d121f1c003139d0efe0018a22877b000c53543ab800623421d3c00314810e9600189fc8743000c52b439f8006299a1c7c00313690df60018b2686df000c592436580062d0a198c00319250c9e0018a4c8643000c4f342cd80062e4a14bc003196d0a560018c6482bf000c62740bf8006318a052c003179d00860018a1102e205bc0108a05131602fc0af89d88043000c50b8a1102e205bc4c58021014a283c4f794d32636284a010ca0d000628440b7898b02e2281455c8a17052a00845054295800628442cb8507140e282c23d904a80430084ad889c08043000c46089d9142215cc2b8814f0de21c4450492d10c4e153c23b842b10fa2204a1c87cf0ed6043c244802108d5057e0af89c110da1f54844913b1415057e05f89d902ae0e640b9815f142a1ce46b38a091a2e))) (q (ReplayFast.packedGroup 6 0x1bd41ca80db14ee07e412a86db009e0d9c04e82b900e2356401b81bb21e20a2c04f8327074e13b41c784bd08fe154c301837b1696111449587ff04ea045c0b042b991ea148a147c571198d08560b9847f097a045c0f98321065e0ca40f8838700a2058410a84ed0f7a0e7c3338678842b07cc1908387097a045c0fa81f7065e0ca40f883ab03060d6c02884ed02c21ef433c8291042a1f2c3c991eb28d612143dd83bc82c342243e2955701760584133c56f064d085607d80ff04ee045c49f82cb0bc206bc43441ad897a06b4190420b86b20d7c21b41e7a4d607aa0b5c37b029e1f340f8955a82bf11b491341238812048c29540eba1fa441a001c1710005034e536866914b500ce12a888d04b1000e069816d08fe00cc1de85b100061a2c38f887d211a03aa066c26f032900ce0b585b1000600cc35081e7019a341c0af40cd80a2079c00182e3019a05ac01982e3071e0fe422e829c82bf0e3c0af819483cf000c39283b103433f9c7ca86431fed05ae18281e702d606820f3c30503720e1c1d983371c0d068618281b900a2000c01980cd0e9624a436a81e9231a058c076416b837205acab38e05260105ae19b8e20819b000c1c3836303f2457c86480e10bca434c9d680cd2441000e0b88051000613b20a2c5ab1f9904e62ab8050800705c4001830702720e7c01983a5060a0e3c1c6815f02da065423f81f906c600dc47a8145077a522c5d09103256105160fc8363071a00dc47a8e9f00061bd41e082d5068603849d641398762000a082d3352605000e0198171074a05c4028816d00061b64493838d006613b41c7847f020a0ef437a83c128de1cd448083af090a14ec0af8119032a07e47068ef2820b05c40b6847f00a213b4aa3886b01d7455c1d040d380660e92001c033071a000c683817107660cd417a81b904a20e3c0ca80d32a7a0e92069c1390341000e0758037075e000a022c0452d362ca2022c6050c062bba01bc38d25ad000e0b880eb0066011400480d3006e04140dc8251071e04e49608fe7010e000a09cc6890f2104160b8838d01d60954071852481d709249174037808a002434d85db01a600cc075912f265a0e3412a8e9f086a039c01c8037007a0b4c7fc8f951fba384c7508f3309420a3c106803481d7011400480d302e200cc071825101d6079c10a838e81d707b499640d382e205b41c681f911ea05e474f90b9044e4eb48d789730d0202ec282847e808b00cc022834504fe041400f8a7702f6347c89780d302f24b32069c17100a206841d2861f01a603ac0ca40d38c3e034a075c145071d034e96080d307d6100c304837c808b371c0b8816d0c4a0e3401982f505ee06e41288249021e460c1a88e9f0dea04ec6cc80eb0f320114072841281d711f4a1c8452808b0b4c0cb403391520d8417f83c302e200cc0758967116a1afc0228249041649d41c7921d258101160758967038605b40198d57116a05c402883c305fe09e41b0838d0d2e36dc94c874b2a6a01142ed813881d70f0c45480eb05e205ac0ca4197832e0652105c1b9038609e415c8cd304cd03ae019817100a205b41e182ff04f20d841c694a501d60d9439284232372462491c91f9057201cc12a85fb0e961b5410585d506dd108e39280510d4e1d2a1b2c27905fe05b4019817100a20f0ca829459231100ce1b083c304f200cc91582ff02e201441b2403386c20bfc13c82bb241600cc0b8805102da0f0c454838d12ce22d435f81c329fe246c47e9161095616cc1248db70e95104e960838e86df108c1b7416b82d6125a1b2c27929b905ae0b8816d08fe05c41b2873f077a2334846860502d50d9617f8279231605c402888a9071a1d2c45c8365082609bc7ca436580a20d8408c84f506ca09bc3028cff1dce4584a8d44f589e21444778449782e216c20a2c0e5028a5a8a249c74713e111d651b8a19145e343451c44559d5e3adc2008ea887ab0f5cb0c8e6c877f41b4825863f20d10e5e18c85a880271c4c870801323690dce22a84750926351c24b40bf817e0a5434784b4841318444a241639fba3fbc2058fe681e316e407883210b620efc1b9860502da03c41cb820902c6470a1dfc195072f16e41cb80f10b620d649588321074e09ac1b992ee872f05b41df85bf074a0d9c2d880f1064209ac05b835902da0144193907d0c560ef41cb91470b5a17a49e4875509ea12f41ea830f071e06b47b243d5a80e50941c743978af60e5c1ea8f988b7f16fc2d843938602469a078c393032a03c42dc85b10e0218941ac85c5864e3ab41de43938b7203c41de95b1064d03c62fe85c50b72035c6ac810f072612f40ca81f901e246b442f83a48bfb16e42d885c5097a058c76245c58b6216e42e2819502c613e22e2c5b10b721bd40a890a5074a16fe45083a08b7305b41df45b180a213b22c3c6012d3916162b98509045d160e31c857f802a41b22bec10906363a822b2c9912ce228fa2b1c9a91346260c47289ba8ac33c646f9813d1d81157e5a38a81163e2c0c0548b308ab319242ac8aff0c522cca2acc0c50c4e2c1a2a4c6150a9115362fc84588a5714ac6f44549879e4642295c409024610146ee41238822048a136c26d05e90e761ac839c89eb1d54a4787508813378c81c8409204513ce06289da89df10648df44e794f22be458c88c11641136e1b387668973) (q (ReplayFast.packedGroup 6 0x4d4a44832104d206b4769419ba22e24f46c596ee832f07e41c3836321a6000c1458f4327e1055e1ba96aa82a313c42758c3e8293382c0a48e01041e386a0a4c20d04223d02096cd730455048e2128123006104a60399234824b10840968030820b14b4b5040ed8ae6229a06ccda31d52103475940a5814a3aca06bc1411cf502fe0b78050814b3abc1ff8ea8810704147d8404f9c6e0142018c083147202940188a3701da052450c804f146a09c413589c50d3a2772041c203131e00c451b80ed009e28d498d89f30706029405f8a1901ae281c47282712d0e277404189c481af00c451b80ed009e28d498d89f3017e28641aa82032a3a263a052c0ed014a080c4c78031146e03b40278a35263627cc1aa82ab0b0a28c204ac10f02c9013e0768171009e28e4101898f012a28641d187d521064c0c516409581da02940278a3915f6281c135827104e6277404a89c4809f03b40278031146e03b40a48a190e721b0c1ba80d713e60d54b43901f0faa28c43e2913f140e0c5413b8117127e353c3458add038e277206bc031146e03b40a48a1906d2336c6758a0713ba09ac76b856f145902fe0b880ec806303b401880a582e22862050c56905990256acc89aa8063025451c8031140e03b40b786fb2146263c2b88d0b13ba028451a8377073228bc23a855113e64bac1a789c48143025451c8377014102560768031140e33ec51a816f131e0dd4050404f82de263a018c6fb2146080c4c780312a3a28e2018c0310fae423402789f322ae28ba027c203131e0254515804f1b6a02f2027c203131e013c4ee80a9145900c604a8a2b0406263cb7b8d75006227cc02789dc812b0dc42a996f90d2a4bac43b826b138a1f7c4ee96f7006e27ca018c6211389009e01880a5084e02fc04a82170b9a1c6c2e883d3069a0cec379834903360b8403887e903be43e401380d7024a05bc455816d020e18942d882bf041617141b940d78062029421380bf012a085c1e783d30b9a0b840388131002e1c6c05c8196812b0b8401880a5084a04a40cd84d109aa109c03880bf0fd2077c87c8027012a03648cc90f70262005c0b880d7062a05440738f4b049a091c6c7836902ae34e491d41578e9a0efa0a8d1d7017233f49cc40d782e2005c0ef830f02a2039c8eb80b919fa47d406b90f1258a43148be41518b0a0934070824706a20db41158d390b9a18648be85f5258903660b7809585c200c405284250252066c26884d5084e01c405f90f9012a0f448eb8151024a05f406c83b882a30b8409480710fd243e487b8157193104a60a8919919dd035e21985f90251025601880a5084a02fc170807121f2025407380d7293e055e1238156812b01440cd8031014a109426884d5017e0b8403890f9229a07540be80950ab50756170807121ee04c400b80b903f2055e0b983ad2c720d42052c031040243cc1708071004e066c0d5810f04060294345898f1472281c2b893e7227902fe018802703360b8403881ab2a2e17bc2f6812304060296087813101e613642ae857309060a5425a84f7227a1e3c3e482d1059602fc13b80a5061a0a4c22d403183360b84038921f03c606d493b80311cae14e429d85730af2527487b90f502ae05cc02885a303c60e1c1b0830d01b60d4494495fb2c0d055e189831700a2168c2d7868707621b8a018c2e100e2009c079813100620b8403880f30262066c0f192770b4606d4118937f1a1205f40bd83de806305b40b78156804f066c17080710aee00c4140964d004d00c62bb807110a214a40798130804f066c0ea857705c201c414087e9061e009c0184201a1e6048a013c03702de009a018c1d505c201c40cd857705021fa40ef81d1072a080414386f5233243d4098801702a603cc06d80311e96091c39991191b1e135c1b482a902e6048c07085950a8a0a3430f8d390bea10d442b85c104ea40447a38df712b909d60918275057246cc3218ebf20321d9483542b99e8a37dc0c4879d22164964806427582463f4413a8f451d1e1d947d142759e5a37dc0c4879b0f3a20448858487235209d2146c2b10efa3a4c0a18dc080631bd41ca80db02a6005c0b9857705021fa40ef81d1050e1bd407380b9086a475c2aa804b084e16642a290f3085a112c8f2872510ae17049dd82b10efa3cb4749803103121e6c3ce88112216121c1e582759f4211847d442018aee0b841c5830b27b60a0493b41d5833607542bb82e107164f6c37a807107620eb43e087311e96092431782eb2bb6215c1a89199120d07560cd82e1062a07546a580f083ab15dc038813101e614a411e817283770e5498a419b85c204d40b0c16f01e104167e184011f4d027e0379234813b053c2b4848b2606041443e887f26da208c164403786ce1bd420f8395009e07e436d80db14ee095404e82b9037600dc0388d5902c205c40ea809f144e28544ce89b9148a09cc23b81171dc1027e02786db072a107c37a80db14ee07e412a8367013a0ae40dd803702c205c40ea80711ab2027c4c889ad143628242b782731dad027e377804f0db60e5420f86f501b629dc87881f904aa0d9c04e82b9037600dc0b0817103aa01c46ac807500c60a2c04f8553040226a44c6860308ee01341468d5b0912066c50f848b14424a4429342018aa608043e996f883ab28ec50e89af14a207545054161883e) (ReplayFast.packedGroup 6 0x184c38380ab282202fcaa482bb04fa41ec9b280cf82c600c205fc0e5044e08c40408cd881670034072805102e2001c1b58087007600f4115851f1a2208c2057c00d013637f4028858f01c603940b8800702721bcc0578345067e07ec0fe833119b24a64053848f00d2019c1ec84df05e61ad43f6831b20f60844b3140afaa0e0dac1168227275a1c1caa4894f05b2250416e84dd09be01a40cb409b80a2163c072950702720dac3798039020e03bc00b809a81330144a1580af0502001c028817102de0034a1580b300f2026405f8a29019e2874510898d023207fa067cc3b29a62aea05fc0f9017e2dac139829b0fb63e4c33087ab06360c640ee818109b502fe4d789b1135a26ec4c190dd13650266003805102e205bc00680e300f205343c287870f12420c3ec886501322dac4dd89171305026604c86cb028e1a340058abf0cde56f2059c051285600340b78007011600c4052850305f240e2057c05102de001c052ca611336293c5378119037d0196028800d02720dac6b385990ae60194042808b006246fc0cd96a880cb0144003800d02e205bc6b3836b02721c4c2cc857321c2184ca0880e300ca03e48f0820105023fd204ccc33188e4c0c55e40779fda152c7cf4065801a039438b836b00a2001c006942b013201e409c86f32a0e05c403b810f00ca468409a813327a21074005801701e616b42f384330a8a163c05285830ac609cc7e740a5802a2e5c32496710f1e1e1c04183bb0c525702041c4f1029501dea83807700d2480491a8259010639ec0578ebe810709640418f051bf63c5477d843b076d020e12c808280ef107401880a5086204fc0b1831b0632429431c8076813302cc043803b007a23f41138031237e07e405284310c72020e09f8077815e415200cc0cf1a9a04fc0a08d9e801b0064006804a80273784041813f028636aa006c051001a05c409c836b0b2e4384073822501661c4c300804d0b1a1bcc679854501de001c30986570d0a183406f80130986006404c93e3043e01dc15b846b02de080c2b1407784f60d1c2628076813317bc09240138c260dac005891907c65b04a7d400d801a02fc04c80d511ea03440fc80190e2e001c09c805106d602cc20f93ad2172165c30691290e250036006809901aa23d4068805102e207e40b08019000e007c28d80d9062a004c09a850709964fb40184013827201441b580e10b2e4eb438980132b261a1206cc09901aa034400f851b001a02fc47a805106d605c40fc816100321c5c00381390de6363c6ca824d04a60364055813527c60c641f182bb055a165c0f040d98132146c06881f902c2006438b800700a20dac306893104524ec406c81a30269003605f809901aa23d406881f902c2006438b800700a204e41b586f302120a246ca801f001a03bc2a284330bea24c406c8228817f1634028401386d60cf413d8012815f192408c8b968133014409c836b041602fc04c80af01ba01bc0ea8139003202bc028871706d61bcc07085970b1a541c870860d0866151432b84950a0e256401840af800e04e4028836b02aa02bc0fd8227124a165c38982a10025026605f81d50032014409c836b0de60d0413080990b2e163438985450cae1254262812484c302fc06e806f00320492105c5970e25075600b801101b9036629e843301ee0ad4933401980a20dac00c820b04c21744a5d80d903aa0f7a06cc13906d60362142c0b310a60432130c13906d61c4c2cb8050841701441b586170b2e449a00cc13906d6006406cc0b71e3d00661b58019044e098493540839d6239e40a08da080330144073816f03f207ec06e806f0245001e09c805106d61d0c9fc92e5127643840b7801924de33f4a08800729750066028874306d604e400c8471020a05bc972931b0212161402580e52246020c1138309010a01fc09a94708097012c2138030810701442c2874326364b9449d810906d604e400c847102e2020c900831302de50ac2cc90e12a92038c3ca800b22620364749820b04eb074c744420b9c6a156483640d980a24c6c3a1836b0272006423890e12a9224ec2c2897d0d26240c62694d909d611dc5244083a7ee00c422a827501050066028931b0e8624ec09c836b21c2161497293f900320a1406c926f19fa5044a5d81d582de001e003800525ea039a06cc109041648042f586e90a1a00c48df81d501b1082e084820b00621434375428580a24c6c3a18139050a1ba42f685eb021238449fb83df041600c2142c58526361d0c286810900620f5410591bf0a150a0627e84f114a909d6249827312f908c601881630b2e3ff210ac48100610846a83836b0de61c1c11581870da6174c92986751c61083e59c8273187d082e05286930902412a101c61d1ba63ff2100ca5914c22894167899a83ab52cc4be41a3899604920cdce83079a0f6a0cbc53d0922514400f418d81e205ca066d201240e0952061c003033502f61d287bb03a20e2c37a80f100a2075400193110a0204d40cb91f10fd252049f48011017a0d8c0fc80c321e20334114953f0249033657e8285244102f60e880f1034606340668183017903360668ec6831b07440c6843d04de3b1a0cbc0f103aa000c0e88051032e11fc1ae84ff0dde12f41bd8277032a09bc30282151691065e8af80c301c2065a0eac7bb03a20e2c078819b0a02))))) (q (q (q (ReplayFast.packedGroup 6 0x11fc1bd82b5070e0e9413b946b0f1e1f2416581ab291501c6028807100060c82038c071071e09a406183a505fe3e52061c07109da0d740ac80c3073e54641d0415982da0e6c23f407182da11fc1cd84ed00e20e941828159032a0d8cab3823302da11fc39f839f0cce0994435958322960e9c0f980b72b420d140fe81fb02c60c9c66681c1018a18ac8a38e5a84cb422412ed13b064d07ce3008603045a02dc1d3407182b206541b19567070a05b423f830504f24b240f9873f073e1984038868b0d661214af084f10f1e1da436340718dea09e41828393070a49744b38d5700e20704a3788f52d6107ce1de874b0c5250e436788be82b30c140b6847f06fe13b437784ff070a0d7c13281f302b20e941b08279056e42243d994370f9a47ac1de84850d661dc4a37415983e60994276860508fe0dfc27f825d0f6a056419342b78c0a1eb4435894928921bfa15ac4bd022e11fa159c64520d10ac619991e2855b03cca4e4063871a07e4031412d825a115a150c2a11cc900a62c08029096612bc77f42a19cc212c471c429f820a15cc69c96188537001c7a14297a1020792149c29303fd0a5602d846305120772149c82904050a362d19226851704147944289901a082a002c00507b90a0613c83672a0e07e420f924b071a0174113426d816e15d439286ab0d6233a4221923f0a9214720a5c1a90295098e0598dea84c314349424253a8520822128c35f032909368be8ce0848f0cfcaa981868487292452790b114a1052621f867d02f2052211ec367045908c653b890a84534e1c40142259f623dd40e98f3e8443224c7a9421f989a536405982119ee63e9c0e98f3a84170ff4243420387fa0f1a100c3fd079107fe1fe84c683cb0ff41f441df87fa0f9a0eec3fd07c900c62078030839f11ec01841b988e600c20d4c5030061068e206803083371044018418d880e00c20bcc405006105be2008030812f0ffc0184075812e01d2066d0fd0199030e39f80c282c70e4413640258aee009200ec3990039056613287fc829b04e4aac4147827219620a2c29700a1049e09c965e81f34c6c02840d986f20562068c38d1149033e10b8e308183085c6a440bf91ca0ed4aa540b9890a05bc4cb40af988a2de465895b11915011605785090e7a15dc2cc80af018214242bb869f0a5a155492884d900e6488c057873d0d3e14243718d051a9633ec02287bb01da4664189926f0116109a059c40b0061011602280af8f760632056d0f303d101162bb869f0e7a33ec2848d4b008a02b42cc40458a121cf42bb92850d3e1eec39e8509047a221c19f8d4b01824c6c02280b90dc61ba433d80af244241fc5398381016502e634f873d0a120b12059c9db04ca192c5b04045910e0cfc199833d047a030498d8cfb0e7a15dc05982bf056e19ec18792211c7a41fc7e6829d008902ce284873d0d3e1ba4057c73d055a1b8a055c4fb006102963a1805081373ebc25884af1dd1025e2208f0f096e4162049cedf1f5e12cc7db40778aaa116203acf01205212cc8184065a7ca0c52008c0490baa0f7c09d804919de01942f78bab01ce01dc8738075016e1a6c228918d00fe024c2558011092243ba008c5ef00ea475c0088dd521dd0246a1486ad0cae4d8c217929880ef1754024806500ee0f7c2f78bab08a2039a03bc0650bde2eac0738077027617540248cef21e6319c0ef807f049e092420a85ef1756006414f81a904421e7a03bc13b009233bc63381b900fe49b403b809123ae1344848409180ca17bc5d580e680ef01246778c6700ca06e403f824f049217bc5d580750276058407390f702620d4400b822101710196032825100ee01fe1588145277501de2f7920724d60194123824d0276012467785d50bde026453b80770352088c9ce407784f60a7c9a64065a4d6319c0ef813b009233bc87985ef0baa439c032807700fe111c04884cf012e15e4720854510c206a204bc06503aa319c02490f3082a077c2f78bab020e0062048c5ef240d01fe2ea90f324d6019403b84150bde481c87385ef01c201ee07e92f708b21374216943a80ef439c20a85ef00ea1554226920724a21acc35680df0c7217fc07880dc80cb439c2f78065024e481a032c04919de439c03282e7039e49ac09d90f3082a319c0ef85ef00ea007c04880971c1a01dc8c682b30dce01ec03f921b240e026626884d51a7101fe2aa839e80ef0244694836324361554131817280cb093417690e6802317bc03a8f60801b021403f801e80130024008808c801705e4a61400780ca00341b5813900a2165c38980e5000e0c7c11391231ff9001e03b836b0272014403285970e26438400680e301ca05c400391010c724da40fc800b215a12fa03bc36b0272014403285970e261984272800d01ca05bc0b8800700ee089c0fc831f0132022c28380a50ac60a6c121409980a201942cb8d6700620be4825407786d604e402880650b2e1c4c006912300a201942cb807680cb0034032861700a250ac85a969d22461c4431c81a080cb0144032858f001a038c072813906d61bcc04c809b010a01fc04581970062066c198822703ca058a04dc09900a201942c7800d01ca05c4003813906d61bcc04d80b3015e0c6405f8931045a4f0c0fd81fd0156029c06740bf800e01440b8800d013602cc05783190b1e04e41b586f30c1a) (ReplayFast.packedGroup 6 0x12c05181130166038c72f4113809601640718e668147012c02c80e31cd50166025816f00d2028c02c8381022600ec04681d10366389404781b1244641520d9c0e50095044e1c080a300b20dcc02581ab1e8e087c08980e51c49044e0899010823f1c1ca8640a3a0720166025811f037205bc759813f201a01648ff8f0480b306e40b780691fce4aec7a283810356028c11f823900b241242f080e50366387c3d1910924a9047e01c91450372403401c81b902de01a404681d1070208fc11c8f051fce039495d8e1f1e8a023c017811f24a906e60dc803901660e040b78069011a07440728e19011e06c49119018837302cc1c081ab02de08fc162806923fe3f7480d80e501464aec2f08e1904ba0834016923703721e921c0c381071e3ddc0598f72871f43cc0b7438182de43cc7be41138b9208341c040c7818e0444089848c818f05dc3af87590f4e1e040db8117018d0e2e3bf8e7f0ead0b1e1638a2682630a0ca14813086bf43cc91381ea838f0d7c0e391f2870f047408b8996870b01e42b0437f8636052a199cfa70c86406210ac2150d25091e199824686f70dfc1bd438188763b221bfc2cb06fa0994025437d8122489a1bdc2cb02de4b4c15d426587ae2c8c1ec85a319ee048a0b7c16f04c905e6216869881d70ccc075416f82de05e4059900882df40340b7902286f30a6c0aa90b683db07b400881ee86ef0cf4b104373847e3f0a132d0112072025c814407184ca01c20fec1fd00e107d60fa807083ef07dc0384371a1c601c20b8c17100e107ce0f98070853f0a7c038426184c201c2145c28b00e10936126807086df3ca4038407780ee01c21b6ce8500e10dae3ba8070820b041403840ed81da01c21b2c58500e10d8e2a48070845f08bc03841c7838e01c21b0cdb900e10d7e46e807086bb3384038435ba50601c21a8ccfb00e10d368988070869350ac0384347a50a01c21a2d28d00e10d068be8070867f1f0c038433d8ae601c219ac58b00e10cc62848070865f141c03843298a1a01c2193c57500e10c8e39c807086431d04038431f8e7a01c218ec74900e10c5e2cc80708627164c03842f58b1e01c214dc55500e109b62b8856f191d024614d8f1c80cb01c42aa8ce10246012c05b950700ca039c1c8826d00de1cd404f85e701220bd2188c071113e17cc3ba430daa1e1cb2185c31b03410c267e982b320950c1e2c68070860b0c640d041bb837601c217fc0710aea51bca02844285f3039417bc0710bd2155467c854d01bd099e038929904cd0bd6038855510f6037c2fc81fb08b10bce12c80b721e232645ad838d0fd10bc6903877285db189c7e742eb80c2178c0db42e7a49a01c216cc32318850b5612a8d9704b50b46168861a85a73a4474c84af1d190b462e586e6859f01c42b985ed0bde138a166c8f1059a36946d742cd8286050473e42cb8b2e01c2162cea91df604fc80842bb80e2165c09142b981c652ca15bc06721a10ad62d4954929650a3e1ac828e85130a240ef42918b9a504213bd26b04561734910426789223ca2132c73d06ea0654975855114b109767a280b31e75066e6e08fbb03363f0a129d1ab04a509466bb8d6f0336330a125c37513bd08fe7d380b31f75026e2c88ece8127026c04941fd8aaa486a0fdc44f0ca1042e143810a83ef23740e391e683eb3eac2cb8fa483e702cc0d18df50b2e37aa0b8cfd50b2e3f12028c17100a1073e10880970449070655e811717f106be5468ad12b622b820d6c4fd1669060e50e84f3131905ce2a884f882db030c83e416b9d6e04f4787416389720c6a0acd617249d052e7f38fdd0346372a090ca81259e2a0a07fc0c30555034e0698a0081f7068c0cd901281e316bc2d18f1d29e503660e782151849030e1ab8194817b10fc0ca40a380964aec10f407181e205cc028c071097a014427680a3032a058423f80bd073e045c06c886b018503661bd908904ce0572061d4d5074102f605e832102c211fc03884bd01860e9408b83872d961cfc1de824b2871030e06c80c3064d036603884bd04ee02f4190816108fe0e1c02884ed014609440ca86ef073e05ac43589808187058423f856f00e212f413b80bd0642058423f837b09fe0e1c02884ed014609440ca86ef0756045c652913d02d61e343c787930f7a1d743e4888303e207dc0fa82cb0356178412b80c30c4a0e3c9a18311077a1cfc02283f6818709dc0c18679035e0a442d080ff01f61d8a05ec16d08fe028c0ca8d1b064d028e0b68071097a028c1cf836300a213b423f8afb077a0e2c05e832103f200dc1d282770cce07ccaad88ec817b01c415a847f097a028c1cf805109da1bbc05e83a504ee0d743338add0f7a21ac99288330dfe06042c392b0817b028c1cf8071097a11fc57d83bd01860c2c05e40c384660e2c038838f035a09a42db86b6817b028c03892c7071e030c05e878e8187097423f40bd873e0ad43c3938b00f2022c0a540a386c601c40b6847f056a028c4b8830d064219ac18e83bc814701c40b682b508fe13fc02884ed0dde12f41d2827706ba02f4190837901860ef405180d928d60e3c3c6878f06221d743e482cb035608fc7028e4c814712f423f82b528d64b8405140c3817a0c841d28071097a467c022816d071e1214090847e817b014427680c3077a1cfc8cf80bd071d030e03884bd02c2)) (q (ReplayFast.packedGroup 6 0xd1c9e885a907621d340c7831882fb0cfc217853d03a248048f88b69065e012c0be817f031f021c012417d85360624a3780030e99011e19f842d08ae0a6c0e8800506c24f440c7804702fa47c44aa86a705a105f619f853704c20c74002804b06c21b0c29e85a929c6021c0878c4d29b212b419f804b085e10d494c817d01c643d412c81a70416203c40990df105607fc10d8f2d2a3e0cca10dc22104e6127c24d80151d55069e0e8825929b210d40d38a7304e60054a1c8a28834f3cb47298df708ca3ea474a849d052502c611180e50462088c00b80e50536012c8a683cf089202c4020920103dd010619e951707de085c5c2401783a2010429780b703a201042978223079e06641f683f1002d066614d80df247e5aba00bc1d10082088c11a83d1082a07f400890ef246a477400b40dd8e9a0fe200bc1d10a5e1e5ca9f813b01ba005c24a837905ea0fe206ec16100a2039c06e900f214a04d40b29643033206961398a20833313ac4ca827305b101060e88223046a08dc2d183ed07e2150402086011a322d2c19f853d085e06640259289014e55240b0827b01ee252c16e8134833307442d183ed07e201042a0800503324c24996812b03370b2c0a2419983a2346419f842f0a7a18045a5805106360c640cc894b05ba476c00f40418a82115c1b69353008206cc66f842f034e0694002801f0532086c07b82dd03360c6211bc1d1044608dc06f85cf08ae06cc20c8231865e48041184237853610b42c48d19067d08d611181d1046a08fc05b823706c61a8c20b923110f6068211fc52f033e012a11bc22303a202dc0968363247e21ec2f782b904b108d61658ffc84470744111863d21e6004c118c2cb07f1088e00990f305960a720fec069245107be96c85910a4107ae0a9832483cf1d3429341d99e66372c0ec8f9482d74e343ea90832a6628ea0a1c165004e57aa09ecfb109623b9209bc3351a710406030805f1da5034e0698683046e27fa06bd6f9148501be531899d020229c2032c0e501c60902024c0e5010e08c405340318212058402880e70062012c09181ed00de176c06b802703d604ec024926b231a04dca0b834125ee03f40fe8187068e01948ea80dd03f2432487e8632826f012c09181ed004e07ac09d81370446087416b91d10269035e0b5814301ad04de025812303da009c04c81e6806333146e08de3198604dc07380510212368c01880070c8a190c6f78df31be20b2c17a804b0246173413b809f28ba21ea09bc13d03de07ac070823f026e36b46eb8235004d08fe0708109026e368c6eb813f19fa03ec6f4423599fa03ea09ecd5501f6012c3bb918c826f0f14025800501ce08d409b805106160f14025832f21d2049209bc3c5046a08fc02883c500960cbc0028125246a480409b81eb063615f46e5813d1de508fe09285e700960014028835f06fd08d61e2804b1aaa03ea117d6772469087e69c83de841f0cbc900420d93d627644ed8fbd13c507de51389f1143e1c1451041f3870608d439741e98aa6291a0ebc4eb25fd073e1ac8a6c837b001411741b98146052e08e8119131500160a586e106520cc40dc81bd209606a4002901c8353068c6f9414b865206a40a5833109de06e20dec33109dd06e6194814903530b2c0d481b1a2b2173418441a9859606a4194811283530cc4194800483370e2409a418d8c4e18ac4f6418baa3e435c0c54189867a0cbc18b417f8536179c023415982b25b4490b82cb022505be0e794d882b35b440a4c1490596407404bc09720650526165904a8227412c819818d1be5043618c810d1fcd042e18d810a821b0c64085cfdd012e3f8207dc0fb0596042c322904a82170b2c7e940fb89ca05c416582b3209900c6249802384e2065200dc01b1bde410c0c6902e8037006c01182cb01f63794018903a81f70f1407d82628047006c0f9904c803704346c28def21e6405c7c0801b03ae3f3200dd0f31f02360c00996d1232a3c4c833801b0f464424002833d098204f48eb92631d7a38ac7a79271004617042d181890216441a086c8a3202d00161fa83f30b460012075c41b007a456497882cb03ee02ce86283be80e7171c82340598186542200cc0510e9a192400a8b97000e02aa009c05924c6004c02c803d01ca4bc40098019237e08ac03940a3870e283a039c1490329010e18d924f0631006602c8013007a006459180e500e6498c1ee92f103d2168c07e91a1008501ce009833d00b22c8c072803d068e0a6c1ee92f10b4e168c07e81fd08b2489ca7282e706de4a648bb807e8087489c1b7401980b2004c01e8067011a00640de817f067a2c8c14d834702f6038c00f805509224b1469c842d244e0b9c1ee85a700fe0924127872505a9006602c80131646039419e803d07ba4bc42d180fd244e2e1a009c0590026039c051804300a209942249263128e0f742d1812304a2441c1af90f307e646dc0398055099e006405980450636056418c40b380260164073804307ba4764862807e8157030ca09401382464144160816100b2168c1ee810d21e601bc93181eb0b5a4a040098051015606a40cd807f041e0d9430d81f901d60a12009c01302464a040cd864320a9004e091928100b23ee481e864120761734059927d002502ce81d8d6d01c201bc2ed805920a20a7c04c837a81470a6c939405980b2) (q (ReplayFast.packedGroup 6 0x169c0e8804b07a252cc18c831b0dee16d42d7829b003247cc17f80dd0c2e051a00cc31b06ce048c18c81f90d8a0e3412f85430082033200bc1d1009614bc0f740038006006400b81228033000c00b812502c2000c165852705960c1c033800500a200640e8831b06320f3c1978003027614bc05b80070502066407381d50b5a12541b58379199a0372033c003002e0aec089404799ae039a01ec3272c3500ee0e881251286076201cc1d11a2500660d08003002e074409281d929660f3c29780b705ed000e0b08002802b00e400c40038006014400a827304d2276a00ac0e3008e018c04081eb0006005c00a841d086a00ec7e9807f05ea00f4033807d1a6216f469c80f30f4101f621a80170006011c03180e30076005420e803d00ce3f4c17a808103d62ec403f90551a7e3ed469c84b1092a03cc03e4067972e39547da82951f7d00f600b81d100c6107403f8fd305ea014404081eb079e4dfc00184350dea0d841a48d392c120c2c182849501de03cc07a96230722589402e8099027a313201dc05103a2011c0318003002a0a6c15b834d0c720c5c1b083490e5200ec01e8f948077038c0288079021e00ec5318a211496265c77b89e48077014401d8b6b0faa1f6484487872ce2020c4cd403b82a2060c73540158596019c345800303a2011c031841b01ca0cfc29b95ad00a200ec44f8fd304e609a400a8b91172a07cc548406780060744165805100760d1431c8fd304e615fa031c013000a144a023c00303a2005c0238005065e01441658063123e456493180eb0166479ca42946f072d018e1978148808f004c02880e5002e074420e83cf26fe0cf414d83170006038c04080630a5e011c1b2806705ce2e1c36b85a880cf14f424880fd033a0192023c01703a210749bf83cf01ca0cf414d80e30102018c29783170006019c29e849101de03f403283370bee037c02384df011a06d48688db1061502360e885a90be238fc0b140478bda1f84b03804680cf0cf40e8836f05ce2e1c8ef85a880c70cf414d8317000e06640cb85ad10860b9c42b874c807b4824021400380a2000c01e80630342038c00b800300a200f40318259079e019c20d8161243e009c26f81b91e0a01f677286431e29019e12c838d0cc500f6071803d03a2004c0468005212e46dc03392630562058c2d44063810207ac0bd80a700060f3c20d803d002e0a6c1a1809300fa02bc03181d1000605ec053838d01360a6c00b803d08360f3c04081eb0686024c17c8435189a5364071879503a608947238f85095e0a52057c29b002e000c01e817b08360f3c053808103d60d0c0498161026a490403e805100ea0692049c33d0922099c9bd82e70d3221e203ec003079e0be40e8800302f6029c0b08093026a0e3404d923900fa0f3c1a1841b00a2005c21a8c4d01320b4c275899501ca038c15891af015e2e7407f8492815f13c42758151195205b4641409b827654fc06d852e8133038c04c409381c60584001841b002e01f404983cf03a208cc21a809b071a093c04c852f016e06642ec80cb015e04040f282950fee1ea405840cb83723b82058c479036e390a057c1b91dbd026e001841b002e024c0e883cf086a0be412a81f90a5e0266a6c8e53052a089203ec003079e0d0c14d80638bca037c880842d2425011e0e8831b0569000e0288002801301f40e0400383a2000c00b8009083a00ee00282cb097d000e0e88009010207ac0bd80a7010e0e3413f800300ba454a01cca611d2e00d68588a62803328845148a250e122632001c003058607440048017083a0cbc0028233086a00642d4831b050e1e5401a82112a3e1f8c83c822505d63d9201ac1d304de062c7b9401981ca0714001838d02f6002400b841d065e001421a8457067e082429e88f7003200d40dd874d0f2a07441858fd3050e09bc0c5901c806b4404165835a8033029c13f841d065e0744002921f21f603dc084940100323d447fe4019871a4e4a004c1d1002e00240098159000a144c19e801911f2019c34d91fb08ae0cfc29e84e3059e487c47b94811fce0af4001810a8033074400b816f007602340cf8013000a0144031810c802f088c00c83cf0162005c01a80df085a07440fe841505360f3c10b83d1007248045b4817b008100e60e8829b08b218045a581fd2c164b640738591240e0cf404c92c50136041c09f81411b3500d600c81d103fa005c2f781ee8033088c0588017008e179c2f583ed0bde05f42d4833f0a6e0d1c02585a308ae10b421a81d1076231340bf8019006a029436e812b0072091c86480e30212032c2758903172e09d474a40398a3e081c143830306ce47dc1138d2f03f205843ca81b909d6062c5cb8efc806b0ec43a6861709d613f4057401983a20cfc29b842d0b460d1c02583b102fe115ca6c8435006a069c052870d0e0e0c6418d8163050e09e401c914502c21e5446983330032062c1378fce834f32ac6208c8504e60bb201ac1d1067e14dc21685a3068e0ec40bf84570df604ac01a8273143d05fe18f8443063100d679682070df60d1c1d884350e9a05840bf82871a420c0c01a81b91db905fe37d817e831f0e8c84e8ed082ff29244fc8a1f045229720bec5ef083207ba023c22301620cfc22b8017041248fc47b804702fa05fc20c832f240e039a0bfc33f085e14dc29e81d10096) (ReplayFast.packedGroup 6 0x42427582711dc6046469b800d02e63e4c93f82af0cfa009c9bb80ee804f04240b0800d084e0cac17a81451339007608c824a8017014c81c805302460394071800b204600747f38e1f001a3c147dd8e67004e016c0478f770bc6010200ec05302460394071800d01161074028800b204604fc00e8f451fce1e5c759401d9fce04fc0068eb30116006c91e8181001a017c25881dd003a536490f90471c3e003402f84b103ba1fcc41887f10f06399c824808f0bbe0324329401d8fde442470f80731f75004e024800c80173f9c02981230066002c00e8f450056058402880e5002652e4013802909be299401d80c3100500ee2b68abd16ca0e0c21f826f0c4e143a009c0530246038c02881610056002c019800d01161074009803b021e009c12c8625137615b4a1c805914f100ee01484df15e62d04ad88b1a802718e400984e704762c1cad88aea80570074029812324c2014c09180e500a6002c091801b00561b7402882ee805700740218053001a10749bf85cd0682001c0198123003600ec025802b05ea1514195917e80870ceca36402b801a10742e681230102022c9bf853d01c651440cb80a7050603cc0159410803b002c019800d00a6048c00d808101164dfc20e803b009604eca9f87972246175429782990682001c0b080e5003a017410e83a90e9a0c0c02185350a7a0ab4032946900520a0c0dc8e7b24d63c0c784849f00062cd2021c03b00960bd410f401daa7e0a6429785d5054a35cc0c388ff045a18e40678cd90be20754009400b8066003402981230102022c00d937f083a00ec02586f5063e0d24190831b063209e40b0803d07220394005879722460a942ea852f128201746b981cd19b20bf46fe80f30086157c81c84f10359002e02981230076012c006841d26fe022c00d831f06420c6c18c8279006600f41c880e5064e1bd4040805506ce08acb58800b039a007407982fc80ab014c091800d083a022c00d831f06420c64019803d01ca0d248c280bc8067003402981230116006c20e90230dae487c02b805106320b0c17280330e4a038c0299023001a392411d85e300c206dc3d387f503ca12c415084691e0d00ce006808b00361b5c18c82df02c20b0c90f874d000e14bca6c80e30066471c724823b00c229d45838b0329a6015202bc053207101562f1829680a700ec165801b1bcd012e006815502a6029c65f403ba0960b2c01d4043a7fe000c1ef403b80f2048a009c07f00262da4907859d08a200bc07392b52d3e16bc015c00300ea26ca009c07f19fa0a44073400d802600ac00982cb001a412c0d4901c805f039c015c2cb0035003600680130596006c089400d80265b54006401d86560242006c2cb0019006e825803b003a038c07280130116006c7e98e2d011e00ac819805b08c63ff4013802f1f0e01060ef823923d100ae00e8013010e038c00d91451d820394716802b0076023c82d8417203a10ec24e87e7040500ee0718e70803b412c072801c805f17642f192771f0d00760258041003a106c197808102c2038c0998e7101d2016c231901d1c5a00bc21d808f0076010c105404b81c6010478c801d08360394825805f1ce2118c80e8e2d005e10ec04782950076082c08a80438b3e04ba020c01d083240ca00ec00d2da2007404b904a803b003480e8063099a03aa00dc01b0516006c0068f1920b639c481984b108c6022c0288fd3165a09cc619401b81ca38b400684171e323ff4071904b203a3f4c738802f0876023c00e801b1f0d007602b81770472031c2cd820107161f8a00dd21f01da4802006c01b01c6006c072801b008201a400692bb1ff9003600d8041001a48940af8b69053a0ce44d1400d8082004c0028055003601a42ed831300c61314912805102c20bec2728079010a010c0f182592096012c18081c902120a8c005800d085e085406c8e9b003a030c0ab404b8612014402080130626006c03485db00aa48940f18259000a0c5419c808500c61304262828d06fa10bc913800d1b2a16bc07b8847028a08344f44043815a01060098149003606c4009401b9be6412c0d1901d00361d6c1c2401b8346407400980051e32144c6c9811300aa0cf426484c123ae498c8378d391c5a3d5c879801b1f0e170c10980528077016c231828880730014009808b009607b40914019867a0cbc1a3401788722632008c99f014202e2007c1d1000616bc00b800f003200441e8852f2a7e00ec0e5803912c900ee091800304fa0d9c2da85af0b4e07440208d4300760304036824f05e5010618c8dd32422440c29f865e80330494107804a801f005c0e880030dee076418d831905c209f41718019001e070c0f5804103ce071c01e80d1055250a490082ba8083070c37b85b50b5e19d40a2814704a60da4141920104be531400f400f8032074400181d90dee16d42d791f30396010400781e7040a051c1b48afd05b5006600186f7003247cc02081e70cea42d200cd39915fa429200bc1d1000652cc18d8319002e00648f9804101ba19d40cd4041864e223a00cc017065e074400194b306320c6c1c680190086010416581c68083074400194b306320e3418d85b50b5e18cc06e82f12b2a095c0358675024a14bc8c4960680330e3400186f70b6a16bc32a865b0d5621bc06e82f104ae05140a38125069604da00bc0170006)))) (q (q (ReplayFast.packedGroup 6 0xd4014800d053601440b080310e9a062400a804706b2504c008899a808f0584536899d0e1229c2018c005001a011c0458039084e00c4084918d024606549c482710285011e01a8029004a18040238042806302dc002800d011600e40184047806a00a4012860116d609cc3ea818f210629c4a998a50808705844dc89831da200ee84e88b6806b010c191829b006a001c01d8195008e29bcad88a4e808f001c0ca827100860b2c01484fd1f85010e14d800d005200d401d80250c2205840c48a6109fa010c1838047062204d40518f18808f001c01a8041818606540208a648087001c0118fca8077001c0618161000a0d741b280f9014a06bc1368109003619341664035804a1844014802d800e00b4002800f032900b600380c3005a504c0b0899b095a030c0b08010805b12b40b0832706460c4409a814b1e3100a60b0802d0052001c0558994805300b40b08029132900ce16582f5004a1804026805102c21bdc24794ad1ede09f41bc84dd0e9a02dc1b3892b008d00b6016800d14aa296c197800706920ba2016c00d004a180414d802d0066295419789f9116e1f543eb9083211a4544341835d14924c0c52e403382c22652016c161132a0dd41ac80250c02295445b87d50fae4224846870322a2146433093b702ba44f405d810f141a50a45248003015226c40b389e2804b03ec0288161004a265450f803314aa00d452483490ade296c1ac80a902d2278c0168a0c806701440128a1f02c2265400e8195000e00a68058a5a804b00a41e28161004a1544019803b008602e44ce800f000e0652021c029078a00942a880330076010c5318193003a28040ca80b70096492c11e89eb03e209ac3dc404380520f140128551006600ec1a48007032a010c0618041009259c2020d1c1149500ee0288161131a289c510834909d628a439787090f1a289440c804f01f2198424984a8806700942a8805102c2003400c8033131a289c50e800706460d940ca8a29144a346c57d89db005a2812019c00d00320cf401285510a3200a4015803500761bd4029402b82c2264c02a899c804b05840068033005600640208993004a01560038323032a56c44cf4025808200ac0198161133a22844c48025133652b4001898300730c3c01c4025808205844ce800d0056006419e803300520f441e280510d8613f46738fbd0e9a12244c586f506f20092020c02b001a0cf40198029079e0f441ba80350dea09341a482430ade0104858803b00a7039405b844903f606548db8271012a092a01dc03506920034014837507a20f3c12682430ade00ec50a8ed702d209ac1a980c3217227aa020c00d00520dd41e883cf006a09341a482430ade006453681cf00e205a405b803b142500d601a8a53006a01040168a0b022e547414780c3000e2942020c8e513c100d62b78035008200b450b816925be001c061404182c206344f68a9d018a091201ac00d003200a41e780510c4e56c4a1c8195021e001c05b807726c605e43a6402b8066003401483cf07a20584020805306ea015401a8a650c4e56c4a1c88c1032a028c01589e4806b09341a4803514c10156020803300a615bc0a79671091613ac08c878d0f1e208c25d83e10016117c3e78d350c8a35ea029c029078a0a6c0b080b90916003c2758567032a001c05b899d124216ec67389891336492c1ae89871a16267a020c161132600cc025819500820464525404b829e001c05b807714a2292c2149671091615ac67a4041806601040219523009342243ea954e80870074532404186ea0d24975801d14c500ce0288a1d00a205844c6814f00520f1414d856f0082422440f913b227a276c502802d1442005c24584eb006647ac9c184bb10360cb4233882e805b05ec0068029079e0f4401d929901ca0384a8b802c808301440b0898d001a00a41e783d1078a0a6c40b886b008202dc0ca8d1b13b600cc5108043037e28a41268349144a5354513404381c203940288161131a00341e7810f022e545c502802d842e00b2019c05102c2263424584eb0066046425184930cc2049c51382c7013a0d745144041902e01440b0898d001a00a41e783d1078a01045108017091613ac01981bf0946124c5148661024e09341634041801a21640288161131a00a41e783d10076281408b81bf145209341a48a25058e138201dc29b2436116494c807b0d6a4d8a019c48b09d61292016c33d001a039422481fb038650ca015c0b72b3204b2014c1b308ad009e0b0899d142a5064528400f89d609c47dc8161001e00744c88477132500762b5801c801f058413884eb095a003401380e5001e46dc08491891dc604640b98f93084e0abc67e81271339003e13884eb004e03940b08357095a0e6400681651d2257ac09a8103001d009e0b084eb04e20d5c2568399001a009c09a88fd228a3a4408180292bd6003e15581731312267469083010692003c090402982c212b447e9145053613ac6998d37040e003400d808b0f420bd485580f30cfa151469c842d023e075a013c16109d609c4103800d1dc6046408e802702ca3a4400d808b020642ac0b9898b133a262433e82790e0e1c3415f402789d609c477181150236383c14d84351a6634dc103800d004e006c045808701c60bd485580ef1ca21514796867d011e111c0ba802d0ec607d43f5951e804f) (q (ReplayFast.packedGroup 5 0xa4001800106ea090c2b787d50fae4224403908d276e00d40158a45004e00466348010805700046c380d68053000c0008a5b147a00ecb7c4025916e000a00dd59b000500660b0800b1e0604d41fd81290079005600185710c4e4c0c843842b08ee220401a8820802310ac678400980a205840228351063e002409a8f18801f2c2c57b8b13069e2c12002c3270002058409c8007037a0c8c0788005026a003c1b8814d0be60c32007c01b00a2042418a81e0800b0c8c00d8349000e0c9c000889f01f60c442e68125013e08bc017400382c226540008051131a26442a78003032a001400780b90022266c0228365133e02d44ce401182c22654001819500a22634002827109fa05cc0158fca800b000c0ca805102c2263413880011322181c4ca854f001a1394002832f0596266c4cb848b02e60e8c0b8899d0fae024401688190b4a129c0a6898880070584003899d00a22634490800113224cec43b87df16d6358c6ba8983131602244c34001800200940288161131a000c308860b143e00445108017002a00141658a250e1213a4514836b140900560288161131a0d2451481bf143900460008051004a000c0038161131a0034197801906ca0d245128a2915f6281450e8253037e0fb435a9646800700040288011144a000c51380250c02003400a8029065e006450f94b509fa21c43c38043008e172c3f0867f06ee14540194047801a0cbc82b404380a2124c08486231d7100a600080510052287a01ac3e108c6002a014c00100a200445128a2109e205844c6856b002e000c51386ef029e00943008551296a122c43587d12112207c50e82c902b500560008051002228940b0898d05360034514874d29a606245104011800600040288a27004a180414d800506ba28a4008886b296a287a008c051000205844c6838321064b4450e4003800201445138161131a0a6c008800506ba28a450f866d13e200e44d48003143a52b400b81be8023000402882c6800300340088361006a00a4012860102c20054536899d09fa0dd4000820704e24ee400e8f6f0faa298c0019089065e00640218f9323563f1c0698301004d000601a8161004a18040148011001a0d8400a899d06ea29b427e8435032a02dc1b180310faa4224b388a63065e011c7dc8e0f00021dec407820b2276145c01389eb021e51bc1bb8342808f003401286010052004401a8361002a05844ce80310faa4224b388a63003202dc1b1929b065e09cc135804313d6326495f803701aa48fc311813106ed00c60b0899d074645941358a01006e27aa00ac16111423b440b9818f10ee065413587df116e262401b89868023) (ReplayFast.packedGroup 4 0x29c4037846f09a6407c5b58d0b0c4a003cacb89ea803700945318007000a0102009c01b004a004a00dc051004e004c37d874d06b2000c1ba8161001a0cf41978189020a00a412185310a66151c450802b0ade4bac4358169032a422484192e9142e175c8528a9c8027009c0018001002618840ca8007148a29c400a801a8027009c3ea87db2106213c011801f0042004c5378015149d0086006832f067a000c028874d14e204149744013804e420c00f80070025007e00180010bba291a009c195001a0cbc8419089004e000c00f801314a62ec49a1401f8c0e09c4013800306ea0034a99851708ee043c5af8dbc8027065413880c32106009c001801f0026294c57d8020803f000c312934314a5004e1c6800d065e0cf484480030d2e294ca918cdd25d222f408780bb0a7a12440e18013003e059401f80e68047000c00087d5211259c43ed87ab0fae1ebc841802702c2298c2b2819114c223240038571002a2beca918cdd261a4d0c9a280c3032a008c507810f022202ec345862513ca181cab0838d117a096c4d981ab03e2076c10c8185017d009e0018027000a00b453194132ce2030c84487d5006100b601380258002058401287d50fae422484696f90ac9009e0018027116e000c006832f0692009c31080310329009e006832f0692))) (q (ReplayFast.packedGroup 3 0x144000800702c2005c50d8a1d08ee0062007c00700a2002451280011436000c006832f069228745138d1708ee180c4ed80370c3e40ec27e8a1e800f000c00083750026001c022800f0036291c0f4839d0c061fe44dd80391405006e0078359000600040b580030ae2003c1ac8d0b002654741ba85530c06005497587f9009a27dc4f08a0b054e0652007c013000e0d94022800114e2291400a8a50800f004c001802500360074b3881952112001c3ea800f06aa280401c8b6b1371003e001801b003a0654003856b004a004c007835102d22852007c003003659c43c9888321121f5400e8195000e15ac012801302c2) (q (ReplayFast.packedGroup 2 0x289cac1886b2112201c0068a1d0ade11dc89e800b140a0f84008400d80a2001c0048013000b001c028800d065e03ec002860103ed002600380090002014450d800302c2003c5108017000a15ac51385530c0600641658a1f058e3c6437e813510d60d1440f84988033003c0038051002700245128a2109e2) (ReplayFast.packedGroup 1 0x100a2001c50d80031452005450e4003800201440038a1b000600244f880050692)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35803 : (runProg 6 (evenMask 217) (s35803,get4 s35803 0) p35803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 27] [12] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6635 := (m.poolC false [43, 53] [60] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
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
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h52 h56 h64 h72 h76 h78 h80 h88 h103 h104 h106 h116
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have good : Claims4 f s35803 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R (R Z7726 u28 28) u64 64),(R u1 Z4 1)⟩,⟨(R u93 Z1083 93),(R (R Z5125 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1820,(R Z5664 u103 103),Z1820,Z1820⟩,⟨Z2734,Z6950,Z2734,Z2734⟩⟩,⟨⟨(R u72 Z174 72),Z3884,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1293 93),Z5205,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u56 Z2042 56),(R (R Z5817 u103 103) u106 106),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2994,(R Z7203 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u12 Z474 12),Z4258,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1441,Z5335,Z1441,Z1441⟩,⟨(R u12 Z2261 12),(R Z6250 u28 28),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R Z3181 u64 64),(R (R Z7364 u52 52) u116 116),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z883,Z4726,Z883,Z883⟩,⟨(R u29 Z1568 29),Z5516,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R Z2457 u16 16),(R Z6652 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3384,(R (R Z7618 u52 52) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z35,Z3718,(R Z7769 u104 104),Z35⟩,⟨Z1138,(R (R Z5142 u14 14) u78 78),Z1138,Z1138⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5710 u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2785,(R Z7011 u104 104),Z2785,Z2785⟩⟩,⟨⟨Z257,(R (R Z4138 u14 14) u78 78),Z257,Z257⟩,⟨Z1342,Z5236,Z1342,Z1342⟩,⟨Z2156,(R Z5842 u106 106),Z2156,Z2156⟩,⟨Z3032,(R (R (R Z7242 u28 28) u52 52) u116 116),Z3032,Z3032⟩⟩,⟨⟨Z531,Z4336,Z531,Z531⟩,⟨(R u29 Z1470 29),Z5372,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2301 45),Z6414,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3235 u64 64),Z7492,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z930,(R (R Z5073 u14 14) u78 78),Z930,Z930⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5552 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),(R Z6756 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3498,(R Z7643 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R (R Z7802 u64 64) u104 104),(R u65 Z67 65)⟩,⟨Z1167,(R (R Z5160 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1945,(R Z5736 u106 106),Z1945,Z1945⟩,⟨(R u56 Z2844 56),(R (R Z7089 u52 52) u116 116),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z318,(R (R (R Z4160 u14 14) u78 78) u103 103),Z318,Z318⟩,⟨Z1359,Z5272,Z1359,Z1359⟩,⟨Z2217,Z6001,Z2217,Z2217⟩,⟨Z3051,(R (R (R Z7282 u52 52) u64 64) u116 116),Z3051,Z3051⟩⟩,⟨⟨(R u12 Z574 12),Z4422,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R u93 Z1491 93),Z5407,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3300,Z7534,Z3300,Z3300⟩⟩,⟨⟨Z971,(R (R Z5090 u14 14) u78 78),Z971,Z971⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5590 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,(R (R (R Z6823 u52 52) u88 88) u116 116),Z2522,Z2522⟩,⟨Z3566,(R (R (R Z7666 u64 64) u88 88) u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3862,(R Z7831 u64 64),(R u1 Z104 1)⟩,⟨Z1202,(R (R Z5180 u14 14) u78 78),Z1202,Z1202⟩,⟨Z1983,Z5774,Z1983,Z1983⟩,⟨Z2946,(R Z7137 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R Z4183 u14 14) u78 78),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1394,Z5302,Z1394,Z1394⟩,⟨Z2240,Z6118,Z2240,Z2240⟩,⟨Z3097,(R (R Z7335 u88 88) u104 104),Z3097,Z3097⟩⟩,⟨⟨Z750,(R Z4563 u106 106),Z750,Z750⟩,⟨(R u93 Z1527 93),Z5455,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2384 45),(R Z6566 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3326,(R (R Z7570 u88 88) u104 104),Z3326,Z3326⟩⟩,⟨⟨Z1018,(R (R (R Z5107 u14 14) u78 78) u103 103),Z1018,Z1018⟩,⟨Z1765,(R Z5631 u103 103),Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R Z6856 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3620,(R (R (R Z7699 u28 28) u52 52) u116 116),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R (R Z7735 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z1096,(R (R Z5129 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1827,Z5675,Z1827,Z1827⟩,⟨Z2754,(R Z6959 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z183,(R (R Z4123 u14 14) u78 78),Z183,Z183⟩,⟨Z1315,Z5210,Z1315,Z1315⟩,⟨Z2083,(R Z5823 u103 103),Z2083,Z2083⟩,⟨(R Z2998 u106 106),(R (R Z7221 u52 52) u116 116),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R Z4287 u106 106),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1448,Z5341,Z1448,Z1448⟩,⟨Z2274,Z6350,Z2274,Z2274⟩,⟨Z3197,(R Z7374 u104 104),Z3197,Z3197⟩⟩,⟨⟨Z907,(R (R Z5060 u14 14) u78 78),Z907,Z907⟩,⟨(R u93 Z1582 93),Z5526,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z6660 u52 52) u116 116),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3439,(R Z7626 u64 64),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R (R Z7776 u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R Z1143 u88 88),(R (R Z5147 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1871,Z5720,Z1871,Z1871⟩,⟨(R u56 Z2796 56),(R Z7021 u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4143 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1346,Z5242,Z1346,Z1346⟩,⟨Z2160,(R Z5851 u106 106),Z2160,Z2160⟩,⟨Z3037,(R (R Z7251 u52 52) u116 116),Z3037,Z3037⟩⟩,⟨⟨Z555,Z4364,Z555,Z555⟩,⟨(R u29 Z1474 29),Z5388,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2312 45),(R Z6448 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3246,(R Z7503 u88 88),Z3246,Z3246⟩⟩,⟨⟨Z934,(R (R Z5077 u14 14) u78 78),Z934,Z934⟩,⟨Z1639,Z5558,Z1639,Z1639⟩,⟨(R u113 Z2509 113),(R Z6768 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3506,(R Z7648 u88 88),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R (R (R Z7806 u52 52) u104 104) u116 116),(R u65 Z71 65)⟩,⟨Z1187,(R (R (R (R Z5165 u14 14) u78 78) u103 103) u106 106),Z1187,Z1187⟩,⟨Z1957,Z5745,Z1957,Z1957⟩,⟨(R (R u56 (R Z2862 u52 52) 56) u64 64),Z7103,(R (R u56 (R Z2862 u52 52) 56) u64 64),(R (R u56 (R Z2862 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4165 u14 14) u78 78),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1380,Z5280,Z1380,Z1380⟩,⟨Z2223,Z6046,Z2223,Z2223⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7309 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R (R u12 Z589 12) u28 28),Z4458,(R (R u12 Z589 12) u28 28),(R (R u12 Z589 12) u28 28)⟩,⟨(R u93 Z1495 93),Z5422,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),(R Z6524 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3309,Z7547,Z3309,Z3309⟩⟩,⟨⟨Z984,(R (R (R Z5094 u14 14) u78 78) u103 103),Z984,Z984⟩,⟨Z1735,Z5603,Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R Z6832 u28 28),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3575,(R Z7671 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3868,(R (R (R Z7836 u52 52) u64 64) u116 116),(R u65 Z118 65)⟩,⟨(R u56 Z1208 56),(R (R Z5185 u14 14) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1996,(R (R Z5789 u103 103) u106 106),Z1996,Z1996⟩,⟨Z2962,(R Z7148 u104 104),Z2962,Z2962⟩⟩,⟨⟨Z406,(R (R Z4188 u14 14) u78 78),Z406,Z406⟩,⟨Z1401,Z5311,Z1401,Z1401⟩,⟨Z2245,(R (R Z6146 u52 52) u116 116),Z2245,Z2245⟩,⟨(R Z3103 u116 116),(R Z7341 u88 88),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u80 Z758 80),Z4616,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1533 93),Z5464,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2394 45),(R (R Z6580 u52 52) u116 116),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3333,(R Z7576 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R (R Z1037 u88 88) u116 116),(R (R Z5112 u14 14) u78 78),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨Z1789,Z5641,Z1789,Z1789⟩,⟨(R u113 Z2614 113),(R (R Z6863 u52 52) u116 116),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3639,(R (R Z7707 u28 28) u104 104),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R (R Z7748 u52 52) u116 116),(R u65 Z25 65)⟩,⟨Z1111,(R (R Z5133 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1836,(R Z5686 u103 103),Z1836,Z1836⟩,⟨Z2777,(R (R Z6981 u64 64) u88 88),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4128 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1328 u28 28),Z5224,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u109 Z2122 109),(R Z5829 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3009,(R Z7231 u88 88),Z3009,Z3009⟩⟩,⟨⟨(R u12 Z513 12),Z4310,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1457,Z5358,Z1457,Z1457⟩,⟨(R (R Z2291 u76 76) u106 106),Z6362,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨Z3206,(R Z7382 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z922,(R (R Z5064 u14 14) u78 78),Z922,Z922⟩,⟨(R u93 Z1592 93),Z5536,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2473,(R (R Z6668 u52 52) u116 116),Z2473,Z2473⟩,⟨Z3464,(R (R (R Z7635 u28 28) u88 88) u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3737,(R (R Z7785 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R Z1147 u88 88),(R (R Z5151 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z5725 u103 103) u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2831,Z7039,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z277 72),(R (R Z4148 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1350,Z5249,Z1350,Z1350⟩,⟨Z2198,Z5861,Z2198,Z2198⟩,⟨Z3043,(R Z7265 u104 104),Z3043,Z3043⟩⟩,⟨⟨(R Z559 u76 76),Z4374,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1483 29),(R Z5394 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2316 109),(R (R Z6464 u88 88) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3260,(R (R Z7511 u64 64) u88 88),Z3260,Z3260⟩⟩,⟨⟨Z957,(R (R (R Z5081 u14 14) u78 78) u106 106),Z957,Z957⟩,⟨(R u80 Z1651 80),(R Z5565 u103 103),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2513 113),(R Z6795 u28 28),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3531,(R (R (R Z7654 u52 52) u88 88) u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3830,(R (R Z7816 u64 64) u104 104),(R u1 Z90 1)⟩,⟨Z1193,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1193,Z1193⟩,⟨Z1969,(R (R Z5761 u103 103) u106 106),Z1969,Z1969⟩,⟨(R (R u56 (R Z2866 u52 52) 56) u64 64),(R Z7111 u88 88),(R (R u56 (R Z2866 u52 52) 56) u64 64),(R (R u56 (R Z2866 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u72 Z329 72),(R (R Z4169 u14 14) u78 78),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R Z1384 u28 28),(R Z5286 u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2230,(R Z6056 u88 88),Z2230,Z2230⟩,⟨Z3081,Z7318,Z3081,Z3081⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4487 u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1499 93),Z5432,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2335 45),(R (R Z6532 u28 28) u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3314 u120 120),(R (R Z7553 u52 52) u116 116),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z989,(R (R Z5099 u14 14) u78 78),Z989,Z989⟩,⟨Z1751,Z5615,Z1751,Z1751⟩,⟨(R u113 Z2556 113),(R (R Z6838 u28 28) u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3593,(R (R (R Z7675 u52 52) u88 88) u116 116),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3876,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u56 Z1216 56),(R (R Z5192 u14 14) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2003,(R Z5794 u103 103),Z2003,Z2003⟩,⟨Z2973,(R (R (R Z7162 u52 52) u64 64) u116 116),Z2973,Z2973⟩⟩,⟨⟨(R u65 Z446 65),Z4198,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5320 u106 106),Z1406,Z1406⟩,⟨(R u12 Z2252 12),(R Z6189 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7346 u28 28),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4651 u106 106),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u29 Z1554 29),Z5478,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z6608 u52 52) u104 104) u116 116),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3351,(R (R Z7587 u28 28) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z1042,(R (R Z5116 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1801,Z5652,Z1801,Z1801⟩,⟨(R Z2626 u116 116),(R (R Z6870 u52 52) u116 116),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3645,(R Z7714 u28 28),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3708,(R (R Z7755 u52 52) u116 116),(R u65 Z30 65)⟩,⟨Z1119,(R (R Z5138 u14 14) u78 78),Z1119,Z1119⟩,⟨Z1853,Z5693,Z1853,Z1853⟩,⟨(R Z2781 u120 120),(R (R Z6995 u52 52) u116 116),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4133 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1335,Z5229,Z1335,Z1335⟩,⟨Z2146,(R Z5837 u103 103),Z2146,Z2146⟩,⟨Z3028,(R Z7236 u88 88),Z3028,Z3028⟩⟩,⟨⟨(R u12 Z519 12),Z4326,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R Z1464 u76 76),(R Z5365 u103 103),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2297 45),Z6386,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3211,(R (R (R Z7387 u52 52) u64 64) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z926,(R (R Z5068 u14 14) u78 78),Z926,Z926⟩,⟨Z1606,(R Z5544 u106 106),Z1606,Z1606⟩,⟨(R Z2482 u104 104),(R Z6719 u88 88),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3489,(R (R Z7639 u28 28) u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R (R (R Z7797 u52 52) u104 104) u116 116),(R u65 Z63 65)⟩,⟨Z1154,(R (R Z5156 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1936,(R Z5731 u103 103),Z1936,Z1936⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7060 u104 104),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4155 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1355,Z5257,Z1355,Z1355⟩,⟨Z2210,(R Z5950 u64 64),Z2210,Z2210⟩,⟨Z3047,Z7275,Z3047,Z3047⟩⟩,⟨⟨(R Z563 u76 76),(R Z4392 u103 103),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1487 93),(R Z5400 u106 106),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2320 109),(R (R (R Z6470 u52 52) u88 88) u116 116),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3293,(R (R Z7521 u28 28) u64 64),Z3293,Z3293⟩⟩,⟨⟨Z967,(R (R Z5086 u14 14) u78 78),Z967,Z967⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5580,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z6815,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3542,(R (R Z7660 u88 88) u104 104),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R (R Z7821 u52 52) u116 116),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),(R (R (R Z5175 u14 14) u78 78) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1974 u104 104),(R Z5768 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u113 Z2928 113),(R (R Z7117 u64 64) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z340,(R (R Z4178 u14 14) u78 78),Z340,Z340⟩,⟨Z1390,(R Z5296 u106 106),Z1390,Z1390⟩,⟨Z2236,(R (R Z6080 u52 52) u116 116),Z2236,Z2236⟩,⟨Z3088,(R Z7331 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R Z745 u16 16),Z4546,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1504 29),Z5441,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2363 109),(R (R Z6546 u52 52) u116 116),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3319,(R Z7560 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z1001,(R (R Z5103 u14 14) u78 78),Z1001,Z1001⟩,⟨(R Z1760 u106 106),(R Z5626 u103 103),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2575,(R Z6847 u64 64),Z2575,Z2575⟩,⟨Z3616,(R (R Z7686 u64 64) u88 88),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨(R u93 Z1281 93),Z5197,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,(R Z5800 u106 106),Z2035,Z2035⟩,⟨Z2985,(R Z7180 u104 104),Z2985,Z2985⟩⟩,⟨⟨Z459,Z4242,Z459,Z459⟩,⟨Z1410,Z5329,Z1410,Z1410⟩,⟨Z2256,(R (R Z6212 u52 52) u116 116),Z2256,Z2256⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7352 u28 28) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4664 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1564 29),Z5496,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2421 109),(R (R Z6632 u52 52) u116 116),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3372,(R Z7608 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u93 Z1070 93),(R (R (R Z5120 u14 14) u78 78) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1815,Z5657,Z1815,Z1815⟩,⟨(R u113 Z2719 113),(R Z6921 u28 28),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3652,(R (R (R Z7720 u28 28) u52 52) u116 116),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3675,(R (R Z7729 u28 28) u64 64),(R u1 Z18 1)⟩,⟨(R u93 Z1088 93),(R (R Z5126 u14 14) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1822,Z5667,Z1822,Z1822⟩,⟨(R u56 Z2748 56),Z6952,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z177,Z3885,Z177,Z177⟩,⟨(R u93 Z1299 93),Z5207,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u56 Z2044 56),(R (R Z5820 u103 103) u106 106),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R Z2995 u106 106),Z7206,(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨(R u12 Z475 12),Z4262,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1443,Z5337,Z1443,Z1443⟩,⟨(R u12 Z2262 12),(R Z6251 u28 28),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R Z3182 u64 64),(R Z7370 u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z894,(R (R Z5057 u14 14) u78 78),Z894,Z894⟩,⟨(R u29 Z1569 29),Z5521,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6654 u52 52) u116 116),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3385,(R (R Z7620 u52 52) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3719,(R (R (R Z7770 u52 52) u104 104) u116 116),(R u1 Z36 1)⟩,⟨Z1139,(R (R Z5143 u14 14) u78 78),Z1139,Z1139⟩,⟨(R Z1868 u116 116),Z5712,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R Z2786 u120 120),(R (R Z7015 u64 64) u104 104),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z266,(R (R Z4140 u14 14) u78 78),Z266,Z266⟩,⟨Z1343,(R Z5239 u103 103),Z1343,Z1343⟩,⟨Z2157,(R Z5844 u106 106),Z2157,Z2157⟩,⟨Z3033,(R Z7243 u28 28),Z3033,Z3033⟩⟩,⟨⟨Z550,(R Z4340 u103 103),Z550,Z550⟩,⟨(R u29 Z1471 29),(R Z5375 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2302 45),(R (R Z6426 u52 52) u116 116),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3237,(R (R Z7495 u52 52) u116 116),Z3237,Z3237⟩⟩,⟨⟨Z931,(R (R Z5074 u14 14) u78 78),Z931,Z931⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5554,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6758 u52 52) u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3500,(R (R Z7644 u88 88) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R (R (R Z7803 u52 52) u104 104) u116 116),(R u65 Z68 65)⟩,⟨Z1170,(R (R Z5162 u14 14) u78 78),Z1170,Z1170⟩,⟨Z1946,(R Z5737 u106 106),Z1946,Z1946⟩,⟨(R u56 Z2850 56),(R Z7095 u88 88),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z319,(R (R (R Z4162 u14 14) u78 78) u106 106),Z319,Z319⟩,⟨Z1360,Z5276,Z1360,Z1360⟩,⟨Z2219,(R (R Z6006 u52 52) u116 116),Z2219,Z2219⟩,⟨Z3052,(R Z7286 u64 64),Z3052,Z3052⟩⟩,⟨⟨(R u12 Z580 12),Z4426,(R u12 Z580 12),(R u12 Z580 12)⟩,⟨(R u93 Z1492 93),Z5409,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),(R (R (R Z6510 u28 28) u52 52) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3302,Z7537,Z3302,Z3302⟩⟩,⟨⟨Z979,(R (R Z5091 u14 14) u78 78),Z979,Z979⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5593,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),(R Z6826 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3570,(R (R (R Z7667 u52 52) u88 88) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3863,(R Z7832 u64 64),(R u65 Z115 65)⟩,⟨Z1203,(R (R Z5181 u14 14) u78 78),Z1203,Z1203⟩,⟨Z1984,Z5780,Z1984,Z1984⟩,⟨Z2953,Z7138,Z2953,Z2953⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z4184 u14 14) u78 78),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1395,Z5304,Z1395,Z1395⟩,⟨Z2241,(R Z6122 u88 88),Z2241,Z2241⟩,⟨(R Z3099 u116 116),(R Z7336 u88 88),(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R u80 Z755 80),Z4586,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1528 93),(R Z5456 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2385 45),(R Z6567 u64 64),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3327,(R Z7571 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z1023,(R (R (R Z5108 u14 14) u78 78) u106 106),Z1023,Z1023⟩,⟨Z1770,(R Z5633 u106 106),Z1770,Z1770⟩,⟨(R u49 Z2591 49),(R (R (R Z6857 u52 52) u104 104) u116 116),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3632,(R (R Z7704 u28 28) u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R Z7740 u64 64),(R u65 Z22 65)⟩,⟨Z1106,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1106,Z1106⟩,⟨Z1829,Z5679,Z1829,Z1829⟩,⟨Z2768,(R Z6973 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z4124 u14 14) u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1316,Z5211,Z1316,Z1316⟩,⟨(R u45 Z2084 45),(R Z5825 u103 103),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,(R (R Z7227 u28 28) u88 88),Z2999,Z2999⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4294,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1450,Z5350,Z1450,Z1450⟩,⟨Z2276,(R Z6356 u88 88),Z2276,Z2276⟩,⟨Z3198,(R Z7375 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z908,(R (R Z5061 u14 14) u78 78),Z908,Z908⟩,⟨(R u93 Z1583 93),Z5527,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2467,(R (R Z6662 u52 52) u116 116),Z2467,Z2467⟩,⟨Z3460,(R Z7629 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z7778,(R u1 Z40 1)⟩,⟨(R Z1144 u88 88),(R (R Z5148 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u45 Z1873 45),Z5722,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u56 Z2797 56),(R (R Z7022 u52 52) u116 116),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),(R (R Z4144 u14 14) u78 78),(R (R Z271 u8 8) u14 14),(R (R Z271 u8 8) u14 14)⟩,⟨Z1347,Z5244,Z1347,Z1347⟩,⟨Z2162,(R Z5852 u106 106),Z2162,Z2162⟩,⟨Z3038,Z7253,Z3038,Z3038⟩⟩,⟨⟨Z556,Z4366,Z556,Z556⟩,⟨(R u29 Z1475 29),(R (R Z5390 u103 103) u106 106),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2313 109),(R Z6454 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3254,(R Z7505 u88 88),Z3254,Z3254⟩⟩,⟨⟨Z936,(R (R Z5078 u14 14) u78 78),Z936,Z936⟩,⟨(R u80 Z1642 80),(R Z5560 u103 103),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2510 113),(R Z6771 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3512,(R (R Z7651 u64 64) u88 88),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z87,Z3826,(R (R (R (R Z7807 u52 52) u64 64) u104 104) u116 116),Z87⟩,⟨Z1190,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1190,Z1190⟩,⟨Z1960,Z5751,Z1960,Z1960⟩,⟨(R u56 (R Z2863 u52 52) 56),(R Z7106 u64 64),(R u56 (R Z2863 u52 52) 56),(R u56 (R Z2863 u52 52) 56)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4166 u14 14) u78 78),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1381 u28 28),Z5283,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2224,Z6048,Z2224,Z2224⟩,⟨(R (R (R Z3077 u28 28) u52 52) u64 64),Z7311,(R (R (R Z3077 u28 28) u52 52) u64 64),(R (R (R Z3077 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u28 28),Z4462,(R (R (R u12 Z590 12) u16 16) u28 28),(R (R (R u12 Z590 12) u16 16) u28 28)⟩,⟨(R u93 Z1496 93),(R Z5423 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R Z6526 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3311 u120 120),Z7550,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z985,(R (R (R Z5095 u14 14) u78 78) u106 106),Z985,Z985⟩,⟨Z1736,Z5605,Z1736,Z1736⟩,⟨(R u113 Z2553 113),(R (R (R Z6833 u28 28) u52 52) u116 116),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3578,(R (R Z7672 u64 64) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R (R Z7837 u52 52) u116 116),(R u65 Z125 65)⟩,⟨(R u56 Z1210 56),(R (R Z5186 u14 14) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1998,(R Z5790 u103 103),Z1998,Z1998⟩,⟨Z2964,(R (R Z7152 u52 52) u116 116),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z434 65),Z4190,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,Z5313,Z1402,Z1402⟩,⟨(R u12 Z2246 12),(R (R Z6148 u52 52) u116 116),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R Z3104 u116 116),(R (R Z7342 u64 64) u88 88),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z776,(R Z4627 u103 103),Z776,Z776⟩,⟨(R u93 Z1535 93),(R Z5466 u106 106),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),(R Z6599 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3335,(R (R Z7577 u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R (R Z5113 u14 14) u78 78),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1791,Z5644,Z1791,Z1791⟩,⟨(R u113 Z2615 113),Z6864,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3641,(R (R Z7708 u28 28) u104 104),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3692,Z7749,(R u65 Z26 65)⟩,⟨Z1114,(R (R Z5135 u14 14) u78 78),Z1114,Z1114⟩,⟨(R Z1839 u52 52),(R Z5687 u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2778,(R (R (R Z6986 u28 28) u52 52) u116 116),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4130 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1329 u28 28),Z5226,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u109 Z2128 109),(R Z5830 u103 103),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3018,(R (R (R Z7232 u52 52) u88 88) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z515 12),Z4314,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R Z1460 u76 76),Z5361,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R (R Z2292 u76 76) u106 106),(R (R Z6378 u52 52) u116 116),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨Z3207,(R (R Z7383 u52 52) u116 116),Z3207,Z3207⟩⟩,⟨⟨Z923,(R (R (R Z5065 u14 14) u78 78) u103 103),Z923,Z923⟩,⟨(R u93 Z1593 93),Z5537,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u80 Z2474 80),(R (R (R Z6670 u52 52) u64 64) u116 116),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3465,(R (R Z7636 u28 28) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3738,(R (R (R Z7786 u52 52) u64 64) u116 116),(R u1 Z44 1)⟩,⟨Z1148,(R (R Z5152 u14 14) u78 78),Z1148,Z1148⟩,⟨(R Z1920 u103 103),(R Z5726 u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z7042 u28 28),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z285 72),(R (R Z4151 u14 14) u78 78),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1351,(R Z5250 u103 103),Z1351,Z1351⟩,⟨Z2199,Z5866,Z2199,Z2199⟩,⟨Z3044,(R (R (R Z7266 u52 52) u104 104) u116 116),Z3044,Z3044⟩⟩,⟨⟨(R Z560 u76 76),Z4378,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1484 93),(R Z5396 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2317 109),(R Z6466 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3261,(R (R (R Z7516 u28 28) u52 52) u116 116),Z3261,Z3261⟩⟩,⟨⟨Z959,(R (R Z5082 u14 14) u78 78),Z959,Z959⟩,⟨(R Z1654 u88 88),(R Z5570 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2514 113),(R (R Z6800 u52 52) u116 116),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3536,(R Z7655 u88 88),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R (R Z7818 u52 52) u116 116),(R u1 Z91 1)⟩,⟨Z1194,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1194,Z1194⟩,⟨(R Z1971 u104 104),(R Z5762 u103 103),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u49 Z2895 49),(R (R (R Z7112 u52 52) u88 88) u116 116),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u72 Z331 72),(R (R Z4170 u14 14) u78 78),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1385 u28 28),(R Z5289 u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2232,Z6066,Z2232,Z2232⟩,⟨Z3082,(R Z7320 u88 88),Z3082,Z3082⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4520,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1500,(R Z5435 u103 103),Z1500,Z1500⟩,⟨(R u45 Z2337 45),Z6533,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3315 u120 120),(R (R Z7554 u52 52) u116 116),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z990,(R (R Z5100 u14 14) u78 78),Z990,Z990⟩,⟨Z1754,(R Z5617 u103 103),Z1754,Z1754⟩,⟨(R u113 Z2557 113),Z6839,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3613,(R (R (R (R Z7677 u52 52) u64 64) u88 88) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3877,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 Z1219 56),Z5193,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2031,(R Z5795 u103 103),Z2031,Z2031⟩,⟨Z2976,(R Z7169 u64 64),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z5321,Z1407,Z1407⟩,⟨Z2253,(R Z6190 u28 28),Z2253,Z2253⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R (R Z7347 u28 28) u52 52) u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z4652 u106 106),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u29 Z1555 29),Z5479,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2409 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3352,(R (R Z7591 u52 52) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z5117 u14 14) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1812 u103 103),Z5654,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2708 113),(R (R (R Z6873 u52 52) u64 64) u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3647,(R Z7716 u28 28),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3710,(R (R Z7757 u52 52) u116 116),(R u65 Z31 65)⟩,⟨Z1127,(R (R Z5139 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1859,Z5699,Z1859,Z1859⟩,⟨(R Z2782 u120 120),Z7004,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4134 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1336,Z5230,Z1336,Z1336⟩,⟨Z2150,(R Z5838 u106 106),Z2150,Z2150⟩,⟨Z3029,(R (R Z7237 u64 64) u88 88),Z3029,Z3029⟩⟩,⟨⟨(R u12 Z521 12),Z4328,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1465 u76 76),Z5367,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2298 45),(R Z6400 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3232 u64 64),(R Z7391 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z927,(R (R Z5070 u14 14) u78 78),Z927,Z927⟩,⟨(R (R Z1627 u16 16) u28 28),Z5548,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u49 Z2490 49),Z6750,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3491,(R (R Z7640 u28 28) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R Z7798 u104 104),(R u65 Z64 65)⟩,⟨Z1155,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1155,Z1155⟩,⟨Z1937,(R Z5732 u106 106),Z1937,Z1937⟩,⟨(R (R Z2838 u103 103) u120 120),Z7082,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z300,(R (R Z4156 u14 14) u78 78),Z300,Z300⟩,⟨Z1356,(R Z5261 u106 106),Z1356,Z1356⟩,⟨Z2211,Z5989,Z2211,Z2211⟩,⟨Z3048,(R Z7277 u64 64),Z3048,Z3048⟩⟩,⟨⟨Z564,(R Z4395 u106 106),Z564,Z564⟩,⟨(R u93 Z1488 93),(R Z5401 u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2321 109),(R (R (R Z6472 u52 52) u88 88) u116 116),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3294,(R (R Z7525 u52 52) u116 116),Z3294,Z3294⟩⟩,⟨⟨Z968,(R (R Z5087 u14 14) u78 78),Z968,Z968⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5585,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),(R (R Z6818 u28 28) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3543,(R (R (R (R Z7661 u52 52) u88 88) u104 104) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R (R (R Z7822 u52 52) u64 64) u116 116),(R u1 Z101 1)⟩,⟨(R Z1198 u88 88),(R (R (R Z5176 u14 14) u78 78) u106 106),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,(R Z5769 u106 106),Z1975,Z1975⟩,⟨(R u113 Z2933 113),(R Z7124 u28 28),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z343,(R (R Z4179 u14 14) u78 78),Z343,Z343⟩,⟨Z1391,(R Z5297 u106 106),Z1391,Z1391⟩,⟨Z2237,Z6084,Z2237,Z2237⟩,⟨Z3090,(R (R Z7332 u28 28) u88 88),Z3090,Z3090⟩⟩,⟨⟨(R Z746 u16 16),Z4556,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1505 29),Z5445,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R Z6548 u52 52) u116 116),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨Z3320,(R Z7563 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R (R Z1011 u28 28) u52 52),(R (R Z5104 u14 14) u78 78),(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨Z1761,(R Z5627 u103 103),Z1761,Z1761⟩,⟨(R u49 Z2587 49),(R Z6848 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3617,(R (R Z7687 u64 64) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3881,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u93 Z1286 93),(R Z5200 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u56 Z2036 56),Z5804,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2987,(R (R Z7182 u52 52) u116 116),Z2987,Z2987⟩⟩,⟨⟨(R u12 Z462 12),Z4250,(R u12 Z462 12),(R u12 Z462 12)⟩,⟨Z1411,Z5330,Z1411,Z1411⟩,⟨(R u12 Z2257 12),(R Z6230 u64 64),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3158,(R (R Z7356 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4666 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1565 29),Z5501,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2424 109),Z6635,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3373,(R (R Z7611 u64 64) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u93 Z1076 93),(R (R Z5121 u14 14) u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1817 u103 103),Z5658,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z6926 u52 52) u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3656,(R (R (R Z7721 u28 28) u52 52) u116 116),Z3656,Z3656⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3677,(R (R Z7731 u28 28) u64 64),(R u65 Z19 65)⟩,⟨Z1091,(R (R Z5127 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1823,(R Z5672 u103 103),Z1823,Z1823⟩,⟨(R u56 Z2749 56),(R (R Z6953 u52 52) u116 116),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R u72 Z179 72),Z3886,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1304,Z5208,Z1304,Z1304⟩,⟨(R u56 Z2047 56),(R (R Z5821 u103 103) u106 106),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R Z2996 u106 106),(R (R Z7209 u52 52) u116 116),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4266,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1444,Z5338,Z1444,Z1444⟩,⟨Z2263,(R (R Z6270 u52 52) u116 116),Z2263,Z2263⟩,⟨Z3183,(R (R (R Z7371 u52 52) u104 104) u116 116),Z3183,Z3183⟩⟩,⟨⟨Z895,(R (R Z5058 u14 14) u78 78),Z895,Z895⟩,⟨(R u93 Z1580 93),Z5523,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6656 u52 52) u116 116),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3432,(R (R Z7621 u52 52) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7774 u104 104),(R u1 Z37 1)⟩,⟨Z1140,(R (R Z5145 u14 14) u78 78),Z1140,Z1140⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5717 u103 103),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2787,(R (R Z7016 u52 52) u116 116),Z2787,Z2787⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z4141 u14 14) u78 78),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1344,(R Z5240 u106 106),Z1344,Z1344⟩,⟨Z2158,(R Z5845 u106 106),Z2158,Z2158⟩,⟨Z3034,(R Z7244 u28 28),Z3034,Z3034⟩⟩,⟨⟨Z551,Z4358,Z551,Z551⟩,⟨(R u29 Z1472 29),Z5377,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2304 45),(R (R Z6428 u52 52) u116 116),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3242,Z7498,Z3242,Z3242⟩⟩,⟨⟨Z932,(R (R Z5075 u14 14) u78 78),Z932,Z932⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5556,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6763 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3501,(R Z7645 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R (R (R Z7804 u52 52) u104 104) u116 116),(R u65 Z69 65)⟩,⟨Z1172,(R (R Z5163 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1948,Z5740,Z1948,Z1948⟩,⟨(R u56 Z2856 56),(R Z7099 u104 104),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z320,(R (R (R Z4163 u14 14) u78 78) u106 106),Z320,Z320⟩,⟨Z1375,(R Z5277 u103 103),Z1375,Z1375⟩,⟨Z2220,(R (R Z6008 u52 52) u116 116),Z2220,Z2220⟩,⟨Z3055,(R Z7291 u64 64),Z3055,Z3055⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4442 u106 106),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5410,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),(R (R (R Z6512 u28 28) u52 52) u116 116),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3303,(R (R (R Z7540 u52 52) u104 104) u116 116),Z3303,Z3303⟩⟩,⟨⟨Z980,(R (R Z5092 u14 14) u78 78),Z980,Z980⟩,⟨Z1712,(R Z5600 u103 103),Z1712,Z1712⟩,⟨(R u49 Z2530 49),(R (R Z6828 u64 64) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3572,(R Z7668 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3864,(R (R Z7833 u52 52) u116 116),(R u65 Z116 65)⟩,⟨(R u56 Z1205 56),(R (R Z5182 u14 14) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1987,Z5782,Z1987,Z1987⟩,⟨Z2958,(R Z7145 u104 104),Z2958,Z2958⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z4186 u14 14) u78 78),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1396,Z5306,Z1396,Z1396⟩,⟨Z2242,Z6130,Z2242,Z2242⟩,⟨(R Z3100 u116 116),(R (R (R Z7337 u52 52) u88 88) u116 116),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4590 u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1530 93),Z5458,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2386 45),Z6573,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3328,(R (R (R Z7572 u52 52) u88 88) u116 116),Z3328,Z3328⟩⟩,⟨⟨Z1029,(R (R Z5109 u14 14) u78 78),Z1029,Z1029⟩,⟨Z1787,(R Z5636 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2612 113),(R Z6858 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,(R (R Z7705 u28 28) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R (R (R Z7742 u52 52) u104 104) u116 116),(R u65 Z23 65)⟩,⟨Z1107,(R (R (R Z5131 u14 14) u78 78) u106 106),Z1107,Z1107⟩,⟨Z1831,(R (R Z5680 u103 103) u106 106),Z1831,Z1831⟩,⟨Z2769,(R (R Z6974 u88 88) u104 104),Z2769,Z2769⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4126 u14 14) u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1324,Z5216,Z1324,Z1324⟩,⟨(R u45 Z2096 45),(R Z5826 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3005,(R Z7229 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4302,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1452,Z5352,Z1452,Z1452⟩,⟨Z2285,(R Z6358 u28 28),Z2285,Z2285⟩,⟨Z3199,(R (R Z7376 u64 64) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z920,(R (R Z5062 u14 14) u78 78),Z920,Z920⟩,⟨(R u93 Z1590 93),Z5531,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u80 Z2468 80),(R (R Z6664 u52 52) u116 116),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3462,(R (R Z7633 u28 28) u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7781 u64 64),(R u1 Z41 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z5149 u14 14) u78 78) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),Z5723,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2807,(R (R (R Z7026 u52 52) u64 64) u116 116),Z2807,Z2807⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R Z4146 u14 14) u78 78),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1348,Z5245,Z1348,Z1348⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨Z3041,(R Z7256 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z557,Z4368,Z557,Z557⟩,⟨(R u29 Z1476 29),(R Z5391 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),(R Z6458 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3258,(R (R (R Z7506 u52 52) u88 88) u116 116),Z3258,Z3258⟩⟩,⟨⟨Z941,(R (R Z5079 u14 14) u78 78),Z941,Z941⟩,⟨(R u80 Z1644 80),(R Z5561 u103 103),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2511 113),(R (R Z6773 u52 52) u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3527,(R (R Z7652 u88 88) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z88,Z3827,(R (R Z7811 u64 64) u104 104),Z88⟩,⟨Z1191,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1191,Z1191⟩,⟨Z1967,(R Z5753 u103 103),Z1967,Z1967⟩,⟨(R (R u56 Z2864 56) u64 64),(R (R Z7107 u28 28) u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4167 u14 14) u78 78),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1382 u28 28),Z5284,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2225,Z6050,Z2225,Z2225⟩,⟨(R (R (R Z3078 u28 28) u52 52) u64 64),Z7313,(R (R (R Z3078 u28 28) u52 52) u64 64),(R (R (R Z3078 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u28 28),Z4466,(R (R (R u12 Z591 12) u16 16) u28 28),(R (R (R u12 Z591 12) u16 16) u28 28)⟩,⟨(R u93 Z1497 93),Z5426,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),(R (R Z6530 u28 28) u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3312 u120 120),(R Z7551 u64 64),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z986,(R (R Z5096 u14 14) u78 78),Z986,Z986⟩,⟨Z1737,Z5606,Z1737,Z1737⟩,⟨(R u113 Z2554 113),(R Z6834 u28 28),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,(R (R (R Z7673 u52 52) u88 88) u116 116),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R (R (R Z7839 u52 52) u64 64) u116 116),(R u65 Z126 65)⟩,⟨Z1212,(R (R Z5190 u14 14) u78 78),Z1212,Z1212⟩,⟨Z1999,(R Z5791 u103 103),Z1999,Z1999⟩,⟨Z2965,Z7154,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,Z5317,Z1403,Z1403⟩,⟨Z2248,Z6154,Z2248,Z2248⟩,⟨Z3105,(R Z7343 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4628 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R Z1552 u78 78),(R Z5473 u103 103),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2396 45),(R Z6604 u104 104),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3339,(R (R (R Z7582 u28 28) u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R (R Z1040 u88 88) u116 116),(R (R Z5114 u14 14) u78 78),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨Z1799,Z5645,Z1799,Z1799⟩,⟨(R u113 Z2616 113),(R Z6868 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3642,(R (R (R Z7711 u28 28) u64 64) u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3696,(R Z7753 u64 64),(R u65 Z27 65)⟩,⟨Z1116,(R (R Z5136 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1846,(R Z5691 u106 106),Z1846,Z1846⟩,⟨Z2779,(R Z6987 u28 28),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4131 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1330 u28 28),(R Z5227 u103 103),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R Z2133 u106 106),(R Z5831 u103 103),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3023,(R Z7234 u88 88),Z3023,Z3023⟩⟩,⟨⟨(R u12 Z516 12),Z4318,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨(R Z1462 u76 76),Z5362,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R Z2293 u76 76),(R (R Z6380 u52 52) u116 116),(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3208,(R (R Z7384 u52 52) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z924,(R (R (R Z5066 u14 14) u78 78) u106 106),Z924,Z924⟩,⟨(R u93 Z1594 93),Z5541,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u80 Z2477 80),(R (R (R Z6672 u52 52) u64 64) u116 116),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3467,(R (R (R (R Z7637 u28 28) u52 52) u88 88) u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R Z7790 u64 64),(R u1 Z45 1)⟩,⟨Z1149,(R (R Z5154 u14 14) u78 78),Z1149,Z1149⟩,⟨Z1924,(R Z5729 u103 103),Z1924,Z1924⟩,⟨(R Z2835 u120 120),(R Z7052 u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4152 u14 14) u78 78),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1353,Z5253,Z1353,Z1353⟩,⟨Z2203,Z5867,Z2203,Z2203⟩,⟨Z3045,(R (R Z7271 u64 64) u104 104),Z3045,Z3045⟩⟩,⟨⟨(R Z561 u76 76),Z4388,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1485 93),(R Z5397 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2318 109),(R Z6467 u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3263,(R Z7517 u28 28),Z3263,Z3263⟩⟩,⟨⟨Z960,(R (R Z5083 u14 14) u78 78),Z960,Z960⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5574,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z6803,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3538,(R Z7656 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R (R Z7819 u52 52) u116 116),(R u1 Z92 1)⟩,⟨(R Z1195 u88 88),(R (R (R Z5172 u14 14) u78 78) u106 106),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z1972 u104 104),(R Z5765 u103 103),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u113 Z2921 113),(R Z7114 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z4171 u14 14) u78 78),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1388,(R Z5291 u103 103),Z1388,Z1388⟩,⟨Z2233,(R Z6070 u104 104),Z2233,Z2233⟩,⟨Z3084,(R Z7321 u28 28),Z3084,Z3084⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4526 u106 106),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1501 29),Z5437,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2357 109),Z6534,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3316 u120 120),(R (R Z7555 u52 52) u116 116),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨Z992,(R (R Z5101 u14 14) u78 78),Z992,Z992⟩,⟨Z1757,Z5619,Z1757,Z1757⟩,⟨(R u113 Z2558 113),(R Z6840 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3614,(R (R Z7681 u64 64) u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,Z5194,Z1254,Z1254⟩,⟨Z2032,(R Z5796 u106 106),Z2032,Z2032⟩,⟨Z2979,(R Z7176 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z452 65),Z4210,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1408,Z5322,Z1408,Z1408⟩,⟨Z2254,(R Z6192 u28 28),Z2254,Z2254⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7348 u28 28),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4662 u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5482 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2411 109),(R (R Z6628 u64 64) u104 104),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3357,(R (R Z7599 u52 52) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u29 Z1050 29),(R (R Z5118 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1813 u103 103),(R Z5655 u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2713 113),(R Z6877 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3649,(R (R Z7717 u28 28) u64 64),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R (R (R Z7758 u52 52) u64 64) u116 116),(R u65 Z32 65)⟩,⟨Z1128,(R (R (R Z5140 u14 14) u78 78) u103 103),Z1128,Z1128⟩,⟨(R (R Z1865 u104 104) u116 116),Z5701,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2783 u120 120),(R Z7009 u104 104),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z244,(R (R Z4135 u14 14) u78 78),Z244,Z244⟩,⟨Z1337,Z5232,Z1337,Z1337⟩,⟨Z2151,(R Z5840 u106 106),Z2151,Z2151⟩,⟨Z3030,(R (R Z7240 u28 28) u104 104),Z3030,Z3030⟩⟩,⟨⟨(R u12 Z522 12),Z4330,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1468 29),Z5368,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2299 45),(R Z6406 u28 28),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3233 u64 64),(R Z7489 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z928,(R (R Z5071 u14 14) u78 78),Z928,Z928⟩,⟨(R (R Z1628 u28 28) u64 64),Z5550,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u49 Z2497 49),(R Z6752 u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3495,(R (R Z7641 u28 28) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R Z7799 u104 104),(R u65 Z65 65)⟩,⟨Z1158,(R (R (R Z5158 u14 14) u78 78) u106 106),Z1158,Z1158⟩,⟨Z1940,(R Z5733 u106 106),Z1940,Z1940⟩,⟨(R Z2839 u103 103),(R Z7083 u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z315,(R (R (R Z4158 u14 14) u78 78) u103 103),Z315,Z315⟩,⟨Z1357,Z5262,Z1357,Z1357⟩,⟨Z2212,Z5993,Z2212,Z2212⟩,⟨Z3049,(R (R Z7278 u52 52) u116 116),Z3049,Z3049⟩⟩,⟨⟨(R u12 Z567 12),Z4410,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1489 93),(R Z5402 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2322 109),(R Z6476 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3296,Z7532,Z3296,Z3296⟩⟩,⟨⟨Z969,(R (R Z5088 u14 14) u78 78),Z969,Z969⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5586,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6821 u88 88) u104 104),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3563,(R (R Z7662 u88 88) u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3860,(R Z7826 u64 64),(R u1 Z102 1)⟩,⟨(R Z1199 u88 88),(R (R (R Z5177 u14 14) u78 78) u106 106),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1976 u104 104),(R Z5771 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u113 Z2934 113),(R (R Z7127 u28 28) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4180 u14 14) u78 78),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1392,Z5298,Z1392,Z1392⟩,⟨Z2238,Z6086,Z2238,Z2238⟩,⟨Z3091,(R Z7333 u88 88),Z3091,Z3091⟩⟩,⟨⟨(R Z747 u16 16),(R Z4558 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5446 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z6554,Z2382,Z2382⟩,⟨Z3321,(R (R Z7567 u28 28) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R (R Z1015 u28 28) u52 52),(R (R Z5105 u14 14) u78 78),(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨(R Z1762 u106 106),(R Z5629 u103 103),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2588 49),(R (R Z6850 u52 52) u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,(R (R (R Z7691 u28 28) u52 52) u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3882,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1287 93),(R Z5201 u106 106),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u56 Z2038 56),Z5809,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2990,(R Z7187 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R u12 Z463 12),Z4252,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1412,Z5331,Z1412,Z1412⟩,⟨(R u12 Z2258 12),Z6238,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3179 u64 64),Z7358,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4668 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1566 29),Z5510,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2435,(R Z6650 u64 64),Z2435,Z2435⟩,⟨Z3375,(R (R Z7612 u52 52) u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1077 93),(R (R Z5122 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1818,Z5660,Z1818,Z1818⟩,⟨(R u113 Z2726 113),(R Z6947 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3660,(R (R (R (R Z7722 u28 28) u52 52) u64 64) u116 116),Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R (R Z7732 u28 28) u64 64),(R u65 Z20 65)⟩,⟨Z1095,(R (R Z5128 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1825,Z5674,Z1825,Z1825⟩,⟨(R u56 Z2750 56),(R Z6958 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u72 Z180 72),(R (R Z4122 u14 14) u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1307,Z5209,Z1307,Z1307⟩,⟨(R Z2052 u8 8),(R (R Z5822 u103 103) u106 106),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R Z2997 u106 106),(R Z7216 u28 28),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z4282 u103 103),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1446,Z5339,Z1446,Z1446⟩,⟨Z2273,(R (R Z6272 u52 52) u116 116),Z2273,Z2273⟩,⟨Z3195,(R Z7373 u104 104),Z3195,Z3195⟩⟩,⟨⟨Z906,(R (R Z5059 u14 14) u78 78),Z906,Z906⟩,⟨(R u93 Z1581 93),(R Z5525 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6658 u52 52) u116 116),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3434,(R (R (R Z7622 u52 52) u64 64) u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R (R Z7775 u64 64) u104 104),(R u1 Z38 1)⟩,⟨(R Z1142 u88 88),(R (R Z5146 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5719,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u56 Z2795 56),Z7017,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z4142 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1345,Z5241,Z1345,Z1345⟩,⟨Z2159,(R Z5850 u106 106),Z2159,Z2159⟩,⟨Z3035,(R (R Z7247 u28 28) u64 64),Z3035,Z3035⟩⟩,⟨⟨Z554,Z4362,Z554,Z554⟩,⟨(R u29 Z1473 29),Z5385,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2305 45),Z6434,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3245,(R (R Z7501 u28 28) u88 88),Z3245,Z3245⟩⟩,⟨⟨Z933,(R (R Z5076 u14 14) u78 78),Z933,Z933⟩,⟨(R u80 Z1638 80),Z5557,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),(R Z6767 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3505,(R (R (R Z7646 u52 52) u88 88) u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3774,(R (R (R Z7805 u52 52) u104 104) u116 116),(R u65 Z70 65)⟩,⟨Z1186,(R (R Z5164 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1956,Z5742,Z1956,Z1956⟩,⟨(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R Z7101 u52 52) u116 116),(R (R u56 (R Z2861 u52 52) 56) u64 64),(R (R u56 (R Z2861 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z321 u8 8),(R (R (R Z4164 u14 14) u78 78) u106 106),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1376,Z5279,Z1376,Z1376⟩,⟨Z2221,Z6030,Z2221,Z2221⟩,⟨(R (R Z3073 u52 52) u64 64),(R Z7308 u88 88),(R (R Z3073 u52 52) u64 64),(R (R Z3073 u52 52) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u28 28),Z4450,(R (R (R u12 Z588 12) u16 16) u28 28),(R (R (R u12 Z588 12) u16 16) u28 28)⟩,⟨(R u93 Z1494 93),Z5415,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,(R Z6522 u28 28),Z2329,Z2329⟩,⟨Z3306,(R (R Z7546 u52 52) u116 116),Z3306,Z3306⟩⟩,⟨⟨Z983,(R (R Z5093 u14 14) u78 78),Z983,Z983⟩,⟨Z1734,(R Z5601 u106 106),Z1734,Z1734⟩,⟨(R u49 Z2531 49),(R (R Z6831 u28 28) u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3574,(R Z7670 u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3866,(R (R Z7835 u52 52) u116 116),(R u65 Z117 65)⟩,⟨Z1206,(R (R Z5184 u14 14) u78 78),Z1206,Z1206⟩,⟨Z1990,Z5787,Z1990,Z1990⟩,⟨Z2959,(R (R (R Z7146 u52 52) u104 104) u116 116),Z2959,Z2959⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z4187 u14 14) u78 78),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1400,Z5310,Z1400,Z1400⟩,⟨Z2243,Z6134,Z2243,Z2243⟩,⟨(R Z3102 u116 116),(R Z7338 u88 88),(R Z3102 u116 116),(R Z3102 u116 116)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4592 u103 103),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1531 93),Z5459,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2393 45),(R (R Z6578 u52 52) u116 116),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3331,(R Z7575 u88 88),Z3331,Z3331⟩⟩,⟨⟨(R Z1036 u88 88),(R (R Z5110 u14 14) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1788,Z5638,Z1788,Z1788⟩,⟨(R u113 Z2613 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3635,(R (R (R (R Z7706 u28 28) u52 52) u104 104) u116 116),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R (R Z7747 u64 64) u104 104),(R u65 Z24 65)⟩,⟨Z1108,(R (R Z5132 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1833,(R Z5685 u103 103),Z1833,Z1833⟩,⟨Z2770,(R Z6975 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4127 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1327,Z5217,Z1327,Z1327⟩,⟨(R u109 Z2121 109),(R Z5827 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3006,(R (R Z7230 u88 88) u104 104),Z3006,Z3006⟩⟩,⟨⟨Z512,Z4306,Z512,Z512⟩,⟨Z1454,(R Z5356 u106 106),Z1454,Z1454⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6360 u28 28),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3205,(R (R Z7377 u52 52) u116 116),Z3205,Z3205⟩⟩,⟨⟨Z921,(R (R Z5063 u14 14) u78 78),Z921,Z921⟩,⟨(R u93 Z1591 93),(R Z5534 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u80 Z2471 80),(R (R Z6666 u52 52) u116 116),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3463,(R (R Z7634 u28 28) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R (R Z7782 u52 52) u116 116),(R u1 Z42 1)⟩,⟨Z1146,(R (R (R Z5150 u14 14) u78 78) u106 106),Z1146,Z1146⟩,⟨(R u109 Z1906 109),Z5724,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2828,(R Z7030 u64 64),Z2828,Z2828⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z4147 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1349,Z5247,Z1349,Z1349⟩,⟨Z2197,Z5856,Z2197,Z2197⟩,⟨Z3042,(R (R Z7259 u52 52) u116 116),Z3042,Z3042⟩⟩,⟨⟨Z558,Z4370,Z558,Z558⟩,⟨(R u29 Z1477 29),(R Z5392 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R (R Z6462 u88 88) u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3259,(R Z7509 u88 88),Z3259,Z3259⟩⟩,⟨⟨Z944,(R (R (R Z5080 u14 14) u78 78) u103 103),Z944,Z944⟩,⟨(R u80 Z1648 80),(R Z5563 u103 103),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u113 Z2512 113),(R Z6778 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3528,(R Z7653 u88 88),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3829,(R (R Z7814 u64 64) u104 104),(R u1 Z89 1)⟩,⟨Z1192,(R (R (R Z5169 u14 14) u78 78) u103 103),Z1192,Z1192⟩,⟨Z1968,Z5756,Z1968,Z1968⟩,⟨(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R Z7110 u88 88) u104 104),(R (R u56 (R Z2865 u52 52) 56) u64 64),(R (R u56 (R Z2865 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u72 Z328 72),(R (R Z4168 u14 14) u78 78),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1383 u28 28),(R (R Z5285 u103 103) u106 106),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2229,(R Z6054 u88 88),Z2229,Z2229⟩,⟨Z3079,(R (R Z7314 u52 52) u116 116),Z3079,Z3079⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4470,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1498 93),Z5431,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2334 45),(R (R Z6531 u28 28) u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3313,(R (R Z7552 u52 52) u116 116),Z3313,Z3313⟩⟩,⟨⟨Z988,(R (R Z5097 u14 14) u78 78),Z988,Z988⟩,⟨Z1750,Z5612,Z1750,Z1750⟩,⟨(R u113 Z2555 113),(R Z6835 u28 28),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,(R (R (R Z7674 u52 52) u88 88) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3875,(R (R (R Z7842 u52 52) u64 64) u116 116),(R u65 Z127 65)⟩,⟨(R u56 Z1214 56),(R (R Z5191 u14 14) u78 78),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2001,(R Z5793 u103 103),Z2001,Z2001⟩,⟨Z2970,(R Z7157 u64 64),Z2970,Z2970⟩⟩,⟨⟨(R u65 Z441 65),Z4196,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,Z5318,Z1404,Z1404⟩,⟨(R u12 Z2249 12),Z6156,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7345 u28 28) u104 104),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4647 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1553,Z5476,Z1553,Z1553⟩,⟨(R u45 Z2397 45),(R (R (R Z6606 u52 52) u104 104) u116 116),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3341,(R Z7586 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R (R Z1041 u88 88) u116 116),(R (R Z5115 u14 14) u78 78),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨Z1800,Z5646,Z1800,Z1800⟩,⟨(R u113 Z2617 113),(R (R Z6869 u52 52) u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3644,(R (R (R Z7712 u28 28) u52 52) u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R (R Z7754 u52 52) u116 116),(R u65 Z28 65)⟩,⟨Z1117,(R (R Z5137 u14 14) u78 78),Z1117,Z1117⟩,⟨Z1848,(R Z5692 u106 106),Z1848,Z1848⟩,⟨Z2780,(R (R Z6991 u28 28) u64 64),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4132 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1333 u28 28),(R Z5228 u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2144,(R Z5836 u103 103),Z2144,Z2144⟩,⟨Z3026,(R Z7235 u88 88),Z3026,Z3026⟩⟩,⟨⟨(R u12 Z518 12),Z4322,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R Z1463 u76 76),Z5363,(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6384,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3209,(R (R Z7386 u52 52) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z925,(R (R Z5067 u14 14) u78 78),Z925,Z925⟩,⟨(R u93 Z1595 93),(R Z5543 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u80 Z2480 80),(R Z6708 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3488,(R (R Z7638 u28 28) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R Z7793 u64 64),(R u65 Z62 65)⟩,⟨Z1151,(R (R Z5155 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1930,(R Z5730 u103 103),Z1930,Z1930⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7056 u88 88),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4154 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1354,Z5256,Z1354,Z1354⟩,⟨Z2209,Z5868,Z2209,Z2209⟩,⟨Z3046,(R (R Z7272 u52 52) u116 116),Z3046,Z3046⟩⟩,⟨⟨(R Z562 u76 76),(R Z4390 u103 103),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1486 93),(R Z5398 u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2319 109),(R Z6468 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3291,(R Z7520 u28 28),Z3291,Z3291⟩⟩,⟨⟨Z962,(R (R Z5085 u14 14) u78 78),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5576,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),(R (R Z6812 u52 52) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3540,(R Z7658 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3855,(R (R Z7820 u52 52) u116 116),(R u1 Z99 1)⟩,⟨(R Z1196 u88 88),(R (R (R Z5173 u14 14) u78 78) u106 106),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z1973 u104 104),(R Z5767 u103 103),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2927 113),(R Z7116 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u72 Z334 72),(R (R Z4172 u14 14) u78 78),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1389,(R Z5295 u106 106),Z1389,Z1389⟩,⟨Z2235,(R (R Z6078 u52 52) u116 116),Z2235,Z2235⟩,⟨Z3085,Z7330,Z3085,Z3085⟩⟩,⟨⟨Z724,(R Z4527 u106 106),Z724,Z724⟩,⟨(R u29 Z1502 29),Z5440,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2358 109),Z6541,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,(R (R (R Z7556 u52 52) u64 64) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z995,(R (R Z5102 u14 14) u78 78),Z995,Z995⟩,⟨(R Z1759 u106 106),Z5624,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2574 u116 116),(R (R Z6842 u52 52) u116 116),(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3615,(R (R Z7684 u64 64) u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨(R u29 Z1255 29),Z5196,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u56 Z2033 56),(R Z5799 u106 106),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2983,(R Z7177 u28 28),Z2983,Z2983⟩⟩,⟨⟨Z455,(R Z4224 u103 103),Z455,Z455⟩,⟨Z1409,Z5325,Z1409,Z1409⟩,⟨(R u12 Z2255 12),(R (R Z6210 u52 52) u116 116),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7351 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4663 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1557 29),(R Z5486 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2420 109),(R (R Z6630 u52 52) u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3359,(R (R (R Z7606 u52 52) u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u29 Z1051 29),(R (R (R Z5119 u14 14) u78 78) u103 103),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1814 u103 103),(R Z5656 u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2714 113),Z6907,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3651,(R (R (R Z7719 u28 28) u52 52) u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3716,(R Z7762 u64 64),(R u65 Z34 65)⟩,⟨Z1131,(R (R (R Z5141 u14 14) u78 78) u106 106),Z1131,Z1131⟩,⟨(R Z1866 u104 104),(R Z5709 u103 103),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2784 u120 120),(R (R (R Z7010 u52 52) u104 104) u116 116),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z247,(R (R Z4136 u14 14) u78 78),Z247,Z247⟩,⟨Z1341,Z5234,Z1341,Z1341⟩,⟨Z2152,(R Z5841 u106 106),Z2152,Z2152⟩,⟨Z3031,(R Z7241 u28 28),Z3031,Z3031⟩⟩,⟨⟨Z524,Z4334,Z524,Z524⟩,⟨(R u29 Z1469 29),Z5370,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2300 45),Z6410,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3234 u64 64),(R Z7490 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z929,(R (R Z5072 u14 14) u78 78),Z929,Z929⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z5551 u103 103),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2498 49),(R Z6753 u28 28),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3496,(R (R (R Z7642 u28 28) u64 64) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R Z7801 u104 104),(R u65 Z66 65)⟩,⟨Z1160,(R (R Z5159 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1943,(R Z5735 u106 106),Z1943,Z1943⟩,⟨(R u56 Z2843 56),Z7086,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z316,(R (R (R Z4159 u14 14) u78 78) u103 103),Z316,Z316⟩,⟨Z1358,Z5267,Z1358,Z1358⟩,⟨Z2214,(R Z5998 u104 104),Z2214,Z2214⟩,⟨Z3050,(R (R Z7279 u52 52) u116 116),Z3050,Z3050⟩⟩,⟨⟨(R u12 Z569 12),Z4418,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u93 Z1490 93),Z5403,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R Z6480 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3297,(R (R Z7533 u52 52) u116 116),Z3297,Z3297⟩⟩,⟨⟨Z970,(R (R Z5089 u14 14) u78 78),Z970,Z970⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5588,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6822 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3564,(R (R Z7663 u88 88) u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3861,(R Z7829 u64 64),(R u1 Z103 1)⟩,⟨Z1200,(R (R Z5178 u14 14) u78 78),Z1200,Z1200⟩,⟨Z1978,(R Z5773 u106 106),Z1978,Z1978⟩,⟨Z2942,(R (R Z7131 u52 52) u116 116),Z2942,Z2942⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4182 u14 14) u78 78),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1393,Z5300,Z1393,Z1393⟩,⟨Z2239,Z6114,Z2239,Z2239⟩,⟨Z3094,(R Z7334 u88 88),Z3094,Z3094⟩⟩,⟨⟨(R Z748 u16 16),(R Z4560 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),Z5452,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2383 45),(R Z6565 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3325,(R Z7568 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z1017,(R (R Z5106 u14 14) u78 78),Z1017,Z1017⟩,⟨(R Z1763 u106 106),(R Z5630 u103 103),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2589 49),(R Z6855 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3619,(R (R Z7696 u28 28) u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3883,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1292 93),Z5203,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2041,Z5814,Z2041,Z2041⟩,⟨(R Z2993 u106 106),Z7202,(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u12 Z473 12),Z4254,(R u12 Z473 12),(R u12 Z473 12)⟩,⟨Z1440,(R Z5332 u103 103),Z1440,Z1440⟩,⟨(R u12 Z2260 12),(R Z6246 u88 88),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R Z3180 u64 64),(R Z7362 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4722,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1567 29),Z5512,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2456 u64 64),(R Z6651 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3382,(R Z7617 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1082 93),(R (R Z5124 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1819,Z5662,Z1819,Z1819⟩,⟨Z2731,(R Z6948 u28 28),Z2731,Z2731⟩,⟨Z3671,(R Z7723 u28 28),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35803 ok35803)
