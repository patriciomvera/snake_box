import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s20852 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117659421818926) (lf 57349) (lf 57349)) (lf 1433647) (lf 1108007568553951382) (lf 3473695)) (node (node (lf 7379454313395251101828) (lf 8855355976573503766558) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 9076653868811560468630) (lf 15638241445) (lf 3359103)) (node (node (lf 14295670933) (lf 134150351650836) (lf 14295670933) (lf 14295670933)) (lf 125907840344261) (lf 132507057823949) (lf 878307491057238046)) (node (lf 125906229502117) (lf 990904631520952460) (lf 7986667575) (lf 8855193839290336739344))) (node (node (node (lf 1597587) (lf 116560447045686) (lf 1597587) (lf 1597587)) (lf 1071961176664227982) (lf 6510321741) (lf 3227961)) (node (node (lf 112711552868493) (lf 8855355985369596788782) (lf 112711552868493) (lf 112711552868493)) (lf 1548459) (lf 16577847527) (lf 864780748316999696)) (node (node (lf 14429905047) (lf 130851950936086) (lf 14429905047) (lf 14429905047)) (lf 14430052551) (lf 16175194347) (lf 1116985077504344104)) (node (lf 127005875364007) (lf 130856783495310) (lf 8121131113) (lf 8855337954478412857360))) (node (node (node (lf 13221666949) (lf 131954818023496) (lf 13221666949) (lf 13221666949)) (lf 7852171301) (lf 1827031) (lf 3260743)) (node (node (lf 10671497359) (lf 9150666036628746534988) (lf 10671497359) (lf 10671497359)) (lf 4362592303) (lf 136905372803301) (lf 13087703092)) (node (node (lf 14966841503) (lf 1605700) (lf 14966841503) (lf 14966841503)) (lf 4899512329) (lf 16175177961) (lf 900825489529700416)) (node (lf 92919941079177) (lf 14430150867) (lf 1720439936224313406) (lf 123155906297886))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 7986405415) (lf 1892515) (lf 3514795)) (node (node (lf 9731956877) (lf 91268860657676) (lf 9731956877) (lf 9731956877)) (lf 1581121) (lf 7449960523) (lf 14362001475)) (node (node (lf 1400995) (lf 129755526299716) (lf 1400995) (lf 1400995)) (lf 13758980235) (lf 16443662517) (lf 98965710602256)) (node (lf 8633859947400709554314) (lf 990909030104334484) (lf 3449251) (lf 98967589650476)))) (node (node (node (node (lf 1106053) (lf 100067638165556) (lf 1106053) (lf 1106053)) (lf 11142328850567594852366) (lf 778333) (lf 3227941)) (node (node (lf 11476770955) (lf 9150395800859894513704) (lf 11476770955) (lf 11476770955)) (lf 4362526761) (lf 16443547845) (lf 3473791)) (node (node (lf 47830836371475) (lf 129752305074196) (lf 47830836371475) (lf 47830836371475)) (lf 125907571875973) (lf 132507057627309) (lf 1008895937332641822)) (node (lf 8412526037914533249156) (lf 1062970472097415308) (lf 136905775440055) (lf 7527055287578597376016))) (node (node (node (lf 2483134469) (lf 136351656640566) (lf 2483134469) (lf 2483134469)) (lf 3557187603) (lf 1843421) (lf 3350935)) (node (node (lf 7527046280383705464964) (lf 9150593962542034059310) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 104466222563498) (lf 16577781927) (lf 10940039198)) (node (node (lf 118209782210711) (lf 127554355527716) (lf 118209782210711) (lf 118209782210711)) (lf 118210990497927) (lf 16175194287) (lf 1008913530592428078)) (node (lf 8486285992611741450374) (lf 5167980561) (lf 16712114409) (lf 8855401004873196158992))) (node (node (node (lf 1543626759) (lf 123158993305676) (lf 1543626759) (lf 1543626759)) (lf 134702322573461) (lf 193520556818524) (lf 3244363)) (node (node (lf 11745222795) (lf 91268592222216) (lf 11745222795) (lf 11745222795)) (lf 4228309023) (lf 128108474212521) (lf 12885426211)) (node (node (lf 1843359) (lf 1900648) (lf 1843359) (lf 1843359)) (lf 110514274869385) (lf 16577896691) (lf 1116998271643877440)) (node (lf 127554691580068) (lf 14430134419) (lf 1974497) (lf 95668786282536))) (node (node (node (lf 9740205152083120300038) (lf 8264898036627138740254) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 65424633159703) (lf 1990851) (lf 3309929)) (node (node (lf 3422740499) (lf 130851279847436) (lf 3422740499) (lf 3422740499)) (lf 581699) (lf 16040943787) (lf 16107462768)) (node (node (lf 29140078338053) (lf 134153707094086) (lf 29140078338053) (lf 29140078338053)) (lf 1679437) (lf 136905641205973) (lf 112159850332176)) (node (lf 11068532865973856059428) (lf 1098999269653250196) (lf 3227913) (lf 112161729380396)))) (node (node (node (node (lf 1597573) (lf 116560312827956) (lf 1597573) (lf 1597573)) (lf 131403384971407) (lf 1810643) (lf 3326247)) (node (node (lf 909820592747806859) (lf 8855446054063609479208) (lf 909820592747806859) (lf 909820592747806859)) (lf 8120705077) (lf 7047274567) (lf 9664225296)) (node (node (lf 10671546515) (lf 91269531746326) (lf 10671546515) (lf 10671546515)) (lf 7822338331541218279556) (lf 15906480301) (lf 774711505823563816)) (node (lf 88858040197222780681601030) (lf 16040845511) (lf 1117028513516142806) (lf 8855247882485865283600))) (node (node (node (lf 9463472261) (lf 117660629778496) (lf 9463472261) (lf 9463472261)) (lf 16308936883) (lf 6510338135) (lf 3506497)) (node (node (lf 1171471) (lf 8855446061760190873654) (lf 1171471) (lf 1171471)) (lf 4094074925) (lf 66528037642281) (lf 11274838056)) (node (node (lf 1220745) (lf 1359910) (lf 1220745) (lf 1220745)) (lf 1646665) (lf 1974385) (lf 1008905283517022260)) (node (lf 2751782949) (lf 7584096329) (lf 2007229) (lf 95668115193886))) (node (node (node (lf 9597689991) (lf 123159530176596) (lf 9597689991) (lf 9597689991)) (lf 846776247694688404) (lf 106994141370981130044981282) (lf 3424599)) (node (node (lf 11745353871) (lf 127552476479496) (lf 11745353871) (lf 11745353871)) (lf 516127) (lf 136904835670185) (lf 13422362691)) (node (node (lf 15101075601) (lf 2015350) (lf 15101075601) (lf 15101075601)) (lf 110514207752328) (lf 16577880243) (lf 1008923977362178134)) (node (lf 1400875) (lf 12544200348022960848916) (lf 16712081601) (lf 109962437656616))) (node (node (node (lf 11342520455) (lf 7084333437505344225310) (lf 11342520455) (lf 11342520455)) (lf 105015642742935) (lf 7315693637) (lf 3342703)) (node (node (lf 945853788350218387) (lf 135249460641806) (lf 945853788350218387) (lf 945853788350218387)) (lf 1630403) (lf 110016382146554406048989228) (lf 16643981379)) (node (node (lf 88255274414891845003001860) (lf 135256305746036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 5167947789) (lf 16443547829) (lf 131951059927056)) (node (lf 130304812884133) (lf 12617996332616565440534) (lf 3277077) (lf 131952938975276)))) (node (node (node (node (lf 1597575) (lf 136351522422836) (lf 1597575) (lf 1597575)) (lf 855780147877691534) (lf 1728715) (lf 3408175)) (node (node (lf 112709673787531) (lf 7527136368864564609070) (lf 112709673787531) (lf 112709673787531)) (lf 499755) (lf 16040927463) (lf 774708755769425936)) (node (node (lf 12282224791) (lf 107762206408726) (lf 12282224791) (lf 12282224791)) (lf 1630279) (lf 7584210991) (lf 900827139132686376)) (node (lf 127005338443943) (lf 130856783528134) (lf 1112522164304265398) (lf 7527136352371890192400))) (node (node (node (lf 10000375941) (lf 112163608428616) (lf 10000375941) (lf 10000375941)) (lf 8929043885775664726162) (lf 6376054815) (lf 3195205)) (node (node (lf 96216999387275) (lf 9150666030031676768320) (lf 96216999387275) (lf 96216999387275)) (lf 12685058221) (lf 132506789404873) (lf 11677491246)) (node (node (lf 1288081174635470862) (lf 108862791794726) (lf 1288081174635470862) (lf 1288081174635470862)) (lf 7047028807) (lf 1657386792662171752) (lf 963877534855512118)) (node (lf 57727112241161) (lf 1513271053890715720) (lf 210014640652382) (lf 109961766567966))) (node (node (node (lf 10134610055) (lf 131955757547606) (lf 10134610055) (lf 10134610055)) (lf 9002857884217955877012) (lf 1876163) (lf 3318163)) (node (node (lf 1140973581) (lf 81373255860236) (lf 1140973581) (lf 1140973581)) (lf 12819292335) (lf 9150634525732254580904) (lf 13691805772)) (node (node (lf 352291) (lf 130857722298476) (lf 352291) (lf 352291)) (lf 127556839309448) (lf 16712114419) (lf 86871082516496)) (node (lf 15772000427) (lf 134705007206597) (lf 3219847) (lf 123156577386536))) (node (node (node (lf 13490004101) (lf 8264961087021922041886) (lf 13490004101) (lf 13490004101)) (lf 1107989974220161190) (lf 6778560549) (lf 3252619)) (node (node (lf 14295408787) (lf 90169885884436) (lf 14295408787) (lf 14295408787)) (lf 97926681079912863791333380) (lf 15906726093) (lf 774708756708950046)) (node (lf 125905692598437) (lf 130306960629957) (lf 8121147479) (lf 9150296708473952649232)) (node (lf 1062944631225090188) (lf 135804653068487) (lf 3293463) (lf 105564793733166))))) (node (node (node (node (node (lf 155653) (lf 123156980039726) (lf 155653) (lf 155653)) (lf 61026049777679) (lf 1108003719927611542) (lf 3490079)) (node (node (lf 1138699) (lf 9150593953745941037086) (lf 1138699) (lf 1138699)) (lf 4362526773) (lf 16443613413) (lf 3383707)) (node (node (lf 117110136283269) (lf 107762072190996) (lf 117110136283269) (lf 117110136283269)) (lf 112713432342661) (lf 132507057823917) (lf 900827138461597726)) (node (lf 6641602578041397330052) (lf 1062962225558880396) (lf 136905775538391) (lf 9150341744470226436112))) (node (node (node (lf 7158066364012550996100) (lf 117659958689846) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 8781505959233624260750) (lf 6241820749) (lf 3309881)) (node (node (lf 112711552835717) (lf 9150503890549486485550) (lf 112711552835717) (lf 112711552835717)) (lf 1564851) (lf 16040911047) (lf 918841536031588368)) (node (node (lf 100615985488019) (lf 134150485868566) (lf 100615985488019) (lf 100615985488019)) (lf 15503794375) (lf 132507192090799) (lf 783720904101576748)) (node (lf 127005338427527) (lf 1071978770662473870) (lf 16712130805) (lf 7822338300747308433424))) (node (node (node (lf 13221798021) (lf 136352864600136) (lf 13221798021) (lf 13221798021)) (lf 7852171285) (lf 14967038111) (lf 3293511)) (node (node (lf 11745239183) (lf 9150666047623862812768) (lf 11745239183) (lf 11745239183)) (lf 4362592287) (lf 132506789388489) (lf 12215148598)) (node (node (lf 999903581552427150) (lf 127556503011396) (lf 999903581552427150) (lf 999903581552427150)) (lf 57729259970569) (lf 132507124990184) (lf 963875884313002048)) (node (lf 128104447402149) (lf 16309199059) (lf 2040049) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 6715371534432717832222) (lf 13356032135) (lf 13356032135)) (lf 7986405399) (lf 1990891) (lf 3539297)) (node (node (lf 9731940489) (lf 1146892) (lf 9731940489) (lf 9731940489)) (lf 175926223028284) (lf 16040960235) (lf 14362894422)) (node (node (lf 1466531) (lf 130855037943876) (lf 1466531) (lf 1466531)) (lf 1925323) (lf 134706483601589) (lf 100065222246416)) (node (lf 1417261) (lf 1098999269653364884) (lf 3482023) (lf 100067101294636)))) (node (node (node (node (lf 1138821) (lf 105565196386356) (lf 1138821) (lf 1138821)) (lf 11142328850567594819598) (lf 761939) (lf 3162407)) (node (node (lf 13624254603) (lf 8264961092519480180776) (lf 13624254603) (lf 13624254603)) (lf 8120705079) (lf 16443547813) (lf 3506559)) (node (node (lf 47830836371463) (lf 130851816718356) (lf 47830836371463) (lf 47830836371463)) (lf 125908377247941) (lf 15906676941) (lf 1008913529518686238)) (node (lf 8412526040113556504708) (lf 16040681671) (lf 136905775308983) (lf 8855220860888101011472))) (node (node (node (lf 2483200005) (lf 109964048269376) (lf 2483200005) (lf 2483200005)) (lf 7717953587) (lf 14832804045) (lf 3375425)) (node (node (lf 918828891648401546) (lf 8855301946572114755638) (lf 918828891648401546) (lf 918828891648401546)) (lf 1548349) (lf 15503777959) (lf 10603749406)) (node (node (lf 7896026205551422750854) (lf 107763145932836) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 15503909063) (lf 16040943791) (lf 1080971124630487086)) (node (lf 8486322021408760414342) (lf 7584096333) (lf 136905708437736) (lf 9150666003643397701648))) (node (node (node (lf 2617434119) (lf 131955086458956) (lf 2617434119) (lf 2617434119)) (lf 103915996881045) (lf 1843423) (lf 3244369)) (node (node (lf 96217938911367) (lf 107761266884616) (lf 96217938911367) (lf 96217938911367)) (lf 516151) (lf 136905372803273) (lf 12886237248)) (node (node (lf 1581201) (lf 1933420) (lf 1581201) (lf 1581201)) (lf 128106595147913) (lf 16443662547) (lf 918844288233209928)) (node (lf 1044928033423917192) (lf 16309182611) (lf 1974465) (lf 98967321215016))) (node (node (node (lf 9740205152083120300036) (lf 9150341752166807830558) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 100617327796375) (lf 1990819) (lf 3244397)) (node (node (lf 14161191059) (lf 107761535320076) (lf 14161191059) (lf 14161191059)) (lf 614467) (lf 1071986469458493610) (lf 16107044931)) (node (node (lf 55528894341157) (lf 134155988795496) (lf 55528894341157) (lf 55528894341157)) (lf 7315497035) (lf 136905641205941) (lf 116557896908816)) (node (lf 95119232770189) (lf 1761367) (lf 3293449) (lf 116559775957036)))) (node (node (node (node (lf 1138823) (lf 117659824472116) (lf 1138823) (lf 1138823)) (lf 105015105872015) (lf 1810635) (lf 3391789)) (node (node (lf 1155085) (lf 7084369475098456277038) (lf 1155085) (lf 1155085)) (lf 8120606761) (lf 7047274535) (lf 13087408144)) (node (node (lf 12282159251) (lf 91269531746326) (lf 12282159251) (lf 12282159251)) (lf 8412634141899923931268) (lf 8855504637150434525356) (lf 810740302842593320)) (node (lf 88859811120682653817520134) (lf 14966907023) (lf 1117028513516142774) (lf 7084369458605781860368))) (node (node (node (lf 10000343173) (lf 123158187999296) (lf 10000343173) (lf 10000343173)) (lf 12282388627) (lf 794719) (lf 3522881)) (node (node (lf 25840603766799) (lf 9150666024534118629430) (lf 25840603766799) (lf 25840603766799)) (lf 12953559221) (lf 62129453998121) (lf 11544059948)) (node (node (lf 10067542152) (lf 127554489745446) (lf 10067542152) (lf 10067542152)) (lf 4899528773) (lf 7584211053) (lf 1080962877555081268)) (node (lf 22542605918217) (lf 6510157841) (lf 1941725) (lf 98966650126366))) (node (node (node (lf 10134560903) (lf 131955623329876) (lf 10134560903) (lf 10134560903)) (lf 1098981675319574692) (lf 1892581) (lf 3490135)) (node (node (lf 6420178585566483398790) (lf 130851011411976) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 12953575607) (lf 9150666052579048063176) (lf 13423370312)) (node (node (lf 123158188507280) (lf 129757942218856) (lf 123158188507280) (lf 123158188507280)) (lf 1044945627757707400) (lf 16309182643) (lf 1117010368419266646)) (node (lf 3154485291) (lf 12544308438262509879316) (lf 16175079617) (lf 112161460944936))) (node (node (node (lf 13490004103) (lf 7379481342685233922078) (lf 13490004103) (lf 13490004103)) (lf 135802505322663) (lf 7315693605) (lf 3457393)) (node (node (lf 1220629) (lf 107761669537806) (lf 1220629) (lf 1220629)) (lf 1663171) (lf 16175177963) (lf 16644595832)) (node (lf 88255274414894044026257412) (lf 7315496973) (lf 16443416757) (lf 136349106503696)) (node (lf 130303739076749) (lf 12618104422856248672278) (lf 3162391) (lf 136350985551916)))) (node (node (node (node (lf 1204363) (lf 105565330604086) (lf 1204363) (lf 1204363)) (lf 1071961176664260774) (lf 122060556353738) (lf 3457327)) (node (node (lf 112711552835723) (lf 7822284274044454305838) (lf 112711552835723) (lf 112711552835723)) (lf 1414164371881738282) (lf 16577798375) (lf 878297594512916496)) (node (node (lf 14429708439) (lf 108861718052886) (lf 14429708439) (lf 14429708439)) (lf 12027736542807803314182) (lf 7449960495) (lf 918826693899681832)) (node (lf 100616656707719) (lf 122059348295822) (lf 2039929) (lf 8855301925681393827856))) (node (node (node (lf 11074117765) (lf 116561655005256) (lf 11074117765) (lf 11074117765)) (lf 1482805) (lf 778271) (lf 3260741)) (node (node (lf 9731956875) (lf 8855355999663247949896) (lf 9731956875) (lf 9731956875)) (lf 1548469) (lf 132506789404841) (lf 13087653934)) (node (node (lf 10551960982613777367054) (lf 127554489745446) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 4899528713) (lf 132507192107241) (lf 1008906383028650038)) (node (lf 2751766537) (lf 1513262256455483408) (lf 210014640652350) (lf 112160789856286))) (node (node (node (lf 11208351879) (lf 136353804124246) (lf 11208351879) (lf 11208351879)) (lf 1098981675319459988) (lf 1876131) (lf 3375457)) (node (node (lf 1140973577) (lf 7231790286609372577804) (lf 1140973577) (lf 1140973577)) (lf 12819292319) (lf 9150666052579047833768) (lf 14227767363)) (node (node (lf 417827) (lf 135255903092846) (lf 417827) (lf 417827)) (lf 12175328511995280900106) (lf 136905641320661) (lf 92368640737296)) (node (lf 11745452171) (lf 121510330671253) (lf 3227907) (lf 131952670539816))) (node (node (node (lf 11342585993) (lf 9150404802561591132190) (lf 11342585993) (lf 11342585993)) (lf 1107989974220161174) (lf 15906709733) (lf 3187075)) (node (node (lf 117110136283283) (lf 91269397528596) (lf 117110136283283) (lf 117110136283283)) (lf 97926681115941660810297348) (lf 15906726061) (lf 878297595452440606)) (node (lf 99517145063557) (lf 121509793800333) (lf 8121147447) (lf 6420223621556246741008)) (node (lf 1062952877763674252) (lf 135804116066455) (lf 3359007) (lf 109962840309806))))) (node (node (node (node (node (lf 286739) (lf 131953073193006) (lf 286739) (lf 286739)) (lf 11142112669538808283150) (lf 1108007568553853078) (lf 3522847)) (node (node (lf 5033287691) (lf 7379481348182792060968) (lf 5033287691) (lf 5033287691)) (lf 3691421737) (lf 15906676933) (lf 3408255)) (node (node (lf 954862087049461892) (lf 108861583835156) (lf 954862087049461892) (lf 954862087049461892)) (lf 125908377215173) (lf 16175177933) (lf 918841536971112478)) (node (lf 8412526040113757855906) (lf 1062970472097464460) (lf 136905775538359) (lf 9150359758868735950864))) (node (node (node (lf 1089541) (lf 123157516910646) (lf 1089541) (lf 1089541)) (lf 1466419) (lf 15101305045) (lf 3359035)) (node (node (lf 774698310208405636) (lf 9150539919346505515054) (lf 774698310208405636) (lf 774698310208405636)) (lf 1564843) (lf 16040911015) (lf 1080971122617221136)) (node (node (lf 118209782145171) (lf 91270471270436) (lf 118209782145171) (lf 118209782145171)) (lf 13490512007) (lf 16175194343) (lf 810743601377476654)) (node (lf 6715398561535624495238) (lf 6510190665) (lf 136905775554793) (lf 8855355968876922372112))) (node (node (node (lf 7231862348606289805445) (lf 116561923440716) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517816152213) (lf 1826975) (lf 3342663)) (node (node (lf 96217938911371) (lf 76974940848136) (lf 96217938911371) (lf 96217938911371)) (lf 532543) (lf 132506789388457) (lf 12214362166)) (node (node (lf 1302673) (lf 1622086) (lf 1302673) (lf 1302673)) (lf 7047028745) (lf 7986896947) (lf 1008911880586788928)) (node (lf 128104447385737) (lf 14295916691) (lf 2040033) (lf 136350046027806))) (node (node (node (lf 7305658333200028598407) (lf 7084306415907579953182) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 65424633258023) (lf 1925315) (lf 3195235)) (node (node (lf 79724123619464) (lf 127552744914956) (lf 79724123619464) (lf 79724123619464)) (lf 1581247) (lf 15906726091) (lf 15033172035)) (node (node (lf 1351717) (lf 127556637229126) (lf 1351717) (lf 1351717)) (lf 1663115) (lf 16712114389) (lf 105562780467216)) (node (lf 59926403915789) (lf 1098995421161226388) (lf 3547567) (lf 105564659515436)))) (node (node (node (node (lf 1204357) (lf 109963242962996) (lf 1204357) (lf 1204357)) (lf 96218744414351) (lf 1558297154291384394) (lf 3260711)) (node (node (lf 11476787339) (lf 7527172394363048755240) (lf 11476787339) (lf 11476787339)) (lf 8120623145) (lf 15369543845) (lf 3539327)) (node (node (lf 47832447049751) (lf 134150351650836) (lf 47832447049751) (lf 47832447049751)) (lf 117111747289221) (lf 15906676909) (lf 1080971123556745246)) (node (lf 1368103) (lf 13624729743) (lf 135805995245751) (lf 9150368766067990708240))) (node (node (node (lf 4630683653) (lf 112163071557696) (lf 4630683653) (lf 4630683653)) (lf 12282405043) (lf 1810645) (lf 3408193)) (node (node (lf 918828891447050372) (lf 8855337975369133785142) (lf 918828891447050372) (lf 918828891447050372)) (lf 4362575925) (lf 1908841) (lf 13087522846)) (node (node (lf 1237141) (lf 108862657576996) (lf 1237141) (lf 1237141)) (lf 14430036103) (lf 16040911023) (lf 819754099167117364)) (node (lf 8486322024707295297670) (lf 6510190609) (lf 2007277) (lf 92369580261406))) (node (node (node (lf 4764917767) (lf 136353133035596) (lf 4764917767) (lf 4764917767)) (lf 134702859460773) (lf 1843421) (lf 3375445)) (node (node (lf 10671480967) (lf 108860778528776) (lf 10671480967) (lf 10671480967)) (lf 4228243487) (lf 136905372803241) (lf 12885450816)) (node (node (lf 1843345) (lf 1949806) (lf 1843345) (lf 1843345)) (lf 128106595131529) (lf 16443662515) (lf 1080976071694614604)) (node (lf 127554691580040) (lf 8929188018558074372242) (lf 1843393) (lf 100066832859176))) (node (node (node (lf 9731907719) (lf 6420241643651337650206) (lf 9731907719) (lf 9731907719)) (lf 135801968418983) (lf 8929278100447367282850) (lf 3211631)) (node (node (lf 12013723795) (lf 129751768203276) (lf 12013723795) (lf 12013723795)) (lf 680003) (lf 1941613) (lf 16107724912)) (node (node (lf 88253503491431971867082756) (lf 135255500439656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 59928551710733) (lf 136905641074869) (lf 117657408552976)) (node (lf 130303739125925) (lf 65426780905495) (lf 3326223) (lf 117659287601196)))) (node (node (node (node (lf 1204359) (lf 123157382692916) (lf 1204359) (lf 1204359)) (lf 131404458746023) (lf 1827027) (lf 3457325)) (node (node (lf 42334217707533) (lf 8264961095818015064110) (lf 42334217707533) (lf 42334217707533)) (lf 8120705065) (lf 7449927751) (lf 878288798419763216)) (node (node (lf 14429642899) (lf 1228822) (lf 14429642899) (lf 14429642899)) (lf 8412670170696942895236) (lf 1957999) (lf 819747502097350696)) (node (lf 100617059377319) (lf 16040648847) (lf 1117028513516011702) (lf 8855256889685120040976))) (node (node (node (lf 11074084997) (lf 131954281152576) (lf 11074084997) (lf 11074084997)) (lf 16308953267) (lf 6510338079) (lf 3547567)) (node (node (lf 25840603750411) (lf 7527172407557188288576) (lf 25840603750411) (lf 25840603750411)) (lf 12953559213) (lf 108807751488355205487820872) (lf 11543273516)) (node (node (lf 1302559) (lf 135251071254566) (lf 1302559) (lf 1302559)) (lf 57729259987013) (lf 7584211049) (lf 1116991674574110772)) (node (lf 2751782921) (lf 7583899665) (lf 1941693) (lf 100066161770526))) (node (node (node (lf 11208302727) (lf 136353669906516) (lf 11208302727) (lf 11208302727)) (lf 1098981675319574676) (lf 1925349) (lf 3539287)) (node (node (lf 1187857) (lf 107761266884616) (lf 1187857) (lf 1187857)) (lf 12953575599) (lf 9150666052579048063144) (lf 13691543628)) (node (node (lf 303139) (lf 130857453863016) (lf 303139) (lf 303139)) (lf 1044945627757707400) (lf 1108019665060905138) (lf 1080987066810892384)) (node (lf 11745468587) (lf 134704470319301) (lf 136355549806784) (lf 116559507521576))) (node (node (node (lf 92918464454789) (lf 7895990176750040891422) (lf 92918464454789) (lf 92918464454789)) (lf 135801968320663) (lf 7852564549) (lf 3482023)) (node (node (lf 10182981059645083369476) (lf 127552879132686) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 1728707) (lf 132507057873101) (lf 756694358199435294)) (node (lf 99517413531813) (lf 130305886871749) (lf 9150688575524852891828) (lf 6198817656675055681552)) (node (lf 846771849111306380) (lf 135804116164807) (lf 3211543) (lf 98967723868206)))) (node (node (node (node (lf 1335435) (lf 109963377180726) (lf 1335435) (lf 1335435)) (lf 1071952929991475342) (lf 1810525) (lf 3178809)) (node (node (lf 95117487743109) (lf 7896071250339426730030) (lf 95117487743109) (lf 95117487743109)) (lf 1564861) (lf 15638257863) (lf 810737552788455440)) (node (node (lf 12282159239) (lf 127553416003606) (lf 12282159239) (lf 12282159239)) (lf 98531217821732469624815622) (lf 7449927727) (lf 918841537642201128)) (node (lf 127005875314855) (lf 130855441318030) (lf 8121147509) (lf 9150449830861283524624))) (node (node (node (lf 13221601413) (lf 117661166649416) (lf 13221601413) (lf 13221601413)) (lf 3557187621) (lf 15101321431) (lf 3162439)) (node (node (lf 96216999387271) (lf 8855392030659290234956) (lf 96216999387271) (lf 96216999387271)) (lf 1548461) (lf 136904835915977) (lf 12080930868)) (node (node (lf 10671546511) (lf 129753513033766) (lf 10671546511) (lf 10671546511)) (lf 57729259986953) (lf 16175194349) (lf 1008913531129298998)) (node (lf 7046766629) (lf 1728595) (lf 210014640521278) (lf 116558836432926))) (node (node (node (lf 13355835527) (lf 131956428636256) (lf 13355835527) (lf 13355835527)) (lf 1499191) (lf 1990887) (lf 3408225)) (node (node (lf 1140957193) (lf 81373255860236) (lf 1140957193) (lf 1140957193)) (lf 12819226783) (lf 9150666052578913616040) (lf 14228676692)) (node (node (lf 1351843) (lf 108864805060676) (lf 1351843) (lf 1351843)) (lf 1679563) (lf 136905641320629) (lf 94567664025616)) (node (lf 15772016811) (lf 134704470204565) (lf 3260675) (lf 136350717116456))) (node (node (node (lf 13490069641) (lf 9150449838557864919070) (lf 13490069641) (lf 13490069641)) (lf 1107986125593821334) (lf 16443580645) (lf 3219847)) (node (node (lf 12147925125) (lf 107762072190996) (lf 12147925125) (lf 12147925125)) (lf 97926681115943859833552900) (lf 130307900154029) (lf 810737553727979550)) (node (lf 125906229469349) (lf 130305886822541) (lf 66528440148023) (lf 7379454313390888255504)) (node (lf 8707709974640019669132) (lf 1108007568553951430) (lf 3408159) (lf 112161863598126))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136351119769646) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11142328850567594852390) (lf 9076798001593970114710) (lf 3195173)) (node (node (lf 9597722763) (lf 8264925063722461151272) (lf 9597722763) (lf 9597722763)) (lf 8120623157) (lf 15906676901) (lf 3441023)) (node (node (lf 1237015) (lf 127553281785876) (lf 1237015) (lf 1237015)) (lf 117111478853765) (lf 16175177901) (lf 963877533244899358)) (node (lf 8412490009117514285188) (lf 8707854107422429315212) (lf 136905775440087) (lf 7084333429808762830864))) (node (node (node (lf 872488965) (lf 131953610063926) (lf 872488965) (lf 872488965)) (lf 3691421747) (lf 15101305037) (lf 3391803)) (node (node (lf 918813498284261508) (lf 9150548926545760272430) (lf 918813498284261508) (lf 918813498284261508)) (lf 1466539) (lf 16577781959) (lf 1116982327450206224)) (node (node (lf 100615985488007) (lf 1343524) (lf 100615985488007) (lf 100615985488007)) (lf 127008023060679) (lf 132507192058031) (lf 864786796906020910)) (node (lf 8486322024707362447522) (lf 7583932489) (lf 16712130793) (lf 9150503874056812068880))) (node (node (node (lf 4764803079) (lf 117661435084876) (lf 4764803079) (lf 4764803079)) (lf 134702322573477) (lf 1843297) (lf 3195211)) (node (node (lf 10671480971) (lf 90169080578056) (lf 10671480971) (lf 10671480971)) (lf 4228309039) (lf 136904835899593) (lf 13087719478)) (node (node (lf 1581215) (lf 127556637229126) (lf 1581215) (lf 1581215)) (lf 128106595147973) (lf 13651122103080490516530) (lf 1080969474624847936)) (node (lf 92919873962120) (lf 16309215443) (lf 2040001) (lf 94569274638376))) (node (node (node (lf 9740205138888510980100) (lf 7379454321087469649950) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 65424633258007) (lf 1925283) (lf 3309923)) (node (node (lf 1543675923) (lf 129751768203276) (lf 1543675923) (lf 1543675923)) (lf 565315) (lf 16040943819) (lf 15033983072)) (node (node (lf 29140078370853) (lf 130855172161606) (lf 29140078370853) (lf 29140078370853)) (lf 15772246155) (lf 16712114357) (lf 109960827043856)) (node (lf 11068316684945203691532) (lf 9003002017000365523092) (lf 3178761) (lf 109962706092076)))) (node (node (node (node (lf 1335429) (lf 112162266251316) (lf 1335429) (lf 1335429)) (lf 131403384971431) (lf 1827037) (lf 3309863)) (node (node (lf 13624270987) (lf 8855355982071061905448) (lf 13624270987) (lf 13624270987)) (lf 4362510377) (lf 9003074085041038983332) (lf 10939924496)) (node (node (lf 10256777044238822162438) (lf 90170020102166) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 8412670172896167502018) (lf 130307497500845) (lf 1116999920575774750)) (node (lf 30239724216359) (lf 16040681615) (lf 135805189939383) (lf 7527082309176361648144))) (node (node (node (lf 4630814725) (lf 116561118134336) (lf 4630814725) (lf 4630814725)) (lf 12148170899) (lf 1810637) (lf 3473729)) (node (node (lf 918828891648401540) (lf 8855355989767643299894) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362575917) (lf 66528037642313) (lf 11275624488)) (node (node (lf 1237129) (lf 127554355527716) (lf 1237129) (lf 1237129)) (lf 8486466154191170060422) (lf 1080995317913796782) (lf 864790095440904244)) (node (lf 1384489) (lf 7583932433) (lf 2007261) (lf 94568603549726))) (node (node (node (lf 4765048839) (lf 117661971955796) (lf 4765048839) (lf 4765048839)) (lf 134702322458773) (lf 843811) (lf 3391829)) (node (node (lf 11745222791) (lf 1114120) (lf 11745222791) (lf 11745222791)) (lf 516143) (lf 132506789159081) (lf 13087801408)) (node (node (lf 1843393) (lf 1998964) (lf 1843393) (lf 1843393)) (lf 127556839325892) (lf 16577880275) (lf 1080976073842098252)) (node (lf 127554691563656) (lf 64327135043605) (lf 16712081633) (lf 105564391079976))) (node (node (node (lf 92918464454791) (lf 6715398556030482104350) (lf 92918464454791) (lf 92918464454791)) (lf 135801968418967) (lf 7315726437) (lf 3285391)) (node (node (lf 14161207443) (lf 1163278) (lf 14161207443) (lf 14161207443)) (lf 1614019) (lf 62129722466349) (lf 16644333688)) (node (node (lf 88255274378863047984037892) (lf 130857722298476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 7315497029) (lf 16443547861) (lf 123154966773776)) (node (lf 103915460010125) (lf 12618104422856248672326) (lf 3195157) (lf 123156845821996)))) (node (node (node (node (lf 1335431) (lf 131953475846196) (lf 1335431) (lf 1335431)) (lf 131403384938639) (lf 1827019) (lf 3359023)) (node (node (lf 95117487743115) (lf 9150404811357684154414) (lf 95117487743115) (lf 95117487743115)) (lf 1405189058061565992) (lf 6912794663) (lf 756694357259911184)) (node (node (lf 10671546503) (lf 135249997512726) (lf 10671546503) (lf 10671546503)) (lf 8412670172895966150788) (lf 7584211051) (lf 864783498371137576)) (node (lf 96218610196615) (lf 16040845455) (lf 1117028512710705334) (lf 9150404794865009737744))) (node (node (node (lf 13221568645) (lf 136352327729216) (lf 13221568645) (lf 13221568645)) (lf 16308920467) (lf 778327) (lf 3178821)) (node (node (lf 9961448974183116652550) (lf 7822338327135587500096) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1581245) (lf 108807456308923179341512744) (lf 11678277678)) (node (node (lf 1288081174635470870) (lf 107763280150566) (lf 1288081174635470870) (lf 1288081174635470870)) (lf 40136939708425) (lf 7584194665) (lf 864791194952532022)) (node (lf 7046766631) (lf 7584096273) (lf 134156258083004) (lf 105563719991326))) (node (node (node (lf 13355786375) (lf 123159664394326) (lf 13355786375) (lf 13355786375)) (lf 1098977826827436180) (lf 1990885) (lf 3391835)) (node (node (lf 9346855575561) (lf 127552476479496) (lf 9346855575561) (lf 9346855575561)) (lf 12953575583) (lf 8855486620552901755048) (lf 13690830915)) (node (node (lf 319523) (lf 135255500439656) (lf 319523) (lf 319523)) (lf 127556839325832) (lf 2007157) (lf 1080987068958376032)) (node (lf 11611234443) (lf 117112149942421) (lf 3195139) (lf 117659019165736))) (node (node (node (lf 11342520453) (lf 7084369466302363254814) (lf 11342520453) (lf 11342520453)) (lf 855784546461073558) (lf 7852564517) (lf 3359091)) (node (node (lf 12147925139) (lf 130851414065166) (lf 12147925139) (lf 12147925139)) (lf 46734412161093) (lf 132507057873069) (lf 878294296917508126)) (node (lf 95119098552453) (lf 112713566560397) (lf 2023543) (lf 6715326490739862650896)) (node (lf 1062952877763674276) (lf 118211661586583) (lf 3277079) (lf 100067235512366)))) (node (node (node (node (lf 1597579) (lf 112162400469046) (lf 1597579) (lf 1597579)) (lf 1071961176664260750) (lf 6510321749) (lf 3211577)) (node (node (lf 112709673787525) (lf 9150449847353957941294) (lf 112709673787525) (lf 112709673787525)) (lf 1548467) (lf 15638257831) (lf 819744752043212816)) (node (node (lf 14429642887) (lf 129752439291926) (lf 14429642887) (lf 14429642887)) (lf 12027736550504384708614) (lf 13503521126143666995246) (lf 954855490918711336)) (node (lf 100617059360903) (lf 130856783528078) (lf 8121147497) (lf 7527172381168909221904))) (node (node (node (lf 11074183301) (lf 123158724870216) (lf 11074183301) (lf 11074183301)) (lf 3557072917) (lf 1843423) (lf 3211591)) (node (node (lf 9731956871) (lf 8855401037858544992332) (lf 9731956871) (lf 9731956871)) (lf 1564735) (lf 128108608430249) (lf 12080144436)) (node (node (lf 12819095695) (lf 108864805060676) (lf 12819095695) (lf 12819095695)) (lf 7047028805) (lf 16175194345) (lf 1116999922186387510)) (node (lf 7046766601) (lf 5839167571) (lf 210014103650366) (lf 117658348077086))) (node (node (node (lf 11208417415) (lf 136354475212896) (lf 11208417415) (lf 11208417415)) (lf 3691307031) (lf 1892547) (lf 3490145)) (node (node (lf 79724190736521) (lf 90169349013516) (lf 79724190736521) (lf 79724190736521)) (lf 864796144030826654) (lf 7449976939) (lf 14362632278)) (node (node (lf 1368227) (lf 127556503011396) (lf 1368227) (lf 1368227)) (lf 15772262603) (lf 16443662549) (lf 95667175669776)) (node (lf 15771984011) (lf 1098999269653364932) (lf 3293443) (lf 95669054717996))) (node (node (node (lf 13490266249) (lf 7822338308443889827870) (lf 13490266249) (lf 13490266249)) (lf 1107989974220062870) (lf 15638241477) (lf 3416479)) (node (node (lf 14295408773) (lf 1212436) (lf 14295408773) (lf 14295408773)) (lf 117111747322053) (lf 16175177957) (lf 864780749256523806)) (node (lf 99517413499013) (lf 1062970472097464516) (lf 7986798679) (lf 7527028265980833103888)) (node (lf 1062952877763625100) (lf 999917328870719638) (lf 3440927) (lf 116559910174766))))))
set_option maxRecDepth 524288 in
private def p20852 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2992508c3dd0c6527ee02b8656924b0d84048422385b2088a341c47b0a76135a33fc365073d19f6251832e8cf312141894677882a10641cd467386ca008a333c929036e2492330c4a50351192e207864a8cbf10fc474465989560cba32bc49d065d192e209839a8c93263452b4647895227ea1ecc34907b118d62508a108b730bbc51342fd886e16e2173c42b0ce505ce0aa817282db05540b6417182aa05c20c8c2e705f9055e0ab8190863b0ba418e431f85d20c7a302c6350c0918a6330865e8bdb18a42f645df8cb2177a321c6590c8517e632c85f8881b19fc206429b8cfe0a6a2a3c6830a8d0d6e33c835a8c4f19e432545dd8cfa17722a3c6770a8d11463338450881b195c206435b8c920d6a2eec64706b50a6e313829a800f177400345db8bb6001a2efc5df000d09fe178827e835b057c0d64a1382ba284a014c4730051236e01588da8bb30bbc2ec49d785de275a4eac49f13a9273e02d89ce83c305840f041a982be06a20d3c15f034d062e0ae818a831305740c4418582ba06120c3c15d030d06960af81a486230bbc188431785de0c5a197c2f1065d08e60b18238879b0bd41e6418382ba060a189c2ef06250c3e177830e9363017c4d843fb894e0fea4d1c063134526f617789bc932310bc4c84a71854e0a9413c4a6f87820ff2536c111004507fe2b285d483f307e415081fe94d7104c1cf43d9806e0bc4244840506260f641ea83a094d314a42a1498b85b2262a308c6290c2128fe0db8a3e94cf0d841c24a6586ba0e12531c4a10b21298627189728c1706dc30549b182be09d44d84a5f8832101a52ec44514b70d741cc464f8cfe193a52cc13502a5295e30e841b01de0f3252ac0eb083528464f4859087b70f6c50842fb85ce0bea529c38b0835064e0ab8192947f055c2498a3e94a30aec1544a0380be057c13a8a02946b032401143f987f228d2527c39308350fee178806107f60cba2fbc04b0bed293621583e29497048413e4a4987b604ca1d0c35d08350e761ce84170741189634186250535090e2a4859081eb090c1e780f4948f0aec128465382be194a1f4c58b04f90f961f2841107d129162c58402862b0bbc18a4a438832105c1fe4a41854e086233dc47d09b117ce33d85f2947f097c0c94a3d88320ff251dc35d073d28e6073810e946f0dec1bb841a946b0fd420d4a338882106a518c039014d28be1368273055119961a384d6835719f4332845080d7057c0d54069893a0d1c23f84d8800301a4000806a945b0774154460d808204ca305c25f0b42090c305860c945712844cb89e988c614ba202c2f1069227a2201c403082a1012514c3c10801289e2a4848908d919be337810e8c670bbc3194a25807227e2337c25b0c8117ae32c85ea84ff129c02b832e84fb09f4151827e8c1b055c249804b032517de0ab80e704be064c087860d04b719bc2fb410382f6040c12bc25b053e095a511c43305a228862de8a1f92fe04da50ec44106420ff2329c0630ca5286e08d8443080128660ae803b0305285e16184350bfd23a61ae839a8ceb239429a88e88c2b19d430a4a1587420e6404780d2942712340c54a1187ae106a507c087014906b616d82dd0359283616c82769417114c504c4550a5d05be04a88488053055401481e502dd281e04380d28b2f021c05445958b2a11742cb4a0582be280e25481ac94030b544d349ff85de1094213831693fb07dc0ff81d7014d27ee2c9859104ea0ffa4fcc087014d27de1e1855493b327644a449f582c2075c01149f3802e11b218dc2e9063525c62d0897093e308b415449ef82be129423649ed887e0e6a31ec051015d179e31e867b0bcd1a0634086830c9927ae0ea821893d300dc18a49e788da153c20d49e58932135217cc2e705f1236e014802f11b5278e0aa816e8c3b152c20d460b852e182c33d861c815f075404680d2815702ac00580ae8bff17fc22449e188560bfc1c049df8ade157c23645b98af216e22ffc2e30cbe198431843f387e617842ff45d980820c422ebc0070bb2175a4eec5bf13b725f432d49d98b3e25424ebc47f061d275624081c309ad274e1ea83d9083527462238152939f023410680d2939b08d415449cb88560e124e4c56d0b55271e1168278938b181c30f48f58b3e23d24e1c2ef02ba010c01149c18856106a2f7c67d0bdd26fe1598152937b123402183128c0f19f430349bb81aa054a4dcc427136f0d741c049b582ee008a4d5c01b025517ee4d585fa9367145410f49b1895206aa4d7c15f035926b6068821e93571a0c32d49a981f203fc01149a783aa087a4d2c42b07c1268e0af84ab035918ee21383808be318ec33785f08cd719e433546398cfa18e2329c4ab0355184e33f86128ca3198432945e18bc219424d0c42f070d267e15a8992933b059c494499b83aa086a4ccc49b09a513760ea850f02f207da26dc4db08a613724cbc4a10b2519ce081830d07d1178e2f1867284470a041538222932b05840b182a8932707540fd4991857a14442db498f82ea0ae40fa498d85e60bd420d498b845a26260ea82b9055118ce24483148bcb1794319461b8cea186a30bc6830c2d261e1e083e2930b0b0c1718139130718ac4c0c6830bf525fe34586038cc2180a4bec6830d0125ee15c81f692f30b8c4bbc6810d0618aa4bac435058604da4b9c3630731) (ReplayFast.packedGroup 6 0x8c412c41fd83fa0962304c66b0c112f2e192835097930aa44ca81d908d92dd61798b74978f00f418b4bc585fe0dfa0f0c08d03c12f0e0bf81f8976b10ac5da4bc187860f7a5dfc1d906bd2ef621c8138977717941714bb985b60aa25dbc1d909d52e962678ba4976b0bfc5404bb3821a10e409b4bb188320dfa5d7c10107c92eb60be81ce975708b408c827a97530bfc1f241fd854e07f22c4c5850b1211b25d3c5210a4a11b25d2c07f174705d40e74ba188820e7a5cfc2b903022cee0ea81f68a4f0c8420145238a46149c2364ad183822b42589c2cf1625289e1ae8a2695eb0f2459d422180e2088219dc2b915e905b6015816c804f0cec013435b85d60d6a2eec2eb0bb92e6e21d8b9a95c70b2c5714b7d887e28ea23bc42714c900be017847692e312845be431b893a0c6a2cfc59f12e1050e22281429707121c5c14a8989122a22553c043154d2b660e28ad88cb3018c32c4a138086284a5cec2d1130225f421d8b9b026e15dc083840097370b442de4b99857604042b98254972f06545064ae3886e2b8a5cac43b130225f409b82630b79050e16e80d102852e4e2198448944f289c1c04aef845e2bba5c8c1990a4e266a53dc12914f50fce1f9813684cb25f42dd82650c492e3e1ae842f0a220e124edc44913b616f256dc2d915b52e3608c82db04ed2e2e153829f02ea07da577c21b043e021c5774ae585722b941294b89857205d45728af4940b016c5024b85970a0e7a5c3c04107b62c2a5c2ca0700ba0e625c1c03b03e6062a5c0c37506f2106a512c0e114492a260208a8894ef12a403543a18cca11041a5847f080a29dc21583c107412dfe215835d155d2b4602a84a915a1278e017847913c527ce00c89f28a7714ec2974b7d89c614f429743dd8076121c0f98186849f0f74127462f887604e2023c063008d185630a862e96f702fc0724b7988f6135a5bbc497063d2dd6178839896e704842c5827a96e3030c07245598ab21552574c43b15d12dbe0908132849f093c0824b6d89c627ba5b5c2ef05e20d525b4c17f03e92d9e21a8b4a96cb127c0d44b6385e20e8a5b0c45900452d7e255806315a12d760ca81cc8a03040409944f589ea14042364b5b89ce106a5acc30306b12d5e0ed821e96ab13fc279846c96a715842b8846c96a310cc57089db08912d3e22e84530ae92b861658ae0969b106420b8400969704e42fdc5fb08912d264be898105a22c9c09c851501620e8a52fc44114be0e8a5a3c3c108820c8450e83ff0aee041c5114b4585ae17521c3c35d070d2d0e05f832d07392d060cd827c963f01ec58f4aff85420a740cb8afe967f122c0c54b3d832e071a110c19b038d087611082a504392cee2208b39822a100259bc0c30a52087a59ac50506fd2cce0ca827c966329c410d41a78952069a078c3c901e104ee21d82d10b0204ea597c05b03492cb6329839c96570fec32c827896531464593c2d1087616fa592c0f701fa008a591c365012127a622e89e88a9f153c1e6413b821a17044bf813a936702c44d94185890e0612570c43315c12c860cb8022963f13340e74b1d86ca02ec0484b1b831a15dc13e4b19833e283227bc50309ee11b257ec43715f92c5e16285bc962b05d411782508d030efc2bc83d30d0216f2588c09d16212c4e28c85be9623025c0114b0f82ea071a586c22d04a92c2e2428314961315dc083827c960f04041f14b0589120c4a581c4a5034d2c061e280f095ff02f410c4afd8af216f257dc1f5090e062257cc17515ea2bde2d681f695eb05d41294af387820ffa578c32b08d92bbe02d802295db0cb408f840295d702840fd4873859e0b444394ae985a216f4573c97f02712b9615381f695c716042de4ae18af616f2328c6510d152b7e24581848cf30f8c1ef80410cf12b76083857704f52b6e0ca821895b312044fdc035030d19961a589fa863711fc332417182e2090418d4ad788fa2b5a528c575045a294254ec05b15392b5e24c853f0b52135254dc05b15352b5601d818682db08fc0b64ac5891a2b12569c2a90a9a08e2568c48d00862aaa567c48d00860c5a566c1e105512b2e27481e09593118c22a8574958f03740004ac580860c52508c04114212ab60e18aac80cf11fc0334a4f871a293a561c0e1141d05c61208170958311f42d484d288ef11e417c417188ee05c24e2c10104a90d7e1af84ea8bcf08b413d431b938a0a5a033c3470625011e25581a8804f1254023802701ba0c6c2f38066957f122c0c44abd845a0b6413d4abb881e100255cc2b913252ade0808986956b04540784ab3838a00d402a8aac956312040c34aaf878228ca539c49914e52ab624f8481155701ac0d481891316061a554c48d03112a9e2468186954b110451d4aa388820ff21c4c037069a02021c1c38308260e22550c5090a852a7e4db835d081e0e6254ec217094a26ba54dc2170cc12a6632d8448952f1124206865c952b0c641ce4a93845a0942548c4a903512a3e11a89f6951b07742364a8b882a10641cf41ad835a2a1a544c3dd062d2a1e2228142950b13a404481e0950711f424d85a509a92a061ae837e947f012c51f4a7f884a0f82531c5490b46298a53ec0fb01e129ee2228a7985b6050a53bc03708fe0c4a53ac08b014d29ce29f84d28f53126c2d282428f2b1e5408687a894af08cc0784a27890a)) (q (ReplayFast.packedGroup 6 0x1aa0b7c16f0fdd2b2e0468aca994b19441f74ca38792106a4bbc97719430abc1714c9f82ba058c1294af1873e0e741b18af0982f0b6c60b4ad5993a2b541284add88760b444c0897d15b93276128848b04a9326e2bb840695ef0d741cf852115ed2ee61168bb894630d745184c9984a6121c3ab4c978392073c02a89ae992b02cc574488784ca200c2e58886992710bc28285b6985b03f46164c91858a0b8a647c0fb04a932360e981e6991729941bf8c89807a283a443c147110d321e5038009141d32161678519041131f6215837e98eb111451d4c5b8952164a443c8870f812f460968250963306f44994acd811e0d8c5664af7873e149423684f5146312241bf4879877e0fce21c83f28eab281c00489f88e53047458c4247854e091c0fb418f84ca0ae406a818f02ea1ca416a81d515f2263c0fb82310a1a14442d68257144a28c410f8219003e2db2394c2b9031e05d42e58af70b8e21e4116833b04a22be42b085710b5e05840ec812d18e609ec0ce846d0eaa1644394898d059e110c4bf870a90f3063c06a817517a214442d68bdf04ae21e44c74bd182ea0ae45c581f715ca09440ec85610ae204c40e381cf093e27cc4d74af785720a8c1528af890f331f409881c6831f1f640c7898b031e075415c82d515ee051c2e380cb01aa262443c816304622f44252806b0026006463a8b6d157207dc053824713212f460ea82d514022f4422f8a3495ef0ae40bf8af717f521e612c887894431294297418f828e063a461cc090a5d221e166897f10b9074624f84d4831f1f040c785cb05ca221c11682b905a222a40c6880301662f34300861b03a122a621d82d1045a09e463982c78aee041c510418f84ba063c2e582c6831f172c2e3828d031d082e24d8c5b0b25063e16488c31152063c1054a778806015453b4c838a2a2c9a640c57915d131fe191839c98fb28c400989af0262127c0e7455d878e160c2ae8bdc98f713dc63ccbdb08d931de1ae8c62943f0b4421d8a1f164d220e12b847b0262073a43cc879051a220a63ac00900260ae40c081f703ea143c053425985a20962639c22d04ed31c605782a898df04bc0e34c6d97c62a1a0e8c1d1040931ae29f839c98d312ec2364c67815e281c0fd4c6592e2100a631c32118c311041cc4c3b888230ea62fc4a900b606a2458c28d10bd225602880810016034a443c887112922461e6841a911710e41688ae3021a287a443c8b110f221a6166897e858f221c448888b10d20b1c4bf4c5d859e2bf262dc45709a9091612282a884cb0994419420b81662f3428c820b0c01316602c80ae84b3075410c899b0162145412c862e98af01545484c2780aa01aa06bc8e3119e035c477426585c209924bfc519179a09664bf8b26844b089412c4c25886e2c4a60cc1d513592e7e16e89888a07140c5cf49ad85ba26b260bc58b025209ea0d3c67707fd06960d389a3034a017c2014c11831a09f2132cc251832099462982c501aa0b8c315898112fa305c412822d05b23042132cc53058a0b8c132862b045a260430b885d10061fbc5e6851903a61f04103818d1719099662982c505c618ac30b885d10061fbc412851903a609924d6c5291359306606a8c2717ea30946138c531831309e6128c53058a0b8c315861712fa26042e18c55045a309a62ac5c317f1314e15787ee984f217c40187ef15fa2f340e988570f822e346138a7a982f25f460b4c19858a035460c4c25984a170c2b3899110ba0ebc4244c218a2a3082612cc250ba9314621d87c0989f04b40a14c258a0e309407e80f705762fe461b8175044207dc37389f4984b2fe44c582bb17f208b4128817504aa15c42b080d51849313657b82569897110432c4c498ada311e08082568997132c1ab4c458ad605f412b4c438a1207e2620c32306a130fe2db8b53187b07745ed4c3b97ae0ffa61cc32106a130de42f8c35852a1f624c2c439130930ce01e80a4986316bc4c68b52985f05ec1284c2d82f6095a615c573175130a62d68256984f06340588204984b054c08c8b8d05b60aa413d84a903b227cc0d449fd93fa2e2c611c0fd04a130860588a3a983f09644de83e4868f0d1c1ce4c1d807a0f8260dc12b02653066171862b12fa209460bcae310ae3056605815298270c841ce4aef85460a9c5774c1197e61f0421d8add97362b7409b4c0f888a14a46074bff820208bc5ff4c0f81a228ea606c16317b126ce59389b30c5d302e08d8142981307641544c07857206042b58252979b10ec5e6426584ca081a536c11714d93016190835698070144040420b8c36082a600c1810ad6095a5ffc11116012f8e0668be297fb0b3409c4a35819e28d2065c22f1311031606580c497f705fc07e8256977b02cc1668bbc976f105c5db4bf990be0a2c4124bf787b609525fac15317e704640a14bc588562f125f8c98305c52fbe17f838297db095c5f5caa707c92fa608d815297cf138c0fb4be585720a9c12281f497c7031c0114be189a216aa0e8c1d105512a3615382a115192f7e15382a104a50316062802296c70bcc5b14bdd846215523abc25304aa00fc0c347558eaa1d5c2364bdb86c613aa5ecc22f00452ec621582ff17620f7a5ebc41907312f4610d8bd1043d2f5601e8358951b265454682a897a700ec5074bd180b601aa5e7c23105512f3605981388cd7) (q (ReplayFast.packedGroup 6 0x95a6b2cd330a85358e23e848104a5358620f8b50991710bc6454d5f88fe0c526aec1391307260c6504d5b858a17fa6acc2d305aa268a6abc421083e21120fec04303f9091e15c82469aab2d443b14d53801e00446a8c2bb16a616da68fc40f1a3d353e3e487dd18ba1f5a6a6c43313b5352e0a9813f1a5a2654695437f885e0dfa448c22f112135262088bdc9a8f13fc2828316912308c444841cb82ba057c0e54d3582ba34d26a2c17b039d350e3a880ac8e2f22a43a146f58dea344c38b4d41813e008a53ec22f14f927ee24389fa956b08bc55a4d3f87aa293a69ec2c305c534ee2b189f69a73002c00480d29a370eb445a4c8f8ac6323a5e4c2b91791219e68d89491262233c1a288669a6f340458780ac9a6b057c0e34a3d947a0e62432cd1b10c934ce242830e978f03ac077813290cf06e4433487d890a2f1a022c49d0cae293c26c83c908b61204022802290cb219443e886b0516218a022c0fd008934c602b8035010117ee21a85fb026d34be21884489a5b04f40994d2b81fa34aa3bfc3b3074a1dfa695c0f717c507f615c803d008207f2499cd2b126606fc4644d2b836a06dc4684d2981ee03f451a4d27959e2b641a84d2582360ffa691c351026603f418b4027928a25344718027119d348602c805b18e534662678d19039d2f664ca8bd90551347e20983989a3b016402881329a372d9c68982cd0592224a68ccacf06b1345e4a588e303ca249a68ac949119e0cf44a2487d852a0a2443d4877859a2d9a432c86510fa0a3443b488d875a2232689c43505862d2a688c4190745343e21883ee9a1b005400481048ad3156c2b449cb86ba02844e54b1b873e106c1e1852c8b8310ec4c0897d0c2e04dc2e08207020e2c6a50cc1d3040d0616553818514320e0a504c9e509322822134c5190876089c165829b03a61a142fe82688c330654061821884d318642e08269040d342e08e819f04f927ce4e78a2e802f005c4f9846c9a13017c4d7426f9426062c243837e81db09bc0764d078036005406949e7931a279a4f9c9f3003e034a682c395069d340e0e481c700fe134a480c241047e2402076c0ed19fd34060bd8077038d33fe2a8823899fb10b41ef4acb82262b2a67dc56d13892f361678bcc95530b645544cf988822e72134c269026d33de15682e299eb0f1c20d45838b060f1c1fe4cf3894e279a14dc1d305620a6a64bc453090e325a678c5870656100a163c2d9032a0b4421d8b97058e09e2673c17719cd33be15e82a899db03bc20d4ceb891215d2634c4c518d133a62448a50802f007400b80d299cf028c0fa4ce58aa60f2411c4ce3857a1444441899099c308d413c4cdf832a0b6412c4a6b881e29aa66ec19505b2266a11bc2370551336e00d800d014d239e4c0897d11cd33662b2899099af04645434cd582ba057c0e44cd382ee028c0fc4cd18062029a667c23304f5333603f8132999715242c94cc9885e14145324cc7885e14141ae8c8a998b126c13e4ca9930622a2268c4d103992cc616c81951952180c3458b9b164e15dc28a8b3099530b4421d862f026e02c40838c2f95b60a9c5cb4acb84662e5a108c21115952ece0c682069643121c5904b5d84660aa2590c03503112aa64c0897d15ba0a9c4734a298b1604841f48047080526ce09084411451239e16889b291530b245d9488780862aa22b4c56908d9220e0fd81f700762afa3a8c03b00720942132c2af03d105be0b782648e7b0aec64c85b68e17010412844ef857600445a9821b84aa00fc129416f910e0b5415d88a902de08b45cb8195025e04b4090827916ba063e3d4825482df03540c78887057622a416a85cb028e05bc2d68c2d043613bc4ca85b30e7a0a9c117870b16411cf644382bb11520b542e581470b8e05bc2d68c2d043626542d98255055204b409880f703b6220c385c70b0e7a222c3a84883804628d40cb8065043a0734251832509a513be16a8ca9185e308c5078bcf16da086210dc17d110505be0c7821b01262b540b7421b910e063c06a84ef085e239c0b182a706ba086c17789a11847007c00880a484370aec2db85710ac214b410d8199187d239e15d8887031e03544738ad5885e2992473cc2f055122c60bd8c2289df063c3f7818f01aa02ac42e84ef11cd22a60c782bb116208b445485ad1931239621d82d1026d22a60c7888705760b54458822d028e23943e0816f085e16dc454815f034228b43738b5291cb03540c7888705760b544588ad5045a33042e385cb198a10bc2db8571118a23943ec4ad5845a2b5407e812d014a283413d81db145d331606a818f0156238a277c4ef109122c62e388b091cb06d40df88e103a22392661c2bb0ae610b42db4b9585a22e52660c131197d18be168862e91631f644588824997f061c01a8250805f0cc401747518ea211044c64cbd8a5228ea65dcbcf08d932e61938356996f120423e8256996b0c840d3c441034d32c60688cb099671454058821c996314a410e4b2d965a0872657c2ff13492c8e0ed8b22995b05840af821a995728d46554ae7964e0b4421d8ae6830f094464e8186964328d410c8b23164114b6295852d08d932a665482d50566283c617821e8247049c0918022995708745ab819f0045099e165843b1736099c09b4ca9807200ec12b4c2f854e076c0528039185d329e10f8219094a) (ReplayFast.packedGroup 6 0x31ec15d8127028a1c1c1248d57037208b416f80b1017e02ec07080270882048425c8c3b06422dd4099830f01fa008c0af8c9f1a6a1bd40228932804f049c3838249037208b416f80bf01c20aec013850703f207ec2a1817f054a2ab413b8a71025a063a013c1270e0e09240dc822d05be02fc07080bb018602c46ab8145057607842a180271a6a346445886571a3e35842ab87a9060a04cc12881130386008c4e382bf0df50c16219822d01e603dc096802304f60afc3404027857608b46b187570ac216bc013838d165d07860588d57057613cc2d681e1193e326412a8c2d055203dc15f86fb00450b7e15d80e50ea20c14056869705bd0c1646585070a850b7e15d8751073a0bc453580ad003a022416f8541093a2f6c6a842df873a0bc415d85430b5a32641828659039909261ae850506fe10bc532809f0a8611fc0708347062906e609387070ce606e42a08249097634d468c82df017e02ec07089af1a0211f42208b75004612e607b8ab488fb195c01342df873a29ac07282f1134635442758d36849306e438381271aae31ec33981450492219446542498372150463d8127028a1c1c33982df057609242208b7508fa0c8463184b909862fdc2b18acc88fb11045ba8b4305760c3c33d80bb01c201146b08d1f093a136465b8d6301fa3032022c44116ea11f42d784d9008a126c51e42498372150438381271aae31ec0a2867305be0aec43384b909862bc405f82491ac21d5c2078b750ac5092615d85610b5e2d2c117824918352d2e5668b2f1a4e2f446914b2f8726293c32483cd01d703ac0994af1873a039417885631a86022415448678cf6219605888648cf70e74535849d0cf635820dccc7b024e0514383867305be0aec2a184f30b5a141c0dc81cd185a268c1ce80bf017607844d7845f17b106e615d85430b5a327c27f850709e6355c3ab8231037211040d28b7515e211b4058832b0e1f0d5c43341b98576150c27f85ad0a0e1d5c118822f0b660f340dc835716d6293c18241b9861e06e40588b2f10cd06e61ce89a3037119ce15d80c3043a0e7453580e5165a057c25582f1187e150428285ad0a0e0c146168659015a006c3394707824e04042b9842d07ca0f8c1e28a8b017e02ec4e182568df710cc2248b4b0cb61c1c37d870f1a8f25f462e4bd789362f5a688c4210fa531ee0a581268d031b7437986810dc513ae1b1808909d521de059887698f3196c4be8b2697fb224c445889c874711041d14bb781662ff2339c2f117420cb433948cb857215046358cc70a7e29ac24e854105e2232c5db8d5097ef31ac1ab4ae588820ffa4a3c4151a2122160098009014921f61618ca0824f049c435c4471afd158e0b185628eff2e84197471f86fa21f234bc3651741158e153823118f10c162828c7f1a8d06b60ef84ea83030ae46638ae504aa06044424127835a35e434b853f10d614a429281ad1746049c49983050a7a28c43bf43058d2e06b415c853d198e14fc222835906ae2dac1c5871f060a2e9c118856317ed1c7e34b853f035a14f4292852106b2111415c8cc70e3e30c42178d4a9287250c19b894696c725240df88ce960f15ac58341fd83fa0c42583c181091d233623681d918f51a5e0d68d7910d60e744358445035a232c51d8697061e2e8c55886530371232e28382b9093a0e7c663841306c61c7a34bc86b088a28ec0d68c7f073e104c1b1836505721114283871f1aa6029c6be466b91a2232c19a88cc87f7114c19741ad835a21ac2228cc30ae610b429e839f08322c1a0d6c86b0d2e19ac29e8445073e10645b1839d0b5a35a40af84ab00c606b45aa83fb17b935a643586970cd6111429e8a3b0a8207346b9466b8a7a111451d8b630a8231fc1ac85ad0cd5351e1ac866b8576351c567800f008219ac5aa4d61857616da66bc62b12fa16ea581c433162d2ac616d8cd68d2f170c34b49ef86ca0e6a4c6c2a3053a094a093cb0303520b6c0938a86910b08c45d3469790d61a5c69a88850a7e14a42928521039a2eb42228c310e3e104432582f100c627bc0d68a0317b9221634b8d35088a21ac1cf839d0a86104c1b1849d0e3f0aec44246978d2e148429285290a7e1114435871f085e192c055804701ae35a238fc2bb131a16dc2b88561186227bc0b0893317721c7a34bc44510d60e7c1ce854308260d8c24e844510d60aec6b08d530b6e2ac46188d7501ae1a5a518c2bb0a4214941ae842f19260dfc5188d530629221661885b6837308744a688cf1282252447789310686080c0dc88849ac328ec1cf839d06c60d9424e8d530151352e5678ae490d7352c29e85250a420e5c43582b9198e14fc5d18a9b12660e546188c9306ae1dfa663c15d1aed1c7e390871f1ac21c52435c5cb088e054c15d8d4b04220e5429f8bb9153a331c0e683571ae5218e4358b5110c52a4602d8a909aff172c0a94d7d82ba05840fa47778eee2d443bc4a7d878a29f26bdc4210ed134ee1188d3a9af3141c66144078b26101a6bbc16103ed22de210841f116d35d646781bb124d35ce499877e9ae32b141c14ab587922ad26b7c2c1194135b63b2875d1ad70abc6484d6992661d6a548cb2f1522179a3d1c421083e1e8a6a5c5cb0576111c0a9844516ea352a6b3c12118e52f5e5eb8406911b0ecc1d688388eff1dfc446877c861f26f418785d90912)))) (q (q (ReplayFast.packedGroup 6 0x80c4ad45d18d4a052c2e8846508be11641788469028e005c37986ad0d261aec0598ae918d623d2352c5d105de1a5417882f3140202c40a386f30d5a2ba42bc839908821b8a351c92903762342333c66703622c6210ec0c304390bbe0a5869505de1a8c1788c23153d1a8e46b813b0dce0f3c2e586a48d371b7438c85810ea51a5649f869b0f521c04351869511121d2a34ac6950d4614a428a8421074a21cc01346a3879e1a6e28a86d90d2a1c0435185290d360b3c21080268db30eb436c870190c61a52376c2c105c51b762bd87188d2b1a5444486d305e20bbc3d046958a2a119422f852f0dba1a54376813b0dce10cc593868b0c5204ec37388670d021122376c13b0dce10cc44482f105e60bbc38687030e020d3c16284ad0b7e1a242f18539075613b41bf87048d2b052c44486d305e20bbc34a83508dbb0bc4179844501a20e6a34ac13b0dce04bc0a186ed0dba1a5427581e08dbb04ec1db86e68d4b1b7435283ad0e9d1e863d083508e571cac35247a188be116417882ef0f420d3a36ec3ab13851a0620f86dc8caf1a041d58656950b31bc13b4a4585b62eaa51ec56d175d218e217886287cf04041f34a318a0e2cea4f5c56713bb0aec12a43e785de0bd42b9842d07cd276e2218d24938b10b41f049c3876e1a8a4e0c2cf004d266e1628d4c8d8f1b1c57186e2927f04ec373486385e60bbc59a413b827624fc29f886292a307140c449438292034a09dc8d710c610fc17882f30736117c232852f042e034428a80b105de0d4449f84590f42169c097886504fa1ab4371813b0d8d24fe17882ef069e235e44486d28e571c34059872a8cd719ac4a248d5887a0ffa465c2d513d5224e16a899a91130bc44a282ef06662502433c56505de0bd467e486585e20bd45514863887e2dd23d4c2f105e61114060839a8f4301fc26a43cf85de0bc403e835083230f3c0c8479f80622f52335c95107da2452124c2490cd51dfe2b985ae8eaf0f8458283e28e7f168444447398b4205c22dcc4a70b711c861788cf2849f010c127471d893a073238cc7390af21cfa387c055006a070404044f18912191a0f2c53309be07942784707883e2e4a104c2c105c60a6410446fb86ba270237ac04107a300dc09942f785ee0f42209c41908260f7a34bc43d15e51a0634087a1074a1e92340c3b3075a22ea33dc42b07bd195e1d883b70f3d191e21289868b5f08b44e2456f846214b457745638ace3582279c3c106422b9417f812f06a113ae2d784f3083e1dac34786931af610742b1876707621dc42828a810616195c3ac864709d611042b7876c8ce7170c3b944eb86ba13ac1cc4657888a13ac52e46478d1e1a4c5748b9b01621a341ce85e5174e157c6498991056e35b22d7c4f3083e1dac6bd85af0a0a1dc41d8876705fe195c3b9864716fe1db232bc4bd069d191e2bc864709320e7452e80b115d21d62323c2ff069d16be279841f0ed635ec20e835d15020bfc3b383b10ee214941cc839d14ba110405887590eda2ba42b7c5c30af21dca279cd7b09e615bc24e83230ece0ec43b885050a8515be279841f0ed61a3c3498d7b083a158c3b383b10ee214145328a81061615bc4c8855f119915be1ae8c8b110a0cf22b1c68f0d260bfc540850b09f211b44ef8bc089e735ec1ae841f0ed61a3c349841d09460e44275877107621d9c17f8a810a1613e423683c3083513ae1ae85050a422a044ef830b19262e9c14f89e713ed123e27c835e88fb142c2b785b6868f0b4457e434380b62d9219ec77f07390c3e1678d4c8493250c1a1833d127d08460808c2a83970324591419b8a5630f20c7c43b1691060615c8af880c30184595417b860e29f401141278596224a013c43313ba112200fc8d5067e235a00cc0270a7e006400f8ba3153624cc15c853d198e049c1ca8357017602fc6618a3104922c940c0401f824e009c29f8019072a0d5c1cb80bb017e03040588211003e072c0e681cf153a05ec116818f0046170c0cd41c3824229120cdc46905ea14a429e86470576330c51883fd1aae1bec15f82a8803f009c29f8019153624cc093839506ae0e5c05d80bf018202c429085250a5214f40a58cc31462355c387822d031e1bd415d8c3109de2d843ab4019804e049c07280190a7e073c0bd852917462a145d681cd03961484292853d0386066c0c7801f015a270c16fc35d06fd007e15d801f1aa211b45a98a2f1a91070e29e8cc30a4a14a44d189af17ee28c402240198b8600620d4c1010ada2fac6244019824e009c07281450a421494294853f0a7a14546618019126610cc0d48097014202746ab81c3031e112428a865b12fa0b7c59386f685bf196c4be82bb198e148429285291aa2008c325832d1a9d060615d8cc70a4214940c041a9804e14fc29e85290a4a148400c893319860aec0d4835d06fe324c51882ef06ae0c845a98a6313b21c820d4c127004e03942948a85028a14fc29e85250a420064499843319860aec6ab81a900160b7c1168187055204b415f827d0aee276a16fcd570a2a070e21981c310c506a615d8d43015a0a8c16f401982be06a402380190c963542182c29d04f50b7e15d8011001e00f401d8b53091e32ea124c719074a1c720f0c435038731e4224418196a606020dcc17f04a1063e07b81130265009e2e18026808b004c00480ac804f) (ReplayFast.packedGroup 6 0x8cc0898a0c8cfb0af42888aea88cf028462142638cfa23a20a0c2bd1461007600e82bd132a0b9423384610d420b7416d8141027e098c354852f0d4d1aa600e82bd0a0e331a131c2630e8a05bc39882830e75058620c838b07f9007606a800f003a02940b041b3803205ba0b0c161132a16d456a81b282c31aa40b081b305ba050409f846708c214bc51d46a9999206ca0b0c1610d43098c4dd423f91da1cbc144872c836709440d981310d4208fc36a815f02ba237c0d888e0847f0574388871b0e26025446f823f11b11a860b1815d148d06ce12886d503661aba140c3210e95098e0a485cd0b92171406a82810e8e1d2437f82d10d42098c5cd8ae90d1602c430188e5020e1aa438b886706420ed43a046a982be058c506426382be058c2bb857b0af21cdc131874285030b142e480d505021ba44784281858a17140af81630dde23c421d82810d16180c09b810705162834361428182be058c57e8b9b0dbe15dc2bd86c304c7048416c828082c305840ae82b703ea098a350c7270d421d1c4bf86fe8d4f28ec1d683b70e991a760a685d48d33146450f468f82be058c5c645fd886a1c622d2c62f19662c9a235c4330b7d0b5e45683cc84a3057c0b1815d1a6a0b5c09888f5025e11ac2d28b8d150a09f446b829d0aee09442fe86f9057e3284315897d17362c0c47887088bfb1a9c148869c8b4b1bbc14586c288d7098c36542d799aa169c69a815f025e09f413086c284c7244416b8263053a058c0ae825304a204b42fe815f04c2169466a86670d5d098e2fe82d712220b4c14e846108d6058c0ae859317a2057c130c26304c117f616b891105a60a740b1815d0bfa1c5412881311a6917f62fe815d124d17f60d8815f12610b5e48882d70d521adc48882d30d7a1b0c0a58911057e089c35985fd179a1a3c34c46b392220afc14d86b28d6f244416a86b68d1f089c14d85fd179a052c347491182c2058c462c2b7055106ce0af815d11c223140d988de84f3169c13c48f580f634d2478c1490d511b5635980950da923b6142828f0e6d1c5e38b87368dd31ba4347897f0d6d0fa609083e891af11840af846b0b2209f2391c5a709a91be62bb815f02c62e3437c8121141a325439148cd853a09da463c07702ee071a351c573156d1a4e217848f0b6e11ec2364247843e1a4c10c417f82fe1a8c12381f31851091e16a817f131626240ea897b1716091c01d8991029627e40538ca682ff262c16a898903aa0acc4c781f502fe231c37380c9194d231e15981d503ea0b5455c8487179e26542968a0100b6224a351c1d505660b543518be505511a8e16a81d505661a8c122897a8d47262c16a81d5119a114c2878a2504321a8c035814b014d1a8e466847b02622e8a0dfc6a3037a06fc46348cd85aa2624159899500720042062c21f195a0312053c0130012029a456c441064223a2444c1c1184d21ce1618bf1176d123e0ee848e90cf069c1ce81070a2a287a432c4310e31218e21a8bb68f5310bc23e84450df60f0c1ae839f11d21ea425183d50b6d1ea61ae839f11d2128c63e47a186422b92178c1d5134e08644c982f103e91d4e17f88ac83db07b40f882a884c7098c12f893484c3245c13089108e9f01e403980228e9719dc50e472b8ae6261a341c4990d05128e27184a308d91c6620f84488e1b10ec168898112fa18bc2df80b10a2a2df2382c43d14dd1c0e089811d05e915be01d81ef049a2cfa008c0110add05ee008817a8e0300445e446f780222332379c0111aa11b9e0088c0c8dc7004469546dd802234a236cc01117b11b4e0088b1a8ad300442b441238022048a367c01114d91b1e0088caa8a5b004429646c180222bda35dc011174d1ab60088c6c8d4b004451a469b80222f8a062c01101891a560088a8c8d2700445b644f7802213da291c0110a45162600885888d0300444d445f780222d5227ac01109e9179e0088b528ba3004458844b1802227d2249c01113bd11b6008846c80470044011432f806e015c1a4832f080a2dfc1894469806a2542232c0391585117e0188a0e88b3124c2fb43e7802234d463443cf802207ec0fb808713690e8e15382a104a10bd600880991a810bce38f8ceb0b6d0bc6008848716d9080e101837306de23aa101c8ed06e22582008c88900221b4a09dc2ad0bfd004609d820300220f3c0a9420385e2080c17986f305220f9c36042f390ce0bc6101814905e20b1437386811726353432d86630aee25f42f286c705b604642f38cf70d810bc617882f513b50bbe2bc8b1684071b3c008c14b0d26171c00886f280430b4c2f3401788662c4a008c59b05de1a540088577002e008466e88650d35008622f85d108b2166c26a89d8802f051c09d86e70ba2117c232846908b2005c47783b70e5500462cd846508be116423481470022005c35d86ad01661a94478401184060bbc15a869505aa28040ea82f319ba0aa4010801108d208e44c78b8b0a2227e2179c69505de280405881470b36174417989b108be0bc423482f515ca1642179c45f08b2166c26a82f307462ba438643a38962255a179cae90ded080e0a3820308be119423484590d2a0bbc44980170b360bc417983a28d4b1a5422f82f105e611a41d1c3a30b21080e177869508ca117c22c8469028e224c00b86a5040623c2352c69505de224c35d4203926a)) (q (ReplayFast.packedGroup 6 0xeb442346d1845a2e7c558811905b62a445c646cd90ae21641db876c88a30ab4409416b89ea087a0b4c16902d61142003c25b000d13ee28684fb02bd19fe0518b8e8bbf0c341f244518bbe11422edc3011501030606085da800f03040034451818211420d5c0c10355177e06085de8baf03042eb450388ee2c2c4dc40cb88ee19fc4dc40c585ba142415c81d50a062ae45e780a308c2032c062467f9a722c2a2cbca8b078a13d2054c79f0152165c33f46c58a122fba35fc23503d91ae660882048d6b11b436e42e78ae60aec17384930d5d1ac61628979162507fe0ff899084cf141c2228991085e33241ae837f0c3a12244e980a30a461a7c18a832314b9060e168898112fa099c312403f83062b7c01f46ab845a0b1a152c2a515b91a462b386d28ab308d42ac4655812613b45324605878233e22cdc2c512ee2c4a2bec35d13c10fc65a68ba085db0c842df85bd0a2a15dc39942eb865a2b92174c32304a5030606086e10b361b941748421083e1b5c5bf86da85d3166c372843305d503062cd86e508620bac2cd86e508620bb417486fb0d221c0c36680c1020e0fc432a860512ea1aaa060c6fb0d22166c37282ed05d2030468786550bca1aac38186bf0d99030638186cd0df6166c372841f0db6108436b841d086215dc35886eb0afa1bc42b289910d6a0b1436880c10d8a21f42d5862b130225f409c80170b7e02c435c851516662a2c1ce831b07bd15f638186cd0b361b9420f86db0afa1d0a355c1450d551c0e37d814b0d211bee2cd86e50e061b342e586fa8e07166c37286b10df70edc37546b187d6170c35886f08d7f166c372841f0db6108436b84310e060b0c36286f90d7e0a4437885651322328435a46d1886e0bb41748581194a2b8a175c2ed05d62a5a367c6fb078a124a328c34d12c90fee02b83fb0809030635586910d8a11140608a788b37166c32846b18e8e1b822cdc1490d56172437586cf0dae1d04368859b0d611d2601e86328da3171437846cf8d9e1b440a683a90d211b3e0a486cf0d551d1e16282ed05d210dc2bc8ca515f90c261908ae51876069c1e383c90a7e3414291830909251d1617f8bc502c6142c5e084a28d9f1d042e486eb0d9e171432886b190d21c34315887d0de20a5414586b50d721ac466f86c48d9f1b3c36b4741829a1a42367c5cd0b8a1cdc21d87410d0a1b3c21186e10d9a1bc436d888b0e870a4436286f90d7d1d0637083470de11cde21d82d10e6b1c84058813915d2180c2bb868b19060c84399ca4318c51cb603e81328e4b0d841cb47218642219a381c2ed05d204341f886550c0a22a21f9c57d059204341f94651829e1b32204c4090ca20d1a37ec44315e51bce15989f08ddf129c19746e382f213140e746dd83aa0a7c11981f7132600ec01146d3845a2772367c2eb05da1032204c40b081215e41f744138856159420983df18fa0f0c365c4f902bd1b0e21485b68d83263463946bb887e296a178c49b0b4e134a00ec01d05e11abe00e87a88d5b00743a746a5803a1c0a251c01d09450f3e00e83ce85eb007417a45b9803a16e2008c01d002105ee00e817a8d3f0074361469b803a1bca34cc01d13cd1a3e00e86e28d03007436e45f7803a1b4a2b4c01d0ad1179e00e87208247007409145d1803a1b3a296c01d0a59162600e86c08a47007435d44f7803a1ab227ac01d0d49124e00e869a88db007427b4461803a148a22dc01d0b110e5e00e868084f300742fb4253803a13d2128c01d0bcd08fe00e85d082c70074249415f803a11b2011c01d0045057600e84e309420e5c4f3401d84a60aec129829d04a20b840af801d02ba199c0b18295051e08fc13c873484a709440af801d02ba199c0b1845b04a616a414a86ee88b7094400e87370b8609440af801d02ba199c0d7846108b6058c26a85a70b520a3c14482530e661cb44ca868f05b209f437e8725020e1a62128c7410d9507265e28419195d00763578251057a1abc1288cc70d5e118422d815f02ba07240e388f50a8204bc68185a704fa098400e869e8e830b94488473b83a6321239bc28f052a1cd2397c97d130210ec39781368e63041c64d472f96122e6a395c179167500fe553803f07c91c9e21785b68e37015401a848b15551c5e138826b05511c5611980f088d311a456c848102ba199424e834b09ae13642ae86c28e27018c556460996fe1962239c585046a09ea1b9c3c30df507960f781eb145d00a61b98473005218240f24711910e0e0a178c2d903aa08640cf82bd05e22d742e842f1857a0b640ea89cd05e11a4e688841f0d261f52363c51515491a4e1708692882f0b643634161882e0582384c42d0e550bbe21982ee832300b40c8461985b2186237fc2d3138d1be615d877e88fb10bc23e4695854a1a52234c48108d11bde27e8bbe8b830b3c2e046c7995a1b1a0fecd3303f91b0e35d86f689df11ec64b400f801e13ba353c231191d1a4e16184090d5e1a9c315898112fa04dc09c8b7f020e02c43eb88a90f9a1be42e185650fb630945938b9b0f9214542bb82d9044609ec2d581a1053e08d434946a78dfe1f7435389910ae61b0a37fc56513221a9a37cc7dd068e1f5a2aac2350aa91ba61e087a08dbf110465e46d5955218aa361c2910f951af61db87da8d6f196c359c97d068d1aa62e381528d4f1f1c43e87ce8d43) (q (ReplayFast.packedGroup 6 0x124e26481750925261e19084030f4228ac4a3497f932210bc2888633150125ee0ba83a289df268c277438781e2172c1c349618642192a4adc4a707f9245e1a88357007a1c562648316824b049438a471d935e2442277c71d12210e1e07882e50b060ad4220888f06420cac196865706ba28ec4ad8387024201dc09887150f3d0e1e515838700621e7c1e48b38870f28ac48b84ef065e04bc1c3495b81ae028c3cf842f1945223e220839d0736290c1b1888e92a316342aa492989c614ba48bc1f903f605d40bb81790962124c59c4911839a24a40e34481839a071c2408a72914312c41e7488f894214ba01dc99f007607da3d4c07f09a106d646781b512611e9e4a481b712611e4e2088a648f0f0cac24c841918c11dfe27e8bc48e97016c02881cc8dfb075415a8afb133d1bbe11b815e8da3051c07846a389262872347c079064232d422089ef0de117f60e685b9839e110419088ad06aa2b3c1e08af3140628722d1c0351a62020408f81a68b07171c078456b894e106a287ca0700b21d2a27bc1fb090e07d2260c9cd09f9129e67282a889270f1c6728c0902bd0e161db83ad11410c2609284b10e2d06e64d185a7093e3424201413f876e0eb444741298d5a34b2078c0f1088e3052078c385122e35e448b83850032110425c81290b86141c1848d57027e1e1c3ce82cf0a1e2d4401385770f26145407881b9024209f43728047112a297a184c50706ba33244c8837f0146026c3568632827f0e1422389170b8604a40a9813f0efd0bb621686a283fb328c27a41b9857205d44fe4129837204a40fe857709d6266a0fec44702a6046c48b84b91436100c1e3832d0656168c2494129888e054c0fe8917025217f40fe8917088e054c09485d48597129c24d835683fb111c0dc81fd02a613ac48b80f105da15dc16542ed8a0e046c50d887f08060f1c6b0832b0ae21a7a0fec587122e111c0a9858302361574678869f098215ac18481fc8373245c22382ed037210ac1e085b902a506e62238153122e0bb427b81b90bfb03c41e082b9027e040408d8a1b0dfa129c2c98ccb0462307a2dcc4430f4e0f04080811b1436269452685b90df913de2c381b9888e054c176891702530f040808a3d0236286c60086fd0dde04ca078ca7b0d1e0ae411682db025203c40dc84f685db111c0a982ed04ce17f2176c44705da054a09fc3211816046c5d289db196a30ec2018c5f078e04fc6b3899685db2234176891706420ae408d89db122210441168a7b0da222c43d445fd8b0e0bb64ad85fd12a20b1417644bd897a16aa176c65b12fa10cc17649518b86195a2fec917088e25444b085fd1aae264463b85710ac21754292869e8bfb254448b897b12fe0edc4c385fd0a1231dc2908525131310bc34d45fd8bfa1f0a4c3c7bd086a11224bfc97b076e1c1c133885292f70eb4383884492c3245c4abc3ad0f560edc2e1884a92a3254420f83b31075254622483ad076610d44a887b9076e099c4ab495b8f56245a4abc3b3108125461d98838927f107c41749298902134a48bc9d1070a099c223891702a500ee01d89f8922f245c49489358eca1d84148877292530e14446811b0611245e2e1838491db25e458b48e1930225f43178c21164d1836579832b065a10b420d8163885a0d8c1b28163072e0f8a2d1c41109fa028c532449389261e7a1c2c8ed088e23842ea85a3080633c422085a308020f1c27e887f15ea0d74196860d0f3e13d43d48a070709168e2d18990870f21fc2008387078e13f2306c0a306ba1104288899113420f6430649118f420f1c1908403132e30ea47ac3ad076e212a478c321187523b622385d50b07195c2c188e1888e2fa22c3c4470ba912f615e84bd0b5223822c1c2bd064211042c187a1080610442d1858711c313ec2db479f8f3e026c01148df88fe0c5a46cc1d903f51e661d587988dcb0c8437248d782ea25ea454c23908ba01aa442c2ad142d0b2e6a6899b05961e4a43fc4111575219e229849b062e0d52287c99b061e1e1a27ec50f09fa057a3cfc79f00451eae2b3899087030e045c383848e0308b42c78700824f0b1416781268f53124c1e48a4f15c9131e25e84c702bd1e9e5ad86f68f3f12c4492477f8766346a3a7c94715c91d360908abc8e970cb4201474782ea01c459e47438f421bc608f86f08e83141c4c947338642070a392c23319dd1306236869f09822c1a381c1d503e91bee20f842110fd1bc608a802286530ca41a846eb8f4e0eac3d546e5942a047c61d46dd818a173442b80c50eda172c1db88588db7298c68583ce87470e8c62646d782ea263c0fc85ad17bd1b360ca8ce08917322454040c5818a1724245445b89f2116a245c8590eda031436b88310916171442d87bf0db61c3431586cc8db7200443487be8daf216442383af0ed91b3643e87ed05160a5436e882289170524062c0c510ad11461ae861d0b1103160a980c50d9a1b5c418843308a107265f78bc5039222143924451858a14142178a65088a2a0401e8a0f1476145429285210b7e1a6c34684511775031636686d710621db424580c502a5122e21982670916107c40087bf109e21cc6bc84508917200436d87be818b26440a0848b057a14144c9803b03aa031416e8abf19de2e442a684610dc31bdc0af46dd99be1f5a36bc6d70ed91b6e0598d128daf) (ReplayFast.packedGroup 6 0x51c27582bf034a02bc09082e5034a011c15a8115070e1b9215fc0f105ca051c02e84eb00b20ad42c180af03720c84105893300e604bc03c87a1080610441e383c904720d4c515420b8642110402c8a0904721e841fe8121041508e620c8c62815f1e043bd80af0ee906e6078858300b2017426d875b1266199c1c385a2833b00dc18b4179920e06dc47d4115834a2d8c1a18b6500be1b92076c519138102be28c81e080b71df41d8878080b303c402c81b9022a02bc169805b00fe0ad40a380ed0dad02be08a81b900b203c4057807f05ca0ad463b8a9d1456071c0e6817902ea12fc35140af8f522a7463b405b856a0b4c11c83e900b6067463380af0d7e13f211cc58b027a305c13e8473054e08cc02d819d19ce124a0dcc059115a045602c8b7f0a22334c4bf405981e20ad4368805905a606e469c81150472016c4f983090a4d08e603f81c7039a05e425f8755057d045636881b901e20ad402c82d3022a067402d89cf18ce273427d4115837203c415a805905a61b4408a80510c7a292c50384f70b1e0afa08ac059038e07340bc8114837306e407880590472195c15a82d306420484372423981e201640e381cd02f208e408a42bf857e16340af84fb11b10afe6708a710d1d08e60e684bf09a2071c0bc8321130e0d8c37185fc822b0bc452540598da203c415a81151a0e016402d89cf18ce281c05789af131e117411c82e503d9016602c80f1022a1b4431e8051140e263c15a80af01a6023c63384411a0e017424084dd142a117428a82390dc607b43d182bf004d1206069808f01e20ad419584ee80b3071c0e68175090212fc02c44ef8882319c27d85b319e9016636881150642110407884dd00b234743748d0c89bb0ad4633892914291206368811501e2171c38e4115822a06e603f8656822b120407884dd022a06e42dc44dd81e212042688114890303c422084811346192c33b839d16b62882240c5c70902137206dc8ef01b6233a22cc1b708b1047e08f82ea89bb13bc1ce44a78ad6100a252c4c502bd07d627184990a7502be0578a0703e90e3e0ec8be682c30b4c4e6405d81e201740b0823702fe0b5415a838f11261bdc0ea8ce303aa137467381990dde13d21c7c0f100ba058411b817f03aa0ad42178ce319ce07f6220838f03f9101e0cf86b5055108de465817f03aa11041ae867f085e338c65181970f3d0586078805d05aa075415a8161024227340e7823709f600ea11bc05d01e205840ea8adb02ef232c09081cf056a0b544e6817f09f628bc441887f0b6d0586078805d02c200ec16a81d50b06032667785b3056a05fc0ea82d5094e1104527841b071e224c06489f9001a33fc1fe40c9819e0324220817f05aa075415a81f502ee13d437e86f1046e0664203416181e20174500852901e2017416a81d519de280446584a5056a05fc253852b088216cc27d841b0aa20582295c05d01e20b540ea82b50e96029c6538a010a5633bc46584a50e56057c2a685b712c2195a3a5ca01119612940ea82b503ea222406b41cf8342073a0bbc00d02ee22a201dc1d5056a00ea35ac23503421ad2372c4030e9e09b425488c28dc710b4557468f89f607ea1a9c9710962282c52885b6864f0f044e241b3864e126c201413f86ae0d4423f89e480bb1b8c078805d027e0d4c02881b286a7017434786e2827f03c4371805d0642110415a870100a2051c09f41b388820ad40a386e50a7a319a09fc12f142a3194633405d81e21b8c190805d088e04fc3a581b306a614fc22081470dc90d4e1a98887037d1d2e3a580f10dc60c8402e8867076e0eb40a38d3911020d5c61c8b4711bd04fe07885cb0dc6017409f8867864231dc4c88ad706ad1d5e4f288f08e971b8c1908bf70e011b8e07885cb0cae14445c78991085e2a040518b7f0c650e1e0a3889480bb03c415a82e5070e01740288147025e341c31e8c67140e263c0fa81c10dc6273413e858f09f51b8e2538756839f163c13e405d870e03c41728583056a111c02e83c1028e03b437181b30e96073c090888e8e97133c60241cf9a0e34e41e08b7f06261d5c0968c5915a60f92076c14707820ad4076812113660bac2c6858f09f6319a076c14707820b9415a871d0f42287402c8c5918ce281c0e7898f01da07b2249c4fd114101761c380f105ca160c15a8493028e110436b850918ce01743a5853f14b51b5e6838d39122231dc19086d70242219c0998d2102091b5e2208d071a721b5c54e8a2b18b22c3c4ad49118e3a048448888678a22319a36bc133080604145028b0e8ad70f1c2c94493870e03c44a381471a72341c3aa86d7028e11043aa8d3905ca0ad4249805918b2319c4c785b30ad5124e19087a10806281443381cd0926071a4a3c0f10b060e1c0a385cb128d15ae3788c59011e15aa4a3c7551a0e34e436b871c9223016c3a58cc512211b5e09081330dae041238ec44109de1c7402d80590e9612045eb89108e3b13bc38e8a15094a12023abc44108020bac67f8c7087c310b43ab4033806e00cc1f0405380a6015c579488f88822b94200832b0b1a1a7a380c321111d17f609082e5056a0c843d085fd080610441e3894709921c042ba89710b6d261e297815f174216345214951878e254208ac2e5056a261c08f8115039e05d40bb84b10552129c0768a1c839f073c0e384bf135d))))) (q (q (q (ReplayFast.packedGroup 6 0x117e21782bb1992324c00c845f08a11a962b98c930ba91a8e20f88548d0b213442a8bb510850b9e34282e70ec2170c3d5869f8ee21a1e1d587688d0b0b9c1db89570d0d0b9e173869f0ebe1d743428d6e8d3f0edc173c2e70b862012173c2e70d0f170c40b42e785c21a1c062869f0842107c2e1884b10a62ffc173469f88620b042e187f10d370abc2ff468f95c61f8a343c2c10b860bb43f88853055e10cc20f85fe8d0b18ac4be8016840b08140588c748c970284284871108cd158e352823305e900360898cce80130034004812a867702745e142078942057a057c0af040e141c2b1814b06750ca603683288bc712c42d7c06d16f5148628384b9047e02fc1968b430c961484292869a83b3141c46b807b03b22e2219dc2070b860cec4194207815e056c0a582068ac7028456a42c7814229920adc0a1171d02be3f7814502b6172c41982c702b602bc21785050ac62fe40ad82c7015e10bc28285630f82217c34285af100635bc2f1862a8d0b0b140ad82c7015e10bc28285630f82217c42b8afd0d1a17946b78c370d56200a10ec52904390b1e0ad85c3058d02be0a58833029602ba32ac045015a0e5c60e465181722d5a30cc29f119908ce11980f916010b1e0a58815058e20ca2f1c44111c117861168d6309aa074424d86fe82b7052c0ad88328307060c6b7415b90ba056c3f745bd8ac61752132c2650caa079a206c35d081914e62bb874c82b714e421d815b05860b841038ca10c5626044be81390b7e11ce05886c682b704d4170815b016219420adc5e1058604d41708207085e215c21d815b19420b64315898112fa04dc57e85bf0b7a041c42f85150aee123c111827b1a1611cc0d0823305ea289c0af440d994610322f0cc530bc110362208aa511d20324196840c8bc310ec2f0445b885e2994513845a8bc31ac440145b3930604da206c2f514c90fbe285898887cf074c6b7861504c9075e11081d70cfd0cee10380af07de0cea0eccba303b215841f3433b902a2fe41168507067615c42b0869f0a46150c25d8c3686770cec61b43ef881a081a057c2070b8602ba123c2a3054e08c412340af97f2081c2e18207015e05143e0885f08760a4440a86f910a216bc42b8579068e0efc34385e107de030c2948a948b5f08b40908b97186902be401820718aa02bc29cc1450f8102be103840d0fde205415785c310be14e442b8121045a10ec0e982c11ade18ac4c0872f0b822b7409c82730a2a02ba29cc2c112f23172206c5c3058f0a4442f42079092081c419429993aa2632103c2c7040e1f6414c801d051220921b5c75709b50a663ec81450f820b1462982e3018618ac4c0897d11ca2e6c08385770c322af41478814840f0514347885d057a05143e08c3708760b143ec88030a321ac45948299055a1a143448289102a186c2f188250ace16bc1038a2910a206dc42b84230a720efc1b5840c858f1a8c16385b3028a1f04412888b10ae03c4141881481e312e407842c7828a1f0406182c70c330b143e087ef02b63284220862b173a25f40c783f5164e0fdc28a83f0858f186415382c6854b0a9c15246a3828a1a3c42e81450f8201ec401843b058a14643588b2905320ab434488150c362ecc587468f900621746298c510d6103c60ea80f08cff03dc07e802281e31d1c078465783ae2c720adc7c110ae1fbc4128ca910f905660ac815b0c49194641987c110ae1fbc16184391ab917de1c585f68a1b0af4286872a8c7b075416c87248307060c31545fd8176008a1c2c3850f11177e0ed80228b730664658453b83b614ea2dbc2a7054209522d9c1d50c31067e40487f519ba1f2a037c19f00de071a2d1cae310de317443d458395c61ed22b5cc5d0ff115661d888b48a9b0abc3f444dd81a213721a1c23f068514ee16c89f08a5702e405e802289fb21f43f044f7855e1eba277c0c309bb14a4596400f801e008a00ec0c30039134600e80e10685124e1d583ad0f151206190818e88eb2e0c2a1418f92fa2604220818f11ca2e6c20c873088db09445ee446990960ec441c445d86ba1dfa07ac02d01e903264f480c8848b092c122440785b21b321fdc2b916290e1e07f85de86cf0d24328435385a61bca0e0c1c10e350d0e15e87408613016436e42f186920fea15fc5850ab109e60ea8ada832311d40c841c5838a11a211cc1bd0e7108de0588a8b1739082e6bc880e839f0af428385b683730abc50b41ad93ee09e20bbc4210ff903c611f898e819f0d9c0d640c99416128a02ec1d5080d00ee236803b0a52280202cc0f100b20174064817f03aa08dc2178ce30cfe07f466e40c980ba03c402c82d5056a07544e68121039e13ec01d805903aa2b6c0bb80f080bb0174078805902fe075415a844106ba144411b842f19c6033c65183ce80bb03c402c81470b06032402e41a5825a1ba202ec05d09d60692064c2d503aa032401d41a580b201740788a010a2a07843bb4115893a0ff202cc0f10b960162057c0b107e1016e2cf896a80b3016407882b505ca016c08a81a480b7016c057823903721ba4105812f126508e602d80af078208e43748a1d025e169c4994239815e2dfc32b405b815e0174078814700b2016c5a38774822b04840d280470dca317c20140af81e20b9402c82b5057e011c0d28121015e1e843728a9b047102be02e805901e2) (ReplayFast.packedGroup 6 0x2409581871a3a017c520421b88661f5438c865b12fa1f7457087cc8323358c26c41438f9a0a2c3e74111832217c407a40d195c61d8a008c2bb002208b408c8729177228340ed81a10cfe0952008c4dd0ace03446168143189e17444f58c450022072a068c4dd0ace0aec16e80d10286044408b821a89bb141426e82bb189e26b42dc82a704a9137626e8505828e161a25fc5cb0d49129e35587c688db222c41043618d261f3a04cc1db01720d8404c809088a7194c53b41cd8952100a03ac1cd032e01d40e680230dce1b640cc8a2d0d2a0f2c23643ef88a611541f7407580ea351210dcca7085e0a9c10d442f8bbe329a1bfc4bf0992057a12ac2dd145a094412a433d894e0ffa19dc1d505722da20fdc1db124902fe05086c4801f07ec00780bf06760eb419e433b88be003c05f833b06fe22fa19dc33b10b10dfe1db833d82961db219dc0ed083e213c10883b1107902fe00785cb017d0b063f18b510fe5008616687730bf60c3c5a881070aee00843b140bf801e02fc0a583ad07561dc205fc0bf03f7172c00740bf801e052c05f845f05da07ec20f84eb10d2214a0fdc0ed10ee1dc20ecc2cd086a04e45b38603083e1a2c5948852817f003c22f82e70b961eec5bf840d01da1f0a007c0bf0b86003c06280bf08be0b9c0fd833b0f7e0b040ec885b052a1f5a160c7ed086a0b04210869a8677003c41841fb801e0dfc423400f817e170c00741838fd2207c0e98182801f10bc007845f017e0cec25c82bb067a07ec184433d88420b345b385fb0162041c65a84350842112433185e51ade0e943f3433b885e003c22f837f017e12e419e833b05da355c2a68a16867b10d402c854d10e61da2007c2ed06fe117c2178837116e0b3421a84b916ce17ec22480b1020e196c0c78cb516a2009c196832b1036145419e822d06c60d94007442f85ce117c05f837f085e147a19dc5070676148432b85af004510be176842f057612e428281fb8a0e148419d85e303f5141621982ed0df60b0427b442f8df60b0402c843309ed0dfe05f85c306fe02fc0628447057614143528c930ae21584664801905be148c17880df07390dfe05f835d08820aec282842f19920dfc6498019194600f42b0858900a2021c01144f789ee17fa206c41f0f7902fe05f8859017e10341d58846881b02fc2c3845f05ce1efc41884350f56166c3f640bf8b0e0b9c2f6840d0ace0bb44e880bf10960e94420440d85ce10342c345ed8b0e117c17385ed081a19b421a856705da19c405f83ab08d119c602c86b107561532336c3ab0f751036223840d02a517b62c385ed0cda159c1768559017f0c84380807d06a202fc05d8acf0cfe095a336c3b70f3117b622f8b7f127e03b2206c4b90ace10bc20680bf017619fc17a802304ae010c4db45dd87821104190807d06a20c1c3a1836501760e6a2bfc41f10a51036220842f081915661d585588a3f0b9c3db445f8fea02de05b85c708bd124e1168cfa870b124c1c244e19406140222fc0b708be1eac2e187311009117e39280b705ce147c51e8c49154e01ec280810705da1be4270845f17f9138643884e110d9147e173851f0f6114c644587f68a3f1fe43a0871a88bf25d44c0862b08bd1386162887510de25dc57142a58d6e34ba05bc0b70b96052c40283b70ebd02de2c382e7054a1ec422386b30e72229c05b8421083e228c35288a4816f0b0c21a85311a2617ec024810d112e1be44528d4d004e0efc2bf8a97010a138428f866d0ce217742f683ad016d1ce6223873902ee1a943a047398d660b0c36888008d67111c44f889d0d66196c69788650842226c3528898854b161c17387b1100e0bb421a87f90e82112432d874716a21d2c28382bb0fee0a9439c474b85860bb43a084350892198c2f28ca10fbd1d1e3a080590e351d0620f87fe8e3710d438d84488e7314840fd473187561ff2392c2e713a11c76090858f8b1e09f425584028e37198c2f2845e88e707842398b668e230abc20f8a1688bf21f43ef42e7828e117c173880a8e0f040415c897a88bb0dcc22e445f828a117a37fc01715c622aa37ec8350def0eac416445f85ce051c3b2845f0dc70eb4416445f888e1b8c3b2844508be1bce1db88348de315e441446ef8af216043cb46cd859e005c57e886085cf051417346bf814214246b884668d4b0aec35240fb94fa03ec0778a4c84a714941ae83730a46094c1858c7c8b7b10bc28885bc87470abc64642e787461fd41d182e70d7e0c2440382e1088e1b8c0bb86cc8dc710bc28882670b791afe40382e10fbe0abc16282e30c5618c44be862915fa1c1c06282ed0ffd0e8e35f82e70746206437183090dde203c21086cd8d9a34ba377c2670dcb0edc40b46e385c21f846b7862b0c6225f4314870710221b8c17780c48dc72dfc1d6880e87470e8c35fc2e70d7e1dcc1708059018a10c427584490d9b196c4be82ee8d7f0b0421984eb0bfe0abc3ae43a38d7e0b9c02c84470d9a23d422282bb085e14444c8835d171e330c2b08b45083622441e682a901ee07ac1d146cd86120b046bc82671aae1b34368cd2f0cb625f457e46bf85ce1afc36686d11aae0b043718d4d16a215dc52287e28dc70b0415784330bfd1b5e1d688448da31b3437c83ad0516207a366c3ad10991b1e210884c8d7f0b9c222845f05c2161a35ac3b710c1)) (q (ReplayFast.packedGroup 6 0x21f4358862b0e8226044be809912ea2c0c2df81070aee14541d883f11516123c41d884f00fa0a4423686a3057e045c2638b58836b0b0c0088ca10fc106ce59382d10a2a24fc55288310173170c05c41a9963e133423a40fd80c203f20b5c01110221c443f0413b80c2103407e4129802220443f087110f6501ee03d80e48233295408241179a160b64006802280c3051c08b814500c20314221811b0782183208bc147027601840088117075a2234407882d0506207c08c8ab10466031c06683970251045e0a2816b022d05f614885c30fe504ee0a3817d022e04ec1d9814500c206cc14885c30352210a0d9c82b035311141ae837304a60e6417481c8832f0a44141882882fb045c0a3814502d700442e189348277303c17341178276045c47a413b822e051434f41378fc2049e14887f2822f14141f58061088a15941c386cf022e2a1c14e86ae822f11142b283870d9e045c0968ba904c628ea081c56b106d03ee148884c815b159403e8bb105fe3104285841280c301840568147105d02b603081450ed61fac00888110dae0b141418ca1104218ac08c897d0c2e2c0c23585770a2a09f40c68bf30ffe074c102406180c202b407d814702322ac43fc87e50162074c21982cf083e1124187865b0aee185c35c40fb815a018417381470ff21f9440d812703a60ac41138433083e1124312865a815b10cc03082e7058a107c09d4061828a051c0308c0b018901860a388650cb6198c4be85e517e61a3c6b5804595c6206a004c009008a26ac05640218b021bc2008c061004208ec008800f08620b9c05b85c70b861ebc03ac7b70b361f0a030c021047600440078431016e018403a80fb083e170c08181370df224fc2cd857e82071fac37c888b0fc503ee01085c301f6018411d8011001e040c05b41378476004405b82cd0042003c218846d0352066408381371302180c315868b1ade1bfa0a1cb131179040e21884490cc617946b780ed106903ee01085c30476004405b80ed0fe101d611d80110e4a01862e3802180ea108401080610476004417384470f76084425f87b9017b0ec43e1407584760044173806100421be400784310892196c4be85a280c308ec0108075198613b437c85730576004405b82cd0202003c1f5817d00c2074c6b782af07ce18ac3128165044901863f180610fe501d60a5823b0042172c37c8011016e003c03a84eb177a180c34586cc80eb0b341f588770bf603b43ca40218476004400782e7004202dc3de87c510ca351c32d40218476004400780b7004201d420f893f0d461fac6b78d470c5501d611d8011001e008405b82cd0862112433185e500ea35bc05cc6d1106d01d611d8011001e02dc16686d10fe5017e6b78615074500860a5823b002202dc01084eb0b9602cc0ec40218476004405b8877004100460a1801100be01d42b681a90206066409780b9017a0bb4095801b01f602b45b840bd820215b42db80bd032e2bfc10c82a319f501d602f816b028604042b982ed00ea2fb20ccc07b0a0101d605c807b0576330c5cc853d0a8213fc2ca82a30ca201d20bec83710360184418416b80be111c0b540b9845a065456587291a02008c05c81db15b505ae0a585d480bf004422386a9028615cc080805f02062e6462385b7054608c4117817d0a5a05aa0a1c01102861ebc21a81430fd61c6432d819903662e543f1419982861fcc3f5841f05a2353436882c10aee1d343f641438022050c20681990022172c07e87b6833300440a1840d03321edc00880fc8333050c00887c30296063e1db87588287063c2e1818f0286066442a828b10421aac14a87d48333063c38881438b86172c49f8142831f0aec0cc82c3036a159c0d9871110a62084650888b0c560eac427818f108a157419583ef0d961c9a0dac2c30e222154650862b12fa0bbc5708b9b109e14e441041b3857609543484199833220bc429814b076e1daa0ccc1990366171c41a41b38366052c20f80c305a207846a685fb0a2a15dc0838abd1036222c4188c1308e615620d9c3b70b8e1d920ccc41f086a050c0a582d500be1c6432d897d1302239c2d281db03ba06640cb82510cfe16da0a1c83705a235345a885fb0aee206c0838abc81fb10cc16284f680d7162c3a6405f80be01ac0808cc30ae627ec12b406b80d6017c3b984eb057603f46aa406b8286172c35a806b086a050c15d85cb0346196c4be805f01fa2b840c3c3b7104d050e02f82bb01fa061c02f82bb01fa050a0d1c449076e15fa0c3c8290fba0a2441b414382860a54146881a80d700440c3806b0f8a1eb414687b4830f1eb43e282950f6d01ae159806b00bd03f61168255197d01ae1168cc080c30b2408683f3081617ea02fc4470022061c4df8255025a018402f80fd00d624cc26d81b309aa115c2b8847b0b2621fc6b0406b8ca601ac0d18403067a316c665840f04621cf207ec4470022061c0a982d5137e095409680fd01ee018402f85950dba1a042178b630cd60c9426d418780be01845b18cb703a206d2030c447002235fa02fc447002226fc02f810104aa086a02fc01902660044030805f05da086a02fc447002226fc02f40618266111c4df82d9045a2a4c0908aa702a61784124835900c101ae32981cd00d5017e0048187054608bc02f424984920d543e84255845a1ca429d867e80bf) (q (ReplayFast.packedGroup 6 0x5c445868b103e18a437c88651089027601f898b103e222c42380f105121f4a04cc1450f8600fc0ad866c812f192c0c2407b813a0cea007c23b001d019611d80b680c3025c32b403f807e01942e587f100f603b201fc0c100f600fc03088f50ee101861db807b0d3e00fe03d8065056e026405e803f00c20bfc23e84f305a2040c43088590da215e42048ae9063202c41a8834f073a01fc4f24103876e0b443b984eb01f71b443b6403f8182019401f807b00c2004407d880d10821d9c2e3884310d21fec5988287103903ee03d83b107661dc201fc065002200fc40687d10b8e0a4c421403f80f602f400881030132136c01f80fb05261af43ad40fb90c203ec3ee410380220ec440b40fb89662672030c0650b9601843e1806100f6063a076c3b70eb902f603285cb017a03b41db885281db02f403d876a817b030404c80bd00c203b43e1843510c21c6432d897d068e120442c40ed876e01ec04c80fb017a1dcc21a87190cb625f407683470ed903ee03d80610eb103b6240865a817b01ec03280bd0b961d9c1db8840817b01942e580bc8183172c03240bd8766026403d80610022107c3ac87610ee61dc45a880ed0ec61d7c59882930eb502d62c187be813f24dc4af8a3f123102662e3806480f7052c032406d80da2f2a037c6d510f90196032806113a10196037807b105a108403087b700ca02c41688b66810b0484478407b80f601940708cc880f7018403787b70fca019441a80b10c5e180430d80c30e761fe203ac113046501be03a80bd00c227440378075886a019405882c302722604315801119ee13f2037c06500de030c04f813a80df10cc03080650f5e01d406187b080cb0184223815300f601bc04280650132030421987f9105a0b3421085c3106e1b4441886051531026604c806f00ca01ec042882d08420b4410e8529073a2a2c03184ab0b8620dc368810b10610266030807b0f6d0196030808500de01ec04c87b70fca1fe41668b7f1062222c40d85c3106e040c36885790d121024511861b19920c640838563073a01b40328515031a286203dc129016a01bc0ac816300f600442e18137084206e203dc163058a00442a6807d0fd21ff440781d31ade060c07d862b0e5e132c2e080470a2a01ea0b1c06100221ecc14885c30f89056609480b5010a05640b18421110a00441d2880c82c7153416287e90ffa060c6b7862b12fa2c0c59385770a2a26cc1ce86590e5d056603080b502b20e943dc415980c21eea094c06f016a0214008812900fa039429485dd18fe2a2c53586550016006c3288417054613bc26781a914d216542d681ac825301bc042821d0a520e7454584ab0cb2018c085c163174102d6042809902522dfc162842b0022059c08b80b510b60a4440940b5802204dc21a82af03a635bc315862d130225f40ac86250c2625d409c8b2716063174074854504ca042c05a851d0a3605a440c4117822e117a0b3c5c300dd04a604c806f010a027e215806100221ecc3d787b1055a074c6b7862b0c5a25f43098b7f160609943df857902ca059c3e28b1f0f5902660378085013232f410e85290dbe10541ce81b30cb101be037809f0df9038e54580c90ced027e04f812900de0214008880b0fca20d43fc826910360ec4415807d05fe038a04fc06f106a1bdc04c8085085601bc41a83b110560d7403e82ff0afa2ed4620809f06a104a603780c0813f027c27c81b30e8a165a093c42d07c5043615686b081fb1ac43fe40e382d615f2037c06f01c602f407e81c90213108442540fd886a042421081770a9a1ac2071c06f010a004405e80e30842203c3f4887d0c5611a44c089750bba041c423810d103e30bc147836081c7042405ec06101fa02b621087ba80df0214008842b00de02f416180ad100a1fc440b81d3055e3284315862d0c4a184c11e8264815b0b0c07182ad05c618ac1d8897d16521fec05681178522201a071c43500221f842cd845e80df021405e8109024e004440b809908560d74148828310c2209c2b28387022e09bc22d85a70ac6038c0378b6306c1049e094817d07621f9c056812682fb04a41618ca10c5626044ba8107076225f404c8b03164e15dc28a8a3b15160e740d9828302f906ce6578325072d05f66258223103905ae1a883250ac504a6161801109fa18ac4c0897d12ea041c1d8880d0dd202b44098afd1031042621a84490cc6179444281b4817b02140308011017a1ecc3dc80ad05221f1205ec061017901ee0d4807a810b04a44178129018210d449f84490cba184c32d897d13020044042880b0fca1b2441682b102121fe40e982cd0bf604e40838049016a2c9c187851d0a360a6c28a8577045608a41f88169106207a40f383bf06da2a5a084c129018210d449f84490cb625f44c082d111ca2c9c6a681070a2a15dc1f8883115520112042c129010a030421a893f0892196c4be81b2818301843db4085810a04a449f883501da1fe2042c129010a20b409483ab1069021604c8369025224fc03086c9105e1edc41a84350e32196c4c0897d05a2078431788e5173611cc28b80490aee20c41df804502122a5c08b808506b600940604129827604a4008816b02fa1f820b5c16b03720a442e186a2825304ec0948d570393221400888170756203a094c13b058610d40308129055a221420f857f0fd6) (ReplayFast.packedGroup 6 0x2cc15d85e50a62328414a87e30f9a075428681751676091c0c040c1801e171441240bf801e053441240bd810e037c66840b986ca0f6a020c5d90082140a05bc1750572263c0eb8a92816b003c40140a1937a1824562409d801e20fa04cc00f109101f6007881480b7003c0a680ae80b30bfc5e285ad07bd011602d85570b3a167c4b6401f803e0d141a0895e807f16844a440278b0a155200ec43f0835005e1628afc802305bc007c00f003a00440138c19008a01f400b803f15c61a2c3148865075a0a2400e8011001e05fc22385bd108a1c1c3e9403f802e0074008800f03aa009c01f8186802f0074008800f002e05fc22387710b7a1a1a022c01d0022003c00b817f106a0edc3b2403f85722ee2013c01d002e0044007817f13a1007600b80450b960114013880b058a01f401f800f0b862064368841f0142204400e828b1011011601386e50ec1009e00b8045004e171c01f85cb00fa051c04c83b311ea0edc42085111769009e022802700b2170c0cb8837050e206a02cc059007e02e447a405980fa10cc27584490cb625f4068401d857a10b400e4027801e00fc0ea82bd00b2011403a807d004e171c2e58147013223d44c8851119c6337436d8278813313ac3b982a50eb1009e01f82bd008a10b40078027003b264405c847d0abe118400e4027813200fc022842d0dc60a4401385c311e9009e16282bd001e1b1c1db8027013a218204cc43309d61d941568d5a808b026403e804505061d8c1db80bd104d011621980b5008a196a05ac865105e1dac2e581a2808b003c01f81d507d625f402282d511ce02d204cc07d001e02641f580b7056e00fc0ea85c7132214445a788830e56090c20385748133355c21984490cc6179404c82ad192102f62e18196813301f46ab84330892196c4be8ae3017a206c007803f03aa355c21984490cb60b54473897d013202d60a380b4817b02dc6ab84330892196c4be800f007e051c2e38aa9001e1f1417e8515052633743d640b7801e111c5fa40ad86ba28ca04ec515003b141c0e781d519ba220a007c00f028e02b404e85c3003902b6056809d076e201203ec01700f902b604e80170ebd027605b80bd01aa00fc184800f08660b9c04e80bf055a1ac4056862b0c6225f4314886504ce030442940bf813a00fc00782670de502e622381fe813b0354219800f05ce02e415686b1015a0a443188629075a02742e1884c813b00fc04e83088173035401f8309059e1bdc41a882d084202e205ec2cf002e00fc18484eb0da2003c21982e7017a0ab43588771002e19ca05ec0170ec902de0a3800f802e003a032c11d1681003e4358065001e1f0a032c3b700c902b615686ec80cb1d64007c435015a004415c8065001e0b3405b80bf10c60eb44c086030cb61a2c43283b311162bf407680bd10c233ec51e822d0ea502f643189810cb602f2076c011057222bc0a18493118102fe3b880b7815a01944348065059a003c00882b9016e222c27586d10ec6124c3b940b7801e019421a8b130d1618a4432876a815b02b440283b7016d02b605680b710c6180c3458869017e15fc060c03f0612336436640bf90ee02da05ec86510a502de3af807d015a1dc4275843516261a2c3148865059a1b441d8803f06d214443b58cd90d0902b605680b7075a1ff205bc09910c6180c34589810cb602cc1d6843510d22ba445f85770b0215e443283b3007e22bc4608143117615942168a8f097902b63af80b70dd602f42e380ac817b10d405e878f021a1e9205ec421075622143c840b7870a13ac166809901f502b63cc879a813b0424697409980b200fa04bc1d5056a13044cf407d861200fa03dc49f04f901b614f8304803b045c3fc40198036025a00bc14b003a005c0368836802f00fc00b801d0032107404c80ac8033027400b807d003a01ec0368019110a2062056c5c30d8d027601f8017003a01b40568843074a213203dc01d028a01b43e2401d8296051401f807b08661edc168801d0da20274418848115310076210801c813b01ec0a5882b028a1edc16886d116ce009c41880b10a2a2a941d2882c80f7005c01f807b083a0a4405080998a120b1a03dc07b058602741488017007e1b4404c8ba5001e13442774099886a204c2ee84811022196c38c407b813a051400b803f01320a4403d409d802e00fc04e8291014202b628489cb0d7d0286210820b1aad027601f80170522027410081d50a5208740618b37073a0b6432c84ef035e03c4145819e813b00fc0a2809d05220b0c01f86d1001e20340ad83a5101d02763dc815b074a1eea04cc099015901ee3d982c50da22e9400787bf00f6050417684b9159e0ca41a14099817e103204bc67f07f501ee2848467012e028455c406d8b86005e0a5801680c30f243a14017802e20d401f83ab003b056c4164017803a05143e18017007e2214210815b1095007600b8061007e10d4156801d02b60eac07e401d807e075433e801d07560a0c40f4061875600fc0ad81450f75005e04c82c3002e205c01f815b1096108403d800f00c21b444304061807e0184425807b001e10842b38bfb1116209c11686f90d22301c42980f30cfe0c5c1df886500da1974420864f05ed01ee01f807b1316209c4458859097214ac413888b10b20e943908840802f02641d5803f02b6203c04e845f001e)))) (q (q (ReplayFast.packedGroup 6 0x51418b819500121402054c48d0086028401d80010182031c38980df087e03740f980a881bb0004591803b01be10fc246804313fe000406080c7062e12ac0318023078a106c272815f01ba0a746ac86a7072e0f8c2b4893481bb269c10f8a1305421a9a063c4ab065e018c1be80e503f6037c011843f17020f2c2518b7c81831234021871300760304255832f018e03844ff843f01ba04cc075838b023103ae255832f026610fc1c583da81bb1234021871301422d7c01d8195018203844ff814900c60372070c03b02cd031e246804309560cbc5af80a100761c4c00081950182085410780631746091409980e1028a0394190800906f6031a070c06301be27fc0a480dd8642031e1c8838b19da04aa061c3cb0a5903062a180bb013304e405f408d8176061a000c001091a010c01d8217011a08340608acf06be12ac04c815e8177063c0b1409989ea030c1e5801d01bd023600080c1159e010c24684ab065e0de45278bc709e90006050832101821234021871316be028401d8acf01ba0004255832f00c6293c04680bb01d6008a046c043091a1c4c5af80a1007603045678001149e0e5407084ed0162018c0b280ef00360234063854f079a152c2a985ab008a02643bc878d0f3a2b9c1f385190f0a2a843b840ef9286037a070c48d00861c4c5af80a10076030456780010956018c5278a65010e0384011819f141d00061b48331035e12ac197842706f20e5400040dd81822b3c1b4803b008602841988b5f035e1234255832f0e260374077839502fe00741bc80018a8602fc00081a081bb010c06089a301ba09ac5018acf0076018c38981650046021c046871701f2284c1a9824d0b56011409e8a6709da2c743c2878d07ce1e7209ec42701d903e604381ed14ce109c05d80de818303e40c1848d09560cbc099804301f200ec0318713027a030452783c107aa0f1409582750b56054e02287728183010c03180c10186268a07cc03b084a037c06180430076109406f80631346030603a85fc8077010c24684ab065e03540c280d701820c5c0cb80f90076292452740f9832e018c02180c1091a0c5c255832f01aa061406b80f9134601d425883c307ae057c1ca813317b607c438b40f9842e165c01d813301f213d201dc13d149e109401d8152832f03042468043062e12ac197818501ae284c00889ff032e085c69f81010b2e0f8a0cbc6f91345037610982711345030606e8a130022007424684ab065e2f1c246804309560cbc0c280d700c6008c063848d008612ac19780a1030a035c0318023011a0374509801113fe10fc11d82ff06d22d7c06a8331035e1c4c0cb824f0496091410989a304ba27cc1ca8045052e188431186270bd6030433a8ac70343234429a88d2832f106409983f70256192436940dd80861234255832f030a1c4c06e85110f25037606b839515420e4c00e8b81017e063c33a80dd11a1061606a80430956018c2468185010e008c0cb837b17a6293c0cfc3cb072a1b820cbc0d513f1063e29a853712b1061e2a18b7d017d061624684ab065e036a0c1c3d7149d05fe0778a4e82fb157c5e0401f803e0d6404b4177812e136c00f4161874e025a0adc0e30a5a2a2a084c00f0211052e0ad8429021101ae0358a2882171bbc3b640278ab6009a081c3571a2a025a04ec07d021603c204cc2e5118902563b08095101d025e04e80970b8a210a04bc09d029a1d9c0a7882b0132210404b81490f7221a43fd829505161f44355881c8133172404e4097813a053c41582911019017618984f1062100ee01d817702fa040c142807c807705fc0ea814702960b4c15a80fb04b2068404c805d02c200ea02ec1a105a60ad404b809b00b902660a5817f02ee05f406f80bf03aa06bc67183af013105f6068817d02ff052c06f81470b9602fc05a886901f505f60ea817d15b62b2c0ca88c709e905f60a5816b82d6171c0764177829604220b7c14b01bd05ae06f801102060a1c03e416980fa0ab40784167801e037a0b1c9530a6625520adc429001d0076213835d0039050e4eb8d6482471094557410d8976129204ac09501e500e60a4814700720514086411b8a161b2a01cc149028e050c008803901e2033603e8283020500e60a181490b86046c605844305b629ec2c58a2903861ccc06380cd071a21fc0918077026600e41c0809d076a0ea442541598bb20f4418841438292051406f4141958a1c2c09dcb0b062218cc3934139829a1dc2091c123199e008a079c1390f5e0524079413981e604e40a187f302760a2c3f1413b82761d740ac87f110d21f7c0a187f305220a540a041598b9203ca0a1c5c501e5050625387e0827705340794139829e1f9209bc1210a4d04a65da82d681930d7421f865f01920e7a08bc427091611da089c42715010436078810900fa042e14880ec8213004406f4001800217a43138108815f0d3401b8314801f003c0574109801e0eea081c00f104903f6007885681f7003c3e040f3801e1fba078c00f106503b6007885e81bf003c3b740d1801e1f62060c00f077102fe007885c8043003c41285cd1036008406080bf0f6a1d8c0078825058a03442e4881d076a209a068c43b0e6903060078149104900860078825004205243da4021801e208c05f8763104a0b440a7881b018220a40108197068e2ba4404868d0162) (q (ReplayFast.packedGroup 6 0x3a086cb7d001d040621e800e81ff109400740f18b9e003a076c14f001d038e0a4800e81b7171400740d78896003a067c429001d031e213800e813315e40694097801e109c28585da812304bc65c408f86420d3a012c0cd004a1da2046c9b9001d022e26d809909a501ee49381b10376232203ac927036224c2035c08f010e18ea020c485033900ee1e488d480730044090853f11e100d626185410a7e033c34c4011801e1714008402582c203343b8401180820094090858f002200d4018803904ba00ec0fc80970b5a254201dc03b0b5a042201dc94f124e08e44a44039801e04842e4807a80230104090801100d500ce06b80908023003c0908039089a00cc03e807b015a050c008403980b600e40908419078e01d403e807b0a8230ec5d0803b0656057c23f801080eb0104090806b8dea007a020c12100822bb4196858b1876069c03e81528083003c03a803302420234116804100d60fa42c58b7300da03b40a08131003e16a414c406b801e048403d806b057604c40764041811a0484020800f00ea0f2401183c70066173c080806b026203c4076863300da0fd4054406b845a00cc0908103003e0fd403681408083003c046871d045a01d41e480230066016c2208121010201ac099808b0082007c03e819118760fd40364041808228445628159010e1b045be8cbd0cc1022e0458176811b003c019805b024217142e4807b018e02040bb813b16160c4415e81171292036c04640c78242003c03a85c50b9201ec01983c90046038c0438503018d038e00785c90b8a106401984410242069c1cf83f5166609f403680e314422b2436140c78622031a03ac00f0882048420088d505d600cc22680ad07f20c441b28023024a04c40084033801e048403a83c105d600cc0118365024500ce007842502420f0407f80330265042668b80f280f7136c04c80fd00f6134a080c07d0a82033c08640fd89b602644cc40fb806e04ea078c14d02622c3412b829d0e1e359a076c22d01da050438e812116de2c345498c9d029a1c3c13e858d02be1724560814b06c60fe405440ed829610f4090810107820f8c5798b6f07b229fa070c2c30b65037e2968c62818f2504063894881ab150c42540d3886e0b14476407d80fa026453940d1884e299a066c0dd01c2212a05fc04f16ed02be05789448133033426284c9017e212c0708098817f11ec23f84c5019a044c05f40cd801e13240b080dd029a1da423f847b022502d61a887150205027615780f280fb14fc26d40119282034c467400f801e01f406f801102d203c406880fb007203f404e8437019a170c05f86b117e602d2068ca5900fb05bc06a816b028e03ec00785cb01be02fc03e886901a101f62e380ed02120a4c03e40d181a202d20bdc27903aa144415e863d079d02be46780af128102a64a4894101522512093c485024e06720b3c4df0355058e21e8981046e18ba030c07900c21ab20a9c0510205030e27a801d01861aea0a8c37d0a82007a0a2c031180503460688b3101f504f621f88e914ea27b2052c1db03aa029209cc5510b2104ae2d587dc8197321c06541298a92081a046c08d0ee1025e27d81f8811b025c046878280bb00dc02e4119866212d207cc331096d03be19882fa81d70cc417c40e586620c7204bc4b3012d03861d4809681bb0ed404b40d38682025a063c33f012d030619c8096815f0cdc04b40a9866a025a050c333012d024e1a28096811b12bc04b4027804e2592045c2bb0281018600d8060803310b40be4015802a0062031c47f015d017e0a58d6080871714084403b888225cc196819b019e034a013c91d07da25b2004c49b0e450006021848d00c612ac19780010012268c01d80e500be0c5c0138075047d009e00489a3142608b4246804300be0c5c013800109560cbc01d80e516be018c38980750332053401182711406077c15489c90ade0114076405f8086000424684ab065e00ec07280630e260bd41be808d178e0e4451b402780860284000848d09560cbc01d80e50012268c031871302be009c02f82f506f60f2c20d839106fa023202fc043091a0c5c02f8a1309c234ea02fc48d00860c5c1e181eb03ca07bc2aa871715121cb2013c4ab091a057c0218001065e00ec07280091346018c389841906ee022c18b8023004e0e2c02f8543017602fc0a8869c80bf123402183171706024c5018a7c807700244d180010076010c05084ab00c61c4c24680df087e017c5be831701220e7c20c84e502be08d41b280230126280c139817b03da062a049c235091a010c18b85551a762a240c58a5704e207b2048c54301761dc202fc00901522884255848d0152057c048803b01be10fc02189ff00120004031871302ca174c29e85cf0716299400e84510bce024c1e580450f3e1e343ce805f0f0902a6048803b01be10fc246804313fe028400084ab065e118c2718b5b178e04a2048c03b01be10fc246804313fe028400489a300022d7c25580630e260c5c05484e909ce2d6c4e983c50046024406081e5015503065f081528153057c1e18a528013000401d804316be1234255832f032a030406383170152002406f89ff087e17da004c48d00860c5c0a280e5170607cc0cc81010e120022054c48d0086028401d80010182031c5af84ab065e02a40728b8303e60c84255832f01ca) (ReplayFast.packedGroup 6 0x1fc4a0805b028e013c00988e306e20132027c04b069601fc4a0814706d2013609789150cd6039c5418111129d012e035804980061992022c13111fd007e00f834f00e601e40a381af128225243d381bd0956249c555848705be252c1b78537109500ee3cb80dd116500de0a387da805f1274045402d80b60312015c0ed0ec9004e4fc813c8017357c6518103065a008a003c595094216442a88276800b00c4063814115020144503847b0185000e02d8131025e011400180290296100c572803b078e002c002802d0d5a0104003892d12720d9c482845318ae09cc015825d0386076c11c8ce912d1001e5538acf01360342002c00300b6011401480370262004c1f58131025e000c02d80450052052c031800b000e23ec020893d122624ec237804d092214dc00280e50c8619a408c828d01f1001e097805b008a000c0148ae5078e100c0a58063007600dc09883eb15a201542298c5704e60204011825d0386076c0418ce904ae00bc48e8907125e01340738006805f00bc47c890d037a090439f402f892200144878923005608e2002c04d0009001e51c81550056001a016c00300b6011401480370262004e02e8c030281002e02d8045000604bc098800b002500a601b805706920202009c03702020fac009808100a6015c0318633123624144b2860b12d1004e1a4836712361164482400b800604bc1f58319009e125c0a58063001624740db801301ca0104321891f0cd211bc29b80f88027030448e400b800604bc18c814b00c6125c027813107d60c7c12f818d0c82191412d8611021e064c0738178800704bc02280030082004c47882df00b630ec698800b19a225344718927129601d401440138082016c00982df005a023c012402d80260104097805b005a0b7c2d38527004900b624c8045025e04fc1b580790f4232d422a841103fa14ba009c0f100820114097805b0202004c03082df0a4a0044668833d1a62003a009c05b008a002c29f808e8007011409784530022000c54d8cb4801f07e40844003826204bc0228453024a0044356825d0026000c4858921005a039c1f5804112de11c41b780eb0c6e17cc0878049009a23dc4b3800f069600ba001c12f008a114c0088321000500be043820301760352001c12f008a114c098812500221ab4009832700b60fac2018ae5038615dc62b84a904e616341de800312290016073866f01c9000e0ed8083000601344a2400384ba012c482849501ca18fc32086390c0e096c0878005000603a403888f908f200bc0778369084601dc48683d314a21934241854702ce242203bc8f90aae090412b817303c602ac04a88dc80e32acc1a7404b805a039c08785f504b617bc2eb864101ea113c0aa80e5125a07044b44013808a04bc09883eb1232240c07380710096114c008807712ba004c0268963021e125412d864101c9004e02580451536004a03bc12f008a012c22983210021012e097804500e204c4481891901ce038c02d83eb126e012c08785f904b6183c320809f00ee004c0e2834b112a24ac10081b102ad01de1f580bf12b901c648c825d04be114c49b401391e6011402d8013006201c402b8321010101c609781a68027016c47580d900820e0c10187688017002c0098080808b032c03880b500ee04bc020804515ca00ec3c98023010e0502022c07f016a031c08083a1028e038c076805b16fe02b41ec83f50b56011407d82ab019a1d9406e88b8819b324431581490f89032e02082df016902e614b861f0c0e278c0b688fc816b01fc01cc05b028e009201ac039196e00d402080b50936332c02f40b5828e038c02d80330082040420183fd148604bc1e3805f027e318c14080b915ae34e42878ad5016902e606f813e807300d4080812d0806126c19e403589720104080801102421c7457284030822106401a813106a211fc34c803906d6017c2d8824f0442071c33f81df145d00d638e81210972040465b8b6f199a1ab401a84d48067051c01940678262007a019c3c1020200cc098806701fa007c08f80b9072d019e0d2803396fe0f0408989c500660c1c06580670276052c24d81211995032e1e0803306420452019c3c1138a044c5bf810100b603fc02080fd00ba0f8408a803d13a6293c1c580328083040402085ad01220f045c0867a8143027464840918082142c28880c7028e038c02d835d01420f1c08d815b0656050c0ae852d03ea100c04880ca8083051c02d80cd0ee21da40208160827f03f43c3808a808316b40a7814701c6016c0808321008204fc530811f07fe0ff423d8513025e0af461c8acf0e3e054a066c5ad029e051c071805b020216d40668321008204fc530811f07fe0ff423d8513025e002461c8917159e054e3818971142904fe1908041022b2b94097810281fb040404580fd022902861ae80c7146501061e384190b5a053c06d814702020c846318a61027e04bc020807f0142023a09fc321180a0dfc09f414f81fe0f0408981a50cf105264be8b270a2a05220a6c1230c55028623d836a80d725140508940801f01ac007403b8076003a068c0d1001d017602e800e82971a5c007413d827a003a0a4c163001d032e065800e8187030c00741478b92003a00ec01d001d045e08b800e8193032400741438d76003a0a0c65f001d04ee382800e82471c3400741138c8e))) (q (ReplayFast.packedGroup 6 0x4145829101421ecc3da898b0f62082405880090052003c3dd4007858a335a002c0050072036c00d40018022000439b80088003004400980ed00020034004802d087200540058007003e0084083811d01c205ec079402181b6065403f8b33141a0b2c09c40078032036c016882f05a215e44458c8110f2206c058810705b2065408680071665004e00880290025007e00c828b0041004e00680ed005a0064416857911160a44069881f0026203a00ac0190f9e222c148809900421f2c009c98b01390036006804100521ff2006c01901b604d402080ed0ff2033c000835d02461f243158d6b05220284009828b0fea14444c887f7045a1be400a8a6505be22c43a4803f001a1cdc0198064802300640768011005a008c00f80311901008e00c80ed002200b4011888b0522009c01286ab052a00da008c02b0022009a015c01901da0a2c01140118e6e0042009c2bd01e5000e06d8003064200d4602400f81b6031c2888a6505be0c0c1ae800f012e264415e8141021a22b4015832505e200f43cf8013007603dc099401b805e01f40a1401981c6011400c801b1a7a0534021401b80860064000804501b6006c15582ad013a20643ee851102ea2cec02088068087036c021884c808b036c3e240438052006a017c147005d002606e8008808321a4004403f80b6035c5c2403d828e27a201dc0d70c9100ce0a38634806302cc0044029875e0022013c147104d00960a388168047051c41a401f828e201200dc0db003500760a387c28037051c430401981da036c41b400981da016c3b280db00b61dcc071805b001200640798759051601bc3b1401980b6006c004898b0031002602d8759028e016c3b8875f16521a342f282910ec2002400c8295014202dc3ad400980b60024055801d0572336c0538019045a1d44258829503021d6a00ec05b00370a443b0401980b60a2c3b1400d80461e7c04380d0800b003400240098012006c00c830b090611ec03383e48037016c004802705c2036c66189348033036c00e8147004e144407982af0b5a00241e183c502b6006418684f500490066046846507c9002e0a3835d0afa025c5da82ff001e007c2d6801907ca11940ad40098066038c014800901ae0d74063800301220b7c56a80a3013600c439b800a8013035c02d835d018e000c04882df15aa045c004803d0736006c20d810507ee04ca019c05b005200cc04882df15aa045c456874900bd00ce00184b901222b54051809b00462bb419681030b4e00d2014c0e3005200c602d87588053009c16281230c563284079802900b6036c4c8851105be2b54244803d005602c427a8ae90c7a042a015c0d706ba031c51d861d0a5900a60a380d700b6009c16281230c5632841ae80db01e6264428882df15aa122404d8b850e9214544f48ae7143e15d4058810707360c94202867f0265009e02d802a804b051c02d80e300821b7406480b1130a02643bc401f81fe0162009c0cf05e5003e2888bc48013016c619400580262522000c009035e00140a3831b005200044994009800206bc0268667035e013416f8005000212742a08b79069601ea002c1430282031c0d7800514ca289c046800902061a0c18180c303e9002602d80c7035e001453280410dba0234513814302820d740288389025e05740078026800b038c02d81430282002400f8145000a3412004c0e300b6050401e80090206300c02883010186281a004c05b0282322401e80e3028e050c06b847f0932002426b845d003a030c4f48d070a1e0f32000c1af004a0004018831b01e201a2018c1af000200c406382df136e11ec0a880db03a100c60248024800306bc000800d037d00a602d802880030094000804c804b050454d8142803f0d4405740138126233a007c00d095a040a006c05b01da004c007807f001a007c014812f0006031433589490f4e06f45688926801f004c06d814700b6000c4a480c1128a09fc32c812f13b2098413e803a801b016c0a3800f001a01e4018808d0049003e0a387db00b600a40678013025e03b402d8003018a19ac09889490a6e14d406b894b129a121427184a114c61a6420c8375024d0036009800f003e0032007c01300b6020402b80a8801b004c1a7832300e6000c098800d001e0f9401b80330ca6012c06d85948067003c009803313b204aa019c0d7000600cc555845701b61642019c003025e04c40a38619161a2c840c480bb08ae11541c580cf083614bc35083cc801f000c55f81c1009615240218590801b0114009834f0646000c006800f006615242cc4033924e04c4019400f801e0114006892701ae04bc02d80130262097430c804719a202f4055836501120e7c0f1838f03ee013c480894f007e02e2027c4830251011e098825d008a00344938013069e0c8c00188db00a6253c06d8242801f0114006892700260d3c0988653008e09cc12e826d009e236c029894f0b5a003a029c013007e05c2027c05b01560294677400d80260d3c1918073025e016c0258653008e01b416c827b001a0a9c11a8023039602ac27d81f6809704bc0254045808a249c026c2df07ba0232025c27d04c21f32022c16502620b7c2d680339202095c3e54013808a016c076814700260d34031847f0742036c0198999018a04bc335401380b603b400980030189004e025834b00f2) (q (ReplayFast.packedGroup 2 0x3b400c80010006001c01680050af615dc09b87b4800f00642bc8003800203b43db8001000e000c00485190f61000e00c8001000e1454001829501420a2c3d68cdd0f69000e0768019000e1454315897d002e00b40008005010a000c3da82830f650026000801c800f000400382c50b761a2430d801d0032) (ReplayFast.packedGroup 0 0x1c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20852 : (runProg 6 (evenMask 217) (s20852,get4 s20852 0) p20852).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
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
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [12] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h63 h64 h76 h78 h80 h88 h92 h103 h104 h108 h126 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u13 := (R (R (R (R Z6465 u24 24) u44 44) u88 88) u108 108)
  have u77 := (R (R (R (R Z6466 u24 24) u44 44) u88 88) u108 108)
  have u28 := (R (R (R (R (R Z7636 u24 24) u44 44) u88 88) u92 92) u108 108)
  have u40 := (R (R (R (R (R Z7660 u24 24) u44 44) u88 88) u104 104) u108 108)
  have u128 := (R (R (R (R (R Z7672 u24 24) u44 44) u64 64) u88 88) u108 108)
  have good : Claims4 f s20852 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5109 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1148,(R Z2238 u108 108),Z3464⟩,⟨⟨Z190,Z5281,Z190,Z190⟩,Z1412,(R u113 Z2552 113),Z3880⟩,⟨⟨(R u76 Z501 76),(R (R Z7235 u24 24) u88 88),(R u76 Z501 76),(R u76 Z501 76)⟩,Z1750,Z2772,Z4212⟩,⟨Z927,(R Z1972 u104 104),(R u63 Z3018 63),Z4795⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5131 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1199 u88 88),(R u45 Z2331 45),Z3583⟩,⟨⟨Z289,Z5555,Z289,Z289⟩,(R u93 Z1486 93),(R u113 Z2612 113),Z4006⟩,⟨⟨(R u76 Z548 76),(R (R Z7379 u44 44) u108 108),(R u76 Z548 76),(R u76 Z548 76)⟩,(R u103 Z1796 103),(R u103 Z2816 103),Z4302⟩,⟨Z980,(R (R u103 Z2028 103) u104 104),(R u28 Z3067 28),Z4864⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5153 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u28 Z1322 28),(R u109 (R u103 Z2419 103) 109),Z3647⟩,⟨⟨(R u103 Z335 103),Z5811,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u29 Z1555 29),Z2665,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R u80 Z760 80),(R (R (R (R Z7645 u24 24) u44 44) u88 88) u108 108),(R u80 Z760 80),(R u80 Z760 80)⟩,(R u40 Z1831 40),(R u128 Z2877 128),Z4514⟩,⟨Z1018,(R u109 Z2110 109),(R u63 (R Z3237 u61 61) 63),(R (R Z5068 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5187 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u28 Z1369 28),(R u113 Z2514 113),Z3763⟩,⟨⟨(R u80 Z381 80),(R (R Z6959 u24 24) u88 88),(R u80 Z381 80),(R u80 Z381 80)⟩,Z1606,(R u49 Z2693 49),(R (R Z4167 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7749 u44 44) u108 108),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u109 Z1906 109),(R u126 Z2979 126),(R (R Z4755 u14 14) u78 78)⟩,⟨Z1091,(R Z2184 u108 108),Z3333,(R (R Z5089 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5115 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1172 u24 24),(R u45 Z2297 45),Z3491⟩,⟨⟨(R u65 Z226 65),Z5349,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u28 Z1418 28),(R u113 Z2556 113),Z3884⟩,⟨⟨Z525,(R (R Z7273 u44 44) u108 108),Z525,Z525⟩,Z1754,Z2776,Z4234⟩,⟨Z933,(R Z1976 u104 104),Z3034,Z4817⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5135 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1260 29),(R u126 (R u109 Z2358 109) 126),Z3613⟩,⟨⟨Z296,Z5578,Z296,Z296⟩,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R u113 Z2616 113),(R (R Z4122 u14 14) u78 78)⟩,⟨⟨Z557,(R (R Z7506 u24 24) u88 88),Z557,Z557⟩,Z1800,(R u103 Z2823 103),Z4404⟩,⟨Z985,(R u40 Z2043 40),(R u128 Z3089 128),Z4890⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5160 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1343,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3665⟩,⟨⟨(R u103 Z342 103),(R (R Z6806 u24 24) u88 88),(R u103 Z342 103),(R u103 Z342 103)⟩,(R u29 Z1565 29),Z2670,(R (R Z4145 u14 14) u78 78)⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R (R Z7667 u24 24) u44 44) u88 88) u108 108),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,Z1848,(R u113 Z2921 113),Z4542⟩,⟨(R (R Z1037 u88 88) u92 92),(R u109 Z2122 109),(R u128 (R u126 Z3304 126) 128),(R (R Z5074 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5203,(R Z166 u12 12),(R Z166 u12 12)⟩,Z1380,(R u113 Z2518 113),Z3799⟩,⟨⟨(R u1 Z420 1),(R (R Z6978 u24 24) u88 88),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2720 113),(R (R Z4174 u14 14) u78 78)⟩,⟨⟨Z900,(R (R Z7779 u44 44) u108 108),Z900,Z900⟩,Z1924,Z2986,(R (R Z4759 u14 14) u78 78)⟩,⟨(R Z1117 u24 24),(R Z2188 u108 108),Z3353,(R (R Z5093 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5120 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1190,(R u109 Z2314 109),Z3506⟩,⟨⟨(R Z244 u77 77),Z5408,(R Z244 u77 77),(R Z244 u77 77)⟩,(R u28 Z1426 28),(R u49 Z2578 49),(R (R Z3979 u14 14) u78 78)⟩,⟨⟨(R u76 Z539 76),(R (R Z7320 u24 24) u88 88),(R u76 Z539 76),(R u76 Z539 76)⟩,Z1760,(R u126 Z2780 126),Z4254⟩,⟨Z957,(R u103 Z2020 103),(R Z3046 u127 127),Z4834⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5142 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u93 Z1287 93),(R u45 Z2383 45),Z3618⟩,⟨⟨Z300,Z5698,Z300,Z300⟩,(R u29 Z1505 29),Z2646,(R (R Z4127 u14 14) u78 78)⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R (R (R Z7571 u24 24) u44 44) u88 88) u108 108),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,Z1818,Z2840,Z4450⟩,⟨(R u28 Z991 28),(R u40 Z2047 40),(R u128 (R u126 Z3197 126) 128),(R (R Z5059 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5173 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1354 u92 92),(R u49 Z2505 49),Z3719⟩,⟨⟨(R u103 Z346 103),(R (R Z6823 u24 24) u88 88),(R u103 Z346 103),(R u103 Z346 103)⟩,(R u63 (R u29 Z1569 29) 63),Z2674,(R (R Z4151 u14 14) u78 78)⟩,⟨⟨(R u80 Z823 80),(R (R (R (R Z7671 u24 24) u44 44) u88 88) u108 108),(R u80 Z823 80),(R u80 Z823 80)⟩,(R (R Z1866 u104 104) u108 108),(R u113 Z2934 113),Z4676⟩,⟨Z1042,(R Z2158 u44 44),(R u128 Z3308 128),(R (R Z5078 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z5224,(R u76 Z175 76),(R u76 Z175 76)⟩,Z1403,(R u49 Z2528 49),Z3825⟩,⟨⟨(R Z455 u77 77),(R (R Z7116 u24 24) u88 88),(R Z455 u77 77),(R Z455 u77 77)⟩,(R u113 (R u65 Z1701 65) 113),Z2757,(R (R Z4179 u14 14) u78 78)⟩,⟨⟨Z907,(R (R Z7830 u44 44) u108 108),Z907,Z907⟩,(R u40 Z1937 40),(R u126 Z2990 126),(R (R Z4764 u14 14) u78 78)⟩,⟨Z1139,(R Z2211 u44 44),Z3417,(R (R Z5098 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5124 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1195 u88 88),(R u109 Z2322 109),Z3538⟩,⟨⟨Z277,Z5533,Z277,Z277⟩,(R u29 Z1470 29),(R u113 Z2602 113),Z3990⟩,⟨⟨(R u76 Z544 76),(R (R Z7355 u44 44) u108 108),(R u76 Z544 76),(R u76 Z544 76)⟩,Z1765,(R u63 Z2796 63),Z4276⟩,⟨Z969,(R (R u103 Z2024 103) u104 104),(R Z3051 u127 127),Z4850⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5148 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1304,(R u45 Z2395 45),Z3633⟩,⟨⟨Z329,Z5747,Z329,Z329⟩,(R u93 Z1531 93),Z2660,(R (R Z4135 u14 14) u78 78)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z7598 u44 44) u108 108),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,(R u40 Z1824 40),(R (R Z2862 u24 24) u64 64),Z4492⟩,⟨Z999,(R u40 (R Z2051 u39 39) 40),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z5063 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5179 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1358,(R u113 Z2509 113),Z3756⟩,⟨⟨(R u40 Z357 40),(R (R Z6905 u24 24) u88 88),(R u40 Z357 40),(R u40 Z357 40)⟩,(R u93 Z1590 93),Z2678,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7678 u24 24) u88 88),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R (R Z1870 u104 104) u108 108),(R u126 Z2973 126),(R (R Z4751 u14 14) u78 78)⟩,⟨(R u93 Z1077 93),Z2179,Z3320,(R (R Z5083 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5253,(R u76 Z182 76),(R u76 Z182 76)⟩,(R Z1408 u92 92),(R u49 Z2532 49),Z3854⟩,⟨⟨(R u76 Z489 76),(R (R Z7208 u44 44) u108 108),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1735,(R u126 Z2768 126),Z4194⟩,⟨Z922,Z1967,(R u63 Z3005 63),Z4781⟩,⟨(R Z1144 u88 88),Z2232,Z3428,(R (R Z5104 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5110 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1167,(R Z2239 u108 108),Z3465⟩,⟨⟨Z194,Z5304,Z194,Z194⟩,(R u28 Z1414 28),(R u113 Z2553 113),Z3881⟩,⟨⟨Z505,(R (R Z7250 u44 44) u108 108),Z505,Z505⟩,Z1751,Z2773,Z4216⟩,⟨Z930,(R Z1973 u104 104),Z3028,Z4796⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5132 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1200,(R u45 Z2334 45),Z3586⟩,⟨⟨Z292,Z5556,Z292,Z292⟩,(R u93 Z1489 93),(R u113 Z2613 113),Z4016⟩,⟨⟨Z550,(R (R Z7380 u44 44) u108 108),Z550,Z550⟩,(R u103 Z1797 103),Z2817,Z4314⟩,⟨Z981,(R u103 Z2029 103),(R u128 Z3079 128),Z4869⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5154 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u28 Z1323 28),(R u109 Z2421 109),Z3649⟩,⟨⟨(R u103 Z336 103),Z5863,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u29 Z1556 29),Z2666,(R (R Z4142 u14 14) u78 78)⟩,⟨⟨(R Z776 u77 77),(R (R Z7646 u24 24) u88 88),(R Z776 u77 77),(R Z776 u77 77)⟩,Z1834,(R (R Z2889 u88 88) u104 104),Z4530⟩,⟨Z1019,(R u109 Z2115 109),(R u128 (R u126 Z3301 126) 128),(R (R Z5069 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5196,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u28 Z1370 28),(R u113 Z2515 113),Z3764⟩,⟨⟨(R u80 Z390 80),(R (R (R (R Z6975 u24 24) u44 44) u88 88) u108 108),(R u80 Z390 80),(R u80 Z390 80)⟩,(R (R (R Z1630 u16 16) u24 24) u64 64),(R u113 Z2708 113),(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7750 u44 44) u108 108),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u109 (R u103 Z1911 103) 109),Z2982,(R (R Z4756 u14 14) u78 78)⟩,⟨Z1095,(R Z2185 u108 108),Z3335,(R (R Z5090 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5116 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,(R Z1173 u24 24),(R u45 Z2298 45),Z3498⟩,⟨⟨(R u65 Z227 65),Z5358,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u28 Z1420 28),(R u113 Z2557 113),Z3885⟩,⟨⟨Z530,(R (R Z7274 u44 44) u108 108),Z530,Z530⟩,Z1755,(R u126 Z2777 126),Z4236⟩,⟨Z934,(R u103 Z2015 103),Z3035,Z4822⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5138 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u29 Z1261 29),(R u109 Z2360 109),Z3614⟩,⟨⟨(R Z297 u78 78),Z5659,(R Z297 u78 78),(R Z297 u78 78)⟩,Z1500,(R u113 Z2617 113),(R (R Z4123 u14 14) u78 78)⟩,⟨⟨Z564,(R (R Z7524 u44 44) u108 108),Z564,Z564⟩,(R u103 Z1808 103),(R u103 Z2829 103),Z4408⟩,⟨Z986,(R u40 Z2044 40),(R (R Z3102 u92 92) u108 108),Z4898⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5161 u14 14) u78 78),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1350,(R u128 (R u80 Z2471 80) 128),Z3691⟩,⟨⟨Z343,(R (R Z6819 u24 24) u88 88),Z343,Z343⟩,(R u63 (R u29 Z1566 29) 63),Z2671,(R (R Z4146 u14 14) u78 78)⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R (R (R Z7668 u24 24) u44 44) u88 88) u108 108),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,Z1854,(R u113 Z2927 113),Z4556⟩,⟨(R Z1038 u88 88),(R u109 Z2128 109),(R u128 (R u126 Z3305 126) 128),(R (R Z5075 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z5205,(R Z167 u12 12),(R Z167 u12 12)⟩,Z1400,(R u113 Z2519 113),Z3813⟩,⟨⟨(R u65 Z441 65),(R (R Z6994 u44 44) u108 108),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u49 (R u1 Z1678 1) 49),(R Z2731 u125 125),(R (R Z4175 u14 14) u78 78)⟩,⟨⟨Z901,(R (R Z7820 u44 44) u108 108),Z901,Z901⟩,(R u40 Z1927 40),Z2987,(R (R Z4761 u14 14) u78 78)⟩,⟨Z1127,Z2189,Z3357,(R (R Z5095 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5121 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1191,(R u109 Z2315 109),Z3528⟩,⟨⟨Z247,Z5521,Z247,Z247⟩,(R u28 Z1428 28),(R u49 Z2579 49),(R (R Z3980 u14 14) u78 78)⟩,⟨⟨(R u76 Z541 76),(R (R Z7325 u44 44) u108 108),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1761,Z2783,Z4262⟩,⟨Z960,(R u103 Z2021 103),(R Z3047 u127 127),Z4838⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5143 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1292 93),(R u63 (R u45 Z2385 45) 63),Z3619⟩,⟨⟨Z308,Z5702,Z308,Z308⟩,(R u93 Z1527 93),Z2647,(R (R Z4130 u14 14) u78 78)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R (R Z7572 u24 24) u88 88),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,(R u40 Z1819 40),(R u40 Z2843 40),Z4454⟩,⟨Z992,(R u40 Z2048 40),(R u128 (R u126 Z3198 126) 128),(R (R Z5060 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5174 u14 14) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1355 u92 92),(R u113 Z2506 113),Z3722⟩,⟨⟨Z347,(R (R Z6825 u24 24) u88 88),Z347,Z347⟩,(R u93 Z1580 93),Z2675,(R (R Z4152 u14 14) u78 78)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R Z7673 u24 24) u88 88),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,(R Z1867 u104 104),(R u113 Z2939 113),Z4684⟩,⟨(R u29 Z1044 29),(R Z2159 u44 44),(R u128 Z3310 128),(R (R Z5079 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z5225,(R u76 Z176 76),(R u76 Z176 76)⟩,Z1404,(R u49 Z2529 49),Z3829⟩,⟨⟨Z459,(R (R Z7130 u44 44) u108 108),Z459,Z459⟩,(R u113 (R u65 Z1704 65) 113),(R u126 Z2762 126),(R (R Z4180 u14 14) u78 78)⟩,⟨Z908,(R u40 Z1940 40),(R u126 Z2991 126),(R (R Z4765 u14 14) u78 78)⟩,⟨Z1140,(R Z2212 u44 44),Z3422,(R (R Z5099 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5127 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1196 u88 88),(R (R u109 (R Z2328 u77 77) 109) u125 125),Z3540⟩,⟨⟨Z283,Z5535,Z283,Z283⟩,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R u113 Z2603 113),Z3996⟩,⟨⟨(R u76 Z545 76),(R (R Z7363 u44 44) u108 108),(R u76 Z545 76),(R u76 Z545 76)⟩,(R Z1788 u39 39),(R u63 Z2802 63),Z4278⟩,⟨Z970,(R (R u103 Z2025 103) u104 104),Z3052,Z4855⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5150 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1307,(R u63 (R u45 Z2398 45) 63),Z3637⟩,⟨⟨(R u103 Z330 103),Z5757,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u126 (R u93 Z1533 93) 126),Z2661,(R (R Z4136 u14 14) u78 78)⟩,⟨⟨(R Z750 u13 13),(R (R Z7612 u44 44) u108 108),(R Z750 u13 13),(R Z750 u13 13)⟩,(R u40 Z1825 40),Z2867,Z4494⟩,⟨(R u28 Z1003 28),(R u40 (R Z2052 u39 39) 40),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5064 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5180 u14 14) u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1359 u92 92),(R u113 Z2510 113),Z3758⟩,⟨⟨(R u40 Z360 40),Z6907,(R u40 Z360 40),(R u40 Z360 40)⟩,(R u93 Z1591 93),Z2679,(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7683 u24 24) u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R Z1894 u39 39),Z2975,(R (R Z4752 u14 14) u78 78)⟩,⟨(R u93 Z1082 93),Z2180,Z3321,(R (R Z5084 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z5255,(R u76 Z184 76),(R u76 Z184 76)⟩,(R Z1409 u92 92),(R u113 Z2549 113),Z3866⟩,⟨⟨Z495,(R (R Z7220 u44 44) u108 108),Z495,Z495⟩,Z1736,(R u126 Z2769 126),Z4200⟩,⟨Z923,Z1968,(R u63 Z3006 63),Z4785⟩,⟨(R Z1145 u88 88),Z2235,Z3460,(R (R Z5105 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5111 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1169 u24 24),(R Z2240 u108 108),Z3467⟩,⟨⟨(R u1 Z207 1),Z5330,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u28 Z1415 28),(R u113 Z2554 113),Z3882⟩,⟨⟨(R Z510 u78 78),(R (R Z7258 u44 44) u108 108),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1752,(R u126 Z2774 126),Z4220⟩,⟨Z931,(R Z1974 u104 104),Z3029,Z4810⟩⟩,⟨⟨⟨Z35,(R (R Z5133 u14 14) u78 78),Z35,Z35⟩,Z1254,(R u109 Z2356 109),Z3589⟩,⟨⟨(R Z294 u78 78),Z5569,(R Z294 u78 78),(R Z294 u78 78)⟩,(R u93 Z1490 93),(R u113 Z2614 113),Z4036⟩,⟨⟨Z554,(R (R Z7489 u24 24) u88 88),Z554,Z554⟩,(R u103 Z1798 103),(R u103 Z2819 103),Z4370⟩,⟨Z983,(R u40 Z2041 40),Z3080,Z4872⟩⟩,⟨⟨⟨Z87,(R (R Z5158 u14 14) u78 78),Z87,Z87⟩,Z1341,(R u109 (R u103 Z2423 103) 109),Z3651⟩,⟨⟨Z340,(R (R Z6719 u24 24) u88 88),Z340,Z340⟩,(R u63 (R u29 Z1557 29) 63),Z2667,(R (R Z4143 u14 14) u78 78)⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R (R Z7653 u24 24) u44 44) u88 88) u108 108),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,(R u40 Z1837 40),(R u49 Z2908 49),Z4534⟩,⟨Z1031,(R u109 Z2116 109),(R u128 (R u126 Z3302 126) 128),(R (R Z5070 u14 14) u78 78)⟩⟩,⟨⟨⟨Z139,Z5197,Z139,Z139⟩,Z1375,(R u113 Z2516 113),Z3767⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z6976 u24 24) u88 88),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R u128 (R u80 Z1642 80) 128),(R u113 Z2713 113),(R (R Z4171 u14 14) u78 78)⟩,⟨⟨Z883,(R (R Z7776 u44 44) u108 108),Z883,Z883⟩,(R u109 (R u103 Z1912 103) 109),(R u126 Z2984 126),(R (R Z4757 u14 14) u78 78)⟩,⟨Z1114,(R Z2186 u108 108),Z3339,(R (R Z5091 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5117 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1186,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3503⟩,⟨⟨(R u65 Z232 65),Z5373,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u28 Z1422 28),(R u113 Z2558 113),Z3886⟩,⟨⟨Z531,(R (R Z7275 u44 44) u108 108),Z531,Z531⟩,Z1756,(R u126 Z2778 126),Z4240⟩,⟨Z936,(R u103 Z2016 103),Z3041,Z4823⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5139 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1281 93),(R u126 (R u109 Z2361 109) 126),Z3615⟩,⟨⟨(R Z298 u78 78),Z5668,(R Z298 u78 78),(R Z298 u78 78)⟩,(R u29 Z1501 29),Z2628,(R (R Z4124 u14 14) u78 78)⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R (R Z7532 u44 44) u108 108),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,(R u103 Z1809 103),(R u103 Z2832 103),Z4422⟩,⟨Z988,(R u40 Z2045 40),(R u128 (R u126 Z3195 126) 128),(R (R Z5057 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5162 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1351,(R u128 (R u80 Z2477 80) 128),Z3707⟩,⟨⟨(R u103 Z344 103),(R (R Z6820 u24 24) u88 88),(R u103 Z344 103),(R u103 Z344 103)⟩,(R u29 Z1567 29),Z2672,(R (R Z4147 u14 14) u78 78)⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R (R (R Z7669 u24 24) u44 44) u88 88) u108 108),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,Z1860,(R u113 Z2928 113),Z4606⟩,⟨(R (R Z1040 u88 88) u92 92),Z2133,(R u128 (R u126 Z3306 126) 128),(R (R Z5076 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5208,(R u76 Z172 76),(R u76 Z172 76)⟩,Z1401,(R u113 Z2521 113),Z3820⟩,⟨⟨(R u65 Z446 65),(R (R Z7017 u44 44) u108 108),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u49 (R u1 Z1679 1) 49),Z2734,(R (R Z4176 u14 14) u78 78)⟩,⟨⟨Z904,(R (R Z7821 u44 44) u108 108),Z904,Z904⟩,Z1934,Z2988,(R (R Z4762 u14 14) u78 78)⟩,⟨Z1128,Z2209,Z3390,(R (R Z5096 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5122 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,(R u109 Z2318 109),Z3531⟩,⟨⟨Z263,Z5527,Z263,Z263⟩,(R u28 Z1431 28),(R u49 Z2587 49),Z3984⟩,⟨⟨(R u76 Z542 76),(R (R (R (R Z7336 u24 24) u44 44) u88 88) u108 108),(R u76 Z542 76),(R u76 Z542 76)⟩,Z1762,Z2787,Z4266⟩,⟨Z967,(R u103 Z2022 103),(R Z3048 u127 127),Z4845⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5144 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1293 93),(R u45 Z2386 45),Z3620⟩,⟨⟨Z314,Z5708,Z314,Z314⟩,(R u93 Z1528 93),Z2649,(R (R Z4131 u14 14) u78 78)⟩,⟨⟨Z724,(R (R Z7576 u24 24) u88 88),Z724,Z724⟩,Z1821,(R u40 Z2846 40),Z4458⟩,⟨(R u28 Z997 28),(R u40 Z2049 40),(R u128 (R u126 Z3199 126) 128),(R (R Z5061 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5175 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1356 u92 92),(R u113 Z2507 113),Z3724⟩,⟨⟨Z353,(R (R Z6841 u44 44) u108 108),Z353,Z353⟩,(R u93 Z1581 93),Z2676,(R (R Z4154 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7674 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R Z1868 u108 108),(R Z2942 u125 125),Z4694⟩,⟨(R u93 Z1070 93),Z2170,(R u128 (R Z3315 u127 127) 128),(R (R Z5081 u14 14) u78 78)⟩⟩,⟨⟨⟨Z179,Z5229,Z179,Z179⟩,Z1406,(R u49 Z2530 49),Z3830⟩,⟨⟨(R Z483 u12 12),(R (R Z7152 u44 44) u108 108),(R Z483 u12 12),(R Z483 u12 12)⟩,(R u113 (R u65 Z1705 65) 113),Z2763,Z4190⟩,⟨Z920,Z1956,Z2996,Z4768⟩,⟨(R Z1142 u88 88),Z2229,Z3424,(R (R Z5102 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5128 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1197 u88 88),Z2329,Z3581⟩,⟨⟨Z285,Z5536,Z285,Z285⟩,(R u93 Z1484 93),(R u113 Z2604 113),Z3998⟩,⟨⟨(R u76 Z546 76),(R (R Z7377 u44 44) u108 108),(R u76 Z546 76),(R u76 Z546 76)⟩,Z1789,(R u63 Z2805 63),Z4280⟩,⟨Z971,(R (R u103 Z2026 103) u104 104),(R u28 Z3056 28),Z4856⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5151 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u28 Z1309 28),(R u109 Z2409 109),Z3642⟩,⟨⟨Z332,Z5798,Z332,Z332⟩,(R u126 (R u93 Z1535 93) 126),Z2662,(R (R Z4138 u14 14) u78 78)⟩,⟨⟨(R u80 Z755 80),(R (R Z7613 u44 44) u108 108),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1828,(R u128 Z2868 128),Z4496⟩,⟨(R u28 Z1004 28),Z2083,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5066 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5183 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1360,(R u113 Z2512 113),Z3759⟩,⟨⟨(R u40 Z366 40),(R (R Z6910 u44 44) u108 108),(R u40 Z366 40),(R u40 Z366 40)⟩,(R u93 Z1593 93),Z2680,(R (R Z4164 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7734 u44 44) u108 108),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u109 (R u103 Z1899 103) 109),Z2976,(R (R Z4753 u14 14) u78 78)⟩,⟨(R u93 Z1083 93),Z2182,Z3323,(R (R Z5085 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z5265,(R u76 Z185 76),(R u76 Z185 76)⟩,(R Z1410 u92 92),(R u113 Z2550 113),Z3868⟩,⟨⟨(R u76 Z499 76),(R (R Z7228 u24 24) u88 88),(R u76 Z499 76),(R u76 Z499 76)⟩,Z1737,Z2770,Z4202⟩,⟨Z924,Z1969,Z3009,Z4789⟩,⟨Z1146,(R Z2236 u108 108),Z3462,(R (R Z5106 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5112 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1170 u24 24),Z2241,Z3489⟩,⟨⟨(R u65 Z221 65),Z5335,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u28 Z1417 28),(R u113 Z2555 113),Z3883⟩,⟨⟨Z512,(R (R Z7272 u44 44) u108 108),Z512,Z512⟩,Z1753,(R u126 Z2775 126),Z4232⟩,⟨Z932,Z1975,Z3033,Z4815⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5134 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u29 Z1255 29),(R u109 Z2357 109),Z3591⟩,⟨⟨(R Z295 u78 78),Z5574,(R Z295 u78 78),(R Z295 u78 78)⟩,(R u93 Z1493 93),(R u113 Z2615 113),Z4038⟩,⟨⟨Z555,(R (R (R (R Z7505 u24 24) u44 44) u88 88) u108 108),Z555,Z555⟩,Z1799,Z2820,Z4378⟩,⟨Z984,(R u40 Z2042 40),(R u128 Z3083 128),Z4873⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5159 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1342,Z2435,Z3663⟩,⟨⟨(R u103 Z341 103),(R (R Z6794 u24 24) u88 88),(R u103 Z341 103),(R u103 Z341 103)⟩,(R u29 Z1564 29),Z2668,(R (R Z4144 u14 14) u78 78)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z7654 u24 24) u88 88),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,Z1847,(R Z2916 u61 61),Z4538⟩,⟨(R (R Z1036 u88 88) u92 92),(R u109 Z2121 109),(R u128 (R u126 Z3303 126) 128),(R (R Z5073 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5198,(R Z163 u12 12),(R Z163 u12 12)⟩,Z1376,(R u113 Z2517 113),Z3773⟩,⟨⟨(R u1 Z408 1),(R (R Z6977 u24 24) u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2719 113),(R (R Z4172 u14 14) u78 78)⟩,⟨⟨Z894,(R (R Z7778 u44 44) u108 108),Z894,Z894⟩,(R u109 Z1917 109),(R u126 Z2985 126),(R (R Z4758 u14 14) u78 78)⟩,⟨(R Z1116 u24 24),Z2187,Z3351,(R (R Z5092 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5118 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1187,(R u109 Z2313 109),Z3505⟩,⟨⟨(R u65 Z233 65),Z5386,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u28 Z1424 28),Z2574,(R (R Z3978 u14 14) u78 78)⟩,⟨⟨(R Z536 u12 12),(R (R Z7313 u44 44) u108 108),(R Z536 u12 12),(R Z536 u12 12)⟩,Z1759,Z2779,Z4244⟩,⟨Z941,(R u103 Z2019 103),Z3045,Z4829⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5141 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u93 Z1286 93),(R u126 (R u109 Z2363 109) 126),Z3617⟩,⟨⟨(R Z299 u78 78),Z5676,(R Z299 u78 78),(R Z299 u78 78)⟩,(R u29 Z1502 29),Z2645,(R (R Z4126 u14 14) u78 78)⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z7546 u44 44) u108 108),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,Z1815,(R Z2835 u127 127),Z4426⟩,⟨Z989,(R u40 Z2046 40),(R u128 (R u126 Z3196 126) 128),(R (R Z5058 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5172 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1353,(R u49 Z2498 49),Z3708⟩,⟨⟨(R u103 Z345 103),(R (R (R (R Z6822 u24 24) u44 44) u88 88) u108 108),(R u103 Z345 103),(R u103 Z345 103)⟩,(R u63 (R u29 Z1568 29) 63),Z2673,(R (R Z4148 u14 14) u78 78)⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R (R Z7670 u24 24) u44 44) u88 88) u108 108),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,(R (R Z1865 u104 104) u108 108),(R u113 Z2933 113),Z4608⟩,⟨(R (R Z1041 u88 88) u92 92),Z2156,(R u128 Z3307 128),(R (R Z5077 u14 14) u78 78)⟩⟩,⟨⟨⟨Z173,Z5223,Z173,Z173⟩,Z1402,(R u49 Z2523 49),Z3823⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z7111 u24 24) u44 44) u88 88) u108 108),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u113 (R u65 Z1695 65) 113),Z2750,(R (R Z4178 u14 14) u78 78)⟩,⟨⟨Z906,(R (R Z7823 u44 44) u108 108),Z906,Z906⟩,(R u40 Z1936 40),(R u126 Z2989 126),(R (R Z4763 u14 14) u78 78)⟩,⟨Z1138,(R Z2210 u44 44),Z3413,(R (R Z5097 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5123 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1193,(R u109 Z2319 109),Z3536⟩,⟨⟨Z276,Z5529,Z276,Z276⟩,(R u28 (R Z1437 u12 12) 28),(R u49 Z2591 49),Z3986⟩,⟨⟨(R u76 Z543 76),(R (R Z7341 u24 24) u88 88),(R u76 Z543 76),(R u76 Z543 76)⟩,Z1763,(R u63 Z2789 63),Z4270⟩,⟨Z968,(R u103 Z2023 103),(R Z3050 u127 127),Z4846⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5145 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1299 93),(R u63 (R u45 Z2394 45) 63),Z3632⟩,⟨⟨(R Z323 u39 39),Z5718,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u126 (R u93 Z1530 93) 126),Z2651,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z7590 u44 44) u108 108),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,Z1822,(R u40 Z2852 40),Z4470⟩,⟨(R u28 Z998 28),(R u40 Z2050 40),(R u126 (R Z3209 u125 125) 126),(R (R Z5062 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5178 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1357 u92 92),(R u113 Z2508 113),Z3735⟩,⟨⟨Z354,(R (R Z6863 u44 44) u108 108),Z354,Z354⟩,(R u93 Z1582 93),Z2677,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7676 u24 24) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R (R Z1869 u104 104) u108 108),Z2946,Z4696⟩,⟨(R u93 Z1076 93),Z2171,Z3319,(R (R Z5082 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5247,(R u76 Z181 76),(R u76 Z181 76)⟩,(R Z1407 u92 92),(R u49 Z2531 49),Z3833⟩,⟨⟨(R u76 Z488 76),(R (R Z7154 u44 44) u108 108),(R u76 Z488 76),(R u76 Z488 76)⟩,Z1723,Z2764,Z4192⟩,⟨Z921,Z1957,Z2999,Z4772⟩,⟨(R Z1143 u88 88),Z2230,Z3427,(R (R Z5103 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5129 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,(R Z1198 u88 88),(R u45 Z2330 45),Z3582⟩,⟨⟨Z286,Z5539,Z286,Z286⟩,(R u93 Z1485 93),(R u113 Z2605 113),Z4002⟩,⟨⟨(R u76 Z547 76),(R (R Z7378 u44 44) u108 108),(R u76 Z547 76),(R u76 Z547 76)⟩,(R Z1791 u39 39),(R Z2810 u39 39),Z4286⟩,⟨Z979,(R (R u103 Z2027 103) u104 104),(R u28 Z3061 28),Z4859⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5152 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u28 Z1321 28),(R u109 (R u103 Z2410 103) 109),Z3644⟩,⟨⟨(R u103 Z333 103),Z5803,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1553,Z2664,(R (R Z4139 u14 14) u78 78)⟩,⟨⟨(R u80 Z758 80),(R (R Z7643 u24 24) u88 88),(R u80 Z758 80),(R u80 Z758 80)⟩,(R u40 Z1830 40),(R u128 Z2871 128),Z4504⟩,⟨(R u28 Z1009 28),(R u45 Z2084 45),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z5067 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5184 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u28 Z1368 28),(R u113 Z2513 113),Z3762⟩,⟨⟨Z380,(R (R Z6947 u24 24) u88 88),Z380,Z380⟩,(R Z1604 u127 127),(R u49 Z2682 49),(R (R Z4166 u14 14) u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7748 u44 44) u108 108),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u109 Z1905 109),(R u126 Z2978 126),(R (R Z4754 u14 14) u78 78)⟩,⟨(R u93 Z1088 93),(R Z2183 u108 108),Z3325,(R (R Z5088 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u76 Z187 76),Z5278,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1411 u92 92),(R u113 Z2551 113),Z3875⟩,⟨⟨(R u76 Z500 76),(R (R (R (R Z7231 u24 24) u44 44) u88 88) u108 108),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1749,(R u126 Z2771 126),Z4210⟩,⟨Z926,(R Z1971 u104 104),(R u63 Z3016 63),Z4790⟩,⟨(R Z1147 u88 88),(R Z2237 u108 108),Z3463,(R (R Z5108 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20852 ok20852)
