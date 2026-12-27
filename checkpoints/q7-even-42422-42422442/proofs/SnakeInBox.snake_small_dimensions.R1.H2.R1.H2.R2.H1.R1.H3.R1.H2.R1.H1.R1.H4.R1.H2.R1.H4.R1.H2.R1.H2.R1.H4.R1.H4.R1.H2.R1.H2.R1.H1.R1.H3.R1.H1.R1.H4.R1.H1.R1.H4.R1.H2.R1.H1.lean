import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1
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
private def s37144 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 6125057697579801018376) (lf 57349)) (node (lf 1286299) (lf 7379472327789397770256) (lf 1286299) (lf 1286299)) (node (lf 2056371) (lf 117658348077086) (lf 2056371) (lf 2056371)) (node (lf 1892515) (lf 828747552714588168) (lf 1892515) (lf 1892515))) (node (node (lf 1122313) (lf 83567984533528) (lf 7231952420594004721684) (lf 1122313)) (node (lf 2751782949) (lf 6641539518842936737816) (lf 2751782949) (lf 2751782949)) (node (lf 954873085387358340) (lf 963886874261880872) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 893029) (lf 1071941932995690510) (lf 893029) (lf 893029))) (node (node (lf 96217938911371) (lf 783720904101576748) (lf 135253889826896) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 123155503644696) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 53331750395977) (lf 7896026214343152943150) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577650871) (lf 16846028880) (lf 16577650871) (lf 16577650871))) (node (node (lf 117110136348821) (lf 139646433067075) (lf 8781713137456840015942) (lf 117110136348821)) (node (lf 65424633258007) (lf 900805692481929244) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054145634376) (lf 139650191573046) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 3375389) (lf 1044942876092203076) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597575) (lf 3309929) (lf 7305793433487435923464) (lf 1597575)) (node (lf 1302559) (lf 98965710602256) (lf 1302559) (lf 1302559)) (node (lf 12953559213) (lf 954857684640038952) (lf 12953559213) (lf 12953559213)) (node (lf 6778560549) (lf 1107970729612066824) (lf 6778560549) (lf 6778560549))) (node (node (lf 684626317392527492) (lf 878297595318222876) (lf 7305649325995941199894) (lf 684626317392527492)) (node (lf 3825541129) (lf 963853888912687128) (lf 3825541129) (lf 3825541129)) (node (lf 1646665) (lf 810742496027377708) (lf 1646665) (lf 1646665)) (node (lf 1144045712696983726) (lf 891797948303196180) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 44531361882121) (lf 13087653934) (lf 8560118002699601379364) (lf 44531361882121)) (node (lf 4362444817) (lf 7822131141761518780444) (lf 4362444817) (lf 4362444817)) (node (lf 14430150867) (lf 116559910174766) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 1130511269615927332) (lf 2056427) (lf 2056427))) (node (node (lf 47832447049751) (lf 1144037463741677664) (lf 47832447049751) (lf 47832447049751)) (node (lf 135801968320663) (lf 900806791724859422) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 139650862661696) (lf 1728715) (lf 1728715)) (node (lf 3162407) (lf 1071965573368102982) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9463472261) (lf 3473789) (lf 108861046964236) (lf 9463472261)) (node (lf 1351843) (lf 9371810759746200797200) (lf 1351843) (lf 1351843)) (node (lf 8523341855) (lf 900818886352863272) (lf 8523341855) (lf 8523341855)) (node (lf 7047274535) (lf 1130512367516958732) (lf 7047274535) (lf 7047274535))) (node (node (lf 42333143932939) (lf 819741998096760862) (lf 101166210285606) (lf 42333143932939)) (node (lf 59926403964941) (lf 95667712540696) (lf 59926403964941) (lf 59926403964941)) (node (lf 57729259970569) (lf 7896071249239915102252) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577896691) (lf 747682760361295894) (lf 16577896691) (lf 16577896691))) (node (node (lf 10134659219) (lf 954870335600754742) (lf 8560181054193896308774) (lf 10134659219)) (node (lf 64324987412517) (lf 6641602571436743295004) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704470204565) (lf 7822284277342989189172) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114603713) (lf 891803996086911014) (lf 17114603713) (lf 17114603713))) (node (node (lf 118208171532423) (lf 6641530507245635469328) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339638497305) (lf 7084333437505344225310) (lf 31339638497305) (lf 31339638497305)) (node (lf 761885) (lf 8265105225299742343240) (lf 761885) (lf 761885)) (node (lf 3522875) (lf 1130533264412213352) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2617368583) (lf 79169937760272) (lf 82473304375316) (lf 2617368583)) (node (lf 1026915284114751620) (lf 5829873772398985314328) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 614467) (lf 954868679756480552) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 16845488142) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907479523466) (lf 100059182333987) (lf 108864805060676) (lf 774704907479523466)) (node (lf 1433647) (lf 7896026202248525037592) (lf 1433647) (lf 1433647)) (node (lf 936859236700815496) (lf 7896161321232462676012) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16443416757) (lf 1130537656955863062) (lf 16443416757) (lf 16443416757))) (node (node (lf 46732801187861) (lf 13422362691) (lf 8560181070686570725444) (lf 46732801187861)) (node (lf 134702591025317) (lf 98966515908636) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 864791189114060854) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 891813891691561016) (lf 3227913) (lf 3227913))) (node (node (lf 31337759285257) (lf 9371657637358869921808) (lf 31337759285257) (lf 31337759285257)) (node (lf 499739) (lf 864777994974527518) (lf 499739) (lf 499739)) (node (lf 843877) (lf 8265105231896812109908) (lf 843877) (lf 843877)) (node (lf 3260743) (lf 78074452492296) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 155655) (lf 3408225) (lf 8781388844198808289288) (lf 155655)) (node (lf 1286173) (lf 8264916043329066860560) (lf 1286173) (lf 1286173)) (node (lf 9224227824150015983770) (lf 8265096195010743402526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990851) (lf 891797947497889800) (lf 1990851) (lf 1990851))) (node (node (lf 79791760533807327459983364) (lf 954870333587488792) (lf 8707745989688981749780) (lf 79791760533807327459983364)) (node (lf 3825541159) (lf 7822131139562495524888) (lf 3825541159) (lf 3825541159)) (node (lf 1630279) (lf 1144031961552699432) (lf 1630279) (lf 1630279)) (node (lf 7315497005) (lf 698140415546802196) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 900814488306475052) (lf 135255500439656) (lf 783705509597364358)) (node (lf 4362461229) (lf 9371900836136794882072) (lf 4362461229) (lf 4362461229)) (node (lf 5436448785) (lf 105564793733166) (lf 5436448785) (lf 5436448785)) (node (lf 16577896681) (lf 16846258284) (lf 16577896681) (lf 16577896681))) (node (node (lf 7822230220957885309074) (lf 14362001475) (lf 8781713156148537688168) (lf 7822230220957885309074)) (node (lf 93696104703966975552176150) (lf 1144000075715411996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1549291054011318296) (lf 9371909859828724056118) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 3522845) (lf 1071964473856475204) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3162487) (lf 8781532959386884407304) (lf 7158066364012550996100)) (node (lf 10551816850382935736334) (lf 7379517363785671557136) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12684992669) (lf 810743593928343592) (lf 12684992669) (lf 12684992669)) (node (lf 15638241445) (lf 1130484879725854732) (lf 15638241445) (lf 15638241445))) (node (node (lf 900803498022609030) (lf 107212853313564) (lf 8781478923887937257494) (lf 900803498022609030)) (node (lf 1400875) (lf 6715389545532692463640) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 8264952087519248678956) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144045712696983726) (lf 1044920335634071572) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 79724190736521) (lf 878307492533633076) (lf 8560172045895129923620) (lf 79724190736521)) (node (lf 532521) (lf 774704900767809564) (lf 532521) (lf 532521)) (node (lf 14430134419) (lf 7896161322331974303790) (lf 14430134419) (lf 14430134419)) (node (lf 1711431637323710524) (lf 1062939682415673380) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 100615582834835) (lf 6346364587667236257808) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1008893184392364062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 8265105220901695832128) (lf 1663131) (lf 1663131)) (node (lf 3326247) (lf 1107994370387132486) (lf 3326247) (lf 3326247)))) (node (node (node (lf 10000375941) (lf 3383707) (lf 7674674273965792755724) (lf 10000375941)) (node (lf 1351717) (lf 9371846788543219826704) (lf 1351717) (lf 1351717)) (node (lf 17114341567) (lf 963869282075574312) (lf 17114341567) (lf 17114341567)) (node (lf 7986798663) (lf 1062934733606715404) (lf 7986798663) (lf 7986798663))) (node (node (lf 42333143932933) (lf 10603749406) (lf 127554489745446) (lf 42333143932933)) (node (lf 59926403915789) (lf 9371729699350954491928) (lf 59926403915789) (lf 59926403915789)) (node (lf 7047028745) (lf 7822320301741961707564) (lf 7047028745) (lf 7047028745)) (node (lf 16577880243) (lf 882790749182656534) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161207443) (lf 1144021519950659638) (lf 7305793459875714990136) (lf 14161207443)) (node (lf 64325255864341) (lf 94568469331996) (lf 64325255864341) (lf 64325255864341)) (node (lf 1098995421161226388) (lf 109963242962996) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3187075) (lf 1044926383417786406) (lf 3187075) (lf 3187075))) (node (node (lf 7895918115861830975622) (lf 7822122127965194256400) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719541) (lf 7822203200455068467230) (lf 106115288719541) (lf 106115288719541)) (node (lf 123160135106716) (lf 15033172044) (lf 123160135106716) (lf 123160135106716)) (node (lf 3506497) (lf 1108013062084804712) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 107762072190996) (lf 4765048839)) (node (lf 30239724216359) (lf 6641530511643681980440) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 13422362664) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 1130494775464869902) (lf 15638257865) (lf 15638257865))) (node (node (lf 17043571204107) (lf 5100601379) (lf 130855037943876) (lf 17043571204107)) (node (lf 25841409253391) (lf 7822284261949826400280) (lf 25841409253391) (lf 25841409253391)) (node (lf 1044949476249731208) (lf 9371954890327439704108) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826975260727) (lf 16845668388) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117108257235091) (lf 1008916280780783688) (lf 8560226106682844512324) (lf 117108257235091)) (node (lf 134702322458773) (lf 7379517370382741323804) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 8265006136212335362102) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 1044936279022436408) (lf 3178765) (lf 3178765))) (node (node (lf 84122774184073) (lf 819734300642836496) (lf 84122774184073) (lf 84122774184073)) (node (lf 11584834534455200006170) (lf 9371810767442782191646) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 843843) (lf 1130480481410842632) (lf 843843) (lf 843843)) (node (lf 3391821) (lf 6124994647185017716744) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3539297) (lf 7674593206973476683784) (lf 1106053)) (node (lf 85837127663780156267462668) (lf 7379481334988652527632) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532541) (lf 9371954882630858309662) (lf 532541) (lf 532541)) (node (lf 7852597349) (lf 1044920334828765192) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605869320014209028) (lf 1143997876691820568) (lf 101165136543766) (lf 79791760605869320014209028)) (node (lf 57728185999399) (lf 783709901133512728) (lf 57728185999399) (lf 57728185999399)) (node (lf 98531217821732469624815622) (lf 7379481350381815316524) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906717868) (lf 738675560972320788) (lf 15906717868) (lf 15906717868))) (node (node (lf 1187857) (lf 13087637548) (lf 135256305746036) (lf 1187857)) (node (lf 3154452497) (lf 711654505716105244) (lf 3154452497) (lf 3154452497)) (node (lf 6510223377) (lf 9371810776238875213870) (lf 6510223377) (lf 6510223377)) (node (lf 16577798329) (lf 16846323828) (lf 16577798329) (lf 16577798329))) (node (node (lf 1237015) (lf 17046683715) (lf 1237015) (lf 1237015)) (node (lf 101717107957911) (lf 139648446742556) (lf 101717107957911) (lf 101717107957911)) (node (lf 1810643) (lf 9371846814931498893376) (lf 1810643) (lf 1810643)) (node (lf 3490079) (lf 1107993270875504708) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483101701) (lf 3342711) (lf 8781541966586139164680) (lf 2483101701)) (node (lf 999886538786652302) (lf 7896026197850478526480) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592303) (lf 95662612267048) (lf 4362592303) (lf 4362592303)) (node (lf 16443547845) (lf 738675560435449868) (lf 16443547845) (lf 16443547845))) (node (node (lf 2885787659) (lf 963877533110681628) (lf 101166076067876) (lf 2885787659)) (node (lf 11611234443) (lf 7895981166252251250712) (lf 11611234443) (lf 11611234443)) (node (lf 7047028807) (lf 100067101294636) (lf 7047028807) (lf 7047028807)) (node (lf 7449944145) (lf 1130534358286712852) (lf 7449944145) (lf 7449944145))) (node (node (lf 79724123619464) (lf 12080144436) (lf 8781695104366632828964) (lf 79724123619464)) (node (lf 3691421747) (lf 900805692213231644) (lf 3691421747) (lf 3691421747)) (node (lf 5704818709) (lf 9371909855430677545006) (lf 5704818709) (lf 5704818709)) (node (lf 210015244697662) (lf 1098968479434702884) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 118208171548823) (lf 684626313297985552) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737953558581) (lf 7084324430306089467934) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321741) (lf 1144024264971223112) (lf 6510321741) (lf 6510321741)) (node (lf 3359031) (lf 1062963871671484496) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3539327) (lf 101164599672846) (lf 13221666949)) (node (lf 88255274378863047984037892) (lf 1143993478645645328) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819226783) (lf 900819985864507432) (lf 12819226783) (lf 12819226783)) (node (lf 16577798375) (lf 1098963530625744908) (lf 16577798375) (lf 16577798375))) (node (node (lf 95117487743115) (lf 1144001175226966046) (lf 107764488110136) (lf 95117487743115)) (node (lf 130304812884133) (lf 98966247473176) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035271) (lf 954857684640301100) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852679253) (lf 936833944711200790) (lf 7852679253) (lf 7852679253))) (node (node (lf 15944596496403) (lf 12885450816) (lf 8560181064089500958776) (lf 15944596496403)) (node (lf 93091568025198314593222676) (lf 6641611578635998052380) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 7986667591) (lf 12080218164) (lf 7986667591) (lf 7986667591)) (node (lf 3260675) (lf 1071947981182058534) (lf 3260675) (lf 3260675))) (node (node (lf 7896026205551422750854) (lf 6420178585559972954128) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526455) (lf 810734799445983262) (lf 12953526455) (lf 12953526455)) (node (lf 17114587351) (lf 1144030862041055308) (lf 17114587351) (lf 17114587351)) (node (lf 3195205) (lf 1099009161364930670) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 1008913528579162128) (lf 129752305074196) (lf 13355786375)) (node (lf 88859811120685952352403462) (lf 85772107743256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926090784102505085681668) (lf 622632) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040960235) (lf 1130511268139532302) (lf 16040960235) (lf 16040960235))) (node (node (lf 25840603750407) (lf 1597480) (lf 127556637229126) (lf 25840603750407)) (node (lf 131403384971407) (lf 7822320290746845429784) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 98967723868206) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114783987) (lf 16845832248) (lf 17114783987) (lf 17114783987))) (node (node (lf 86321931657349) (lf 622659) (lf 8781695121958818873412) (lf 86321931657349)) (node (lf 9002839869819446395028) (lf 8264961085922410414108) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167561) (lf 8265042165009354391606) (lf 5839167561) (lf 5839167561)) (node (lf 3211535) (lf 1130534360702631992) (lf 3211535) (lf 3211535))) (node (node (lf 828746454143238280) (lf 9664004112) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548443) (lf 8265042151815214858270) (lf 1548443) (lf 1548443)) (node (lf 1892581) (lf 698140414741495816) (lf 1892581) (lf 1892581)) (node (lf 3178841) (lf 101164197019656) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 7231952413996934955016) (lf 1597573)) (node (lf 990878240020267148) (lf 8264925050528321617936) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094009373) (lf 864785690750451752) (lf 4094009373) (lf 4094009373)) (node (lf 7315693637) (lf 1071941932593037320) (lf 7315693637) (lf 7315693637))) (node (node (lf 84122371432581) (lf 89620666974236) (lf 129752439291926) (lf 84122371432581)) (node (lf 7046766629) (lf 900803493189976088) (lf 7046766629) (lf 7046766629)) (node (lf 963880284776317062) (lf 7895990184446622285868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8523735087) (lf 828747553519894548) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973577) (lf 900815593925050414) (lf 8707610890496253411364) (lf 1140973577)) (node (lf 385041) (lf 6715326497336932417564) (lf 385041) (lf 385041)) (node (lf 14027391120) (lf 11677564974) (lf 14027391120) (lf 14027391120)) (node (lf 1908921) (lf 1130494776941264932) (lf 1908921) (lf 1908921))) (node (node (lf 47832447000599) (lf 1144030862041055299) (lf 47832447000599) (lf 47832447000599)) (node (lf 100617327796375) (lf 9371909845535072895004) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 1144019866924712000) (lf 1827027) (lf 1827027)) (node (lf 3227941) (lf 1044943975603830854) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4630618117) (lf 3375485) (lf 78074720927756) (lf 4630618117)) (node (lf 303139) (lf 864770298393133072) (lf 303139) (lf 303139)) (node (lf 4228309023) (lf 1008901980485435432) (lf 4228309023) (lf 4228309023)) (node (lf 1892455) (lf 828747552983023628) (lf 1892455) (lf 1892455))) (node (node (lf 13624270987) (lf 774706001822973982) (lf 127554355527716) (lf 13624270987)) (node (lf 15771984011) (lf 6715398552731947221016) (lf 15771984011) (lf 15771984011)) (node (lf 57729796874309) (lf 9371765739143089799212) (lf 57729796874309) (lf 57729796874309)) (node (lf 893033) (lf 10403102742) (lf 893033) (lf 893033))) (node (node (lf 114358941237384) (lf 1144021519816441908) (lf 8560118003799113007142) (lf 114358941237384)) (node (lf 12282388627) (lf 963856087935942684) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 8264961099116549947444) (lf 134704470319301) (lf 134704470319301)) (node (lf 17114718399) (lf 828753601303609382) (lf 17114718399) (lf 17114718399))) (node (node (lf 100615985488019) (lf 9371630615761105649680) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953558553) (lf 7895981169550786134046) (lf 35737953558553) (lf 35737953558553)) (node (lf 761941) (lf 139651399532616) (lf 761941) (lf 761941)) (node (lf 3277113) (lf 1098992668690514000) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1543577607) (lf 107212047712272) (lf 129751902421006) (lf 1543577607)) (node (lf 125906229502117) (lf 139647641436176) (lf 125906229502117) (lf 125906229502117)) (node (lf 1441187619047702584) (lf 1008906378532012072) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 698139315632504846) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293082253) (lf 107214061027368) (lf 129754720993336) (lf 95118293082253)) (node (lf 1062944631225090188) (lf 7379517368183718068248) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912455598217) (lf 116559775957036) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662549) (lf 1130533258909286422) (lf 16443662549) (lf 16443662549))) (node (node (lf 46731190542357) (lf 1144019866924638272) (lf 8707908139066776682552) (lf 46731190542357)) (node (lf 134702322573461) (lf 95667980976156) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116164807) (lf 123157382692916) (lf 135804116164807) (lf 135804116164807)) (node (lf 3514795) (lf 1107976778201088038) (lf 3514795) (lf 3514795))) (node (node (lf 1677910037) (lf 711647911062257680) (lf 1677910037) (lf 1677910037)) (node (lf 12416622745) (lf 7084369466302363254814) (lf 12416622745) (lf 12416622745)) (node (lf 193520556802128) (lf 139652204838996) (lf 193520556802128) (lf 193520556802128)) (node (lf 3342661) (lf 1108019659154571380) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208417415) (lf 783709901133471768) (lf 7231862348601457147924) (lf 11208417415)) (node (lf 1035927981531652258) (lf 9371648634557661675544) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 125908377215173) (lf 14227767336) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943787) (lf 1130517865209397262) (lf 16040943787) (lf 16040943787))) (node (node (lf 96216999387275) (lf 123151745089571) (lf 127557308317776) (lf 96216999387275)) (node (lf 131404458745999) (lf 1008889885857775640) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344827885064449117683724) (lf 7379517380278345973806) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114783959) (lf 13288128539) (lf 17114783959) (lf 17114783959))) (node (node (lf 117108257235077) (lf 117653516156995) (lf 8781587036667273412678) (lf 117108257235077)) (node (lf 31339772796967) (lf 7822284264148849655836) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839069209) (lf 1144014369366573110) (lf 5839069209) (lf 5839069209)) (node (lf 3277077) (lf 891820488761327684) (lf 3277077) (lf 3277077))) (node (node (lf 101165338640520) (lf 1143993478645350416) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564827) (lf 963857187447865374) (lf 1564827) (lf 1564827)) (node (lf 1876131) (lf 738675560167014408) (lf 1876131) (lf 1876131)) (node (lf 3342681) (lf 127552476479496) (lf 3342681) (lf 3342681)))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 6789140484234552836104) (lf 90117)) (node (lf 1302683) (lf 774698305845559312) (lf 1302683) (lf 1302683)) (node (lf 1400987) (lf 123155906297886) (lf 1400987) (lf 1400987)) (node (lf 1990891) (lf 1130504670667014152) (lf 1990891) (lf 1990891))) (node (node (lf 22541666230281) (lf 107212584878104) (lf 7305739396888977145876) (lf 22541666230281)) (node (lf 31338833174565) (lf 7084261376612771282968) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026930679425286276) (lf 1008922871206674472) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893005) (lf 1130534357884059662) (lf 893005) (lf 893005))) (node (node (lf 96217938911367) (lf 878297596391964716) (lf 129757942218856) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 139648178307096) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5436448841) (lf 8264961095818015064110) (lf 5436448841) (lf 5436448841)) (node (lf 140204310192311) (lf 15570526312) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117110136283269) (lf 139651063988300) (lf 8707908152260916215888) (lf 117110136283269)) (node (lf 65424633159703) (lf 109961632350236) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054145634328) (lf 8265096208204882935862) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3391773) (lf 1130531062973005892) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3285391) (lf 7674728314962298044424) (lf 1204363)) (node (lf 1288046537603203086) (lf 8264952072126085890064) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 12953559197) (lf 963864884028997672) (lf 12953559197) (lf 12953559197)) (node (lf 15906709733) (lf 1130538755527983112) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379382255801213173892) (lf 878300893853155356) (lf 9076536757075279380502) (lf 7379382255801213173892)) (node (lf 7046897705) (lf 1008889885857480728) (lf 7046897705) (lf 7046897705)) (node (lf 44535120453701) (lf 98967589650476) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407344877742) (lf 1130512368053829652) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 5435957261) (lf 1008901980485435427) (lf 8707691955289546227748) (lf 5435957261)) (node (lf 532525) (lf 7895918118056491204636) (lf 532525) (lf 532525)) (node (lf 16309199059) (lf 117659421818926) (lf 16309199059) (lf 16309199059)) (node (lf 208914994790492) (lf 891802896575283236) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 84023517546404981246148614) (lf 5756068777307456864272) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 86866519195678) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 7896161332227578953792) (lf 2056403) (lf 2056403)) (node (lf 3211559) (lf 1130534361642156102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000343173) (lf 3506557) (lf 114358605185036) (lf 10000343173)) (node (lf 1368227) (lf 900799095412162576) (lf 1368227) (lf 1368227)) (node (lf 12953575607) (lf 98961147199528) (lf 12953575607) (lf 12953575607)) (node (lf 7986864231) (lf 936833944040112140) (lf 7986864231) (lf 7986864231))) (node (node (lf 24740957921293) (lf 864777994370547742) (lf 107763280150566) (lf 24740957921293)) (node (lf 3020201997) (lf 7822203197156533583896) (lf 3020201997) (lf 3020201997)) (node (lf 7047094345) (lf 8265006130714777223212) (lf 7047094345) (lf 7047094345)) (node (lf 16443662547) (lf 1130494776001740822) (lf 16443662547) (lf 16443662547))) (node (node (lf 12013707411) (lf 963877534855512118) (lf 9002902911963730853926) (lf 12013707411)) (node (lf 64324987412501) (lf 6715389547731715719196) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653364932) (lf 7896071253637961613364) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1843393) (lf 1130512369261789222) (lf 1843393) (lf 1843393))) (node (node (lf 118209782210711) (lf 7084252365015470014480) (lf 118209782210711) (lf 118209782210711)) (node (lf 35737953443865) (lf 7379481342685233922078) (lf 35737953443865) (lf 35737953443865)) (node (lf 15101305045) (lf 9371954905720602493000) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 1071984265065775208) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764852231) (lf 79169938022416) (lf 6789077440436839301140) (lf 4764852231)) (node (lf 1026919682161262724) (lf 702645107438092312) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 680003) (lf 963875879145439272) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 738675560569667598) (lf 1908841) (lf 1908841))) (node (node (lf 774704907278172292) (lf 107215269134376) (lf 114362363281476) (lf 774704907278172292)) (node (lf 3154436111) (lf 8264961083723387158552) (lf 3154436111) (lf 3154436111)) (node (lf 8560226109437932765320) (lf 9371900847131911159852) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 134705544077493) (lf 1107970730551590934) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 83418980840614172431630340) (lf 13423370312) (lf 8707755023276515573828) (lf 83418980840614172431630340)) (node (lf 134702591025301) (lf 7822230220953321111580) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108007568553951430) (lf 105565330604086) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260681) (lf 1130512370469748792) (lf 3260681) (lf 3260681))) (node (node (lf 1677893641) (lf 774698303698042896) (lf 1677893641) (lf 1677893641)) (node (lf 516147) (lf 105563719991326) (lf 516147) (lf 516147)) (node (lf 942181) (lf 9371909876321398472788) (lf 942181) (lf 942181)) (node (lf 3293511) (lf 5534689829625983565832) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548871) (lf 3473761) (lf 9002749773083725561864) (lf 548871)) (node (lf 10478164980977407000588) (lf 9371720687753653223440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548349) (lf 9371900839435329765406) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 1130512367248523272) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605864921497911300) (lf 963853888912908312) (lf 8707754996888236507156) (lf 79791760605864921497911300)) (node (lf 2751782921) (lf 8264852997332330070040) (lf 2751782921) (lf 2751782921)) (node (lf 12027736550504451858498) (lf 1144037459110920232) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906717924) (lf 1130485979774369812) (lf 15906717924) (lf 15906717924))) (node (node (lf 783713206245908618) (lf 94568939356204) (lf 130857722298476) (lf 783713206245908618)) (node (lf 3154485265) (lf 8265105198911463276568) (lf 3154485265) (lf 3154485265)) (node (lf 6510223433) (lf 7822284274044454305838) (lf 6510223433) (lf 6510223433)) (node (lf 16577896633) (lf 15973179502) (lf 16577896633) (lf 16577896633))) (node (node (lf 7822230218758660702340) (lf 14362894422) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 93696104730989123407757334) (lf 116558702215196) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 9371954895824997842998) (lf 761931) (lf 761931)) (node (lf 3359007) (lf 1130534361507938372) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1089541) (lf 3252619) (lf 7674737322161552801800) (lf 1089541)) (node (lf 105014031999119) (lf 819734302119346192) (lf 105014031999119) (lf 105014031999119)) (node (lf 864795044384964764) (lf 819750793317302312) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 16443613413) (lf 698140415009931276) (lf 16443613413) (lf 16443613413))) (node (node (lf 900803498022609028) (lf 10469531676) (lf 8560181045397803286550) (lf 900803498022609028)) (node (lf 3154485291) (lf 7084324427007554584600) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 9371756731943835041836) (lf 5436416071) (lf 5436416071)) (node (lf 7449976937) (lf 1130531059751780372) (lf 7449976937) (lf 7449976937))) (node (node (lf 114908697059469) (lf 900818886352986164) (lf 8560181053094384680996) (lf 114908697059469)) (node (lf 335889) (lf 783712100156768284) (lf 335889) (lf 335889)) (node (lf 8929188018558074372242) (lf 8265096203806836424750) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2089087) (lf 1130533259848810532) (lf 2089087) (lf 2089087))) (node (node (lf 118207768879251) (lf 6715299469142098378768) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 6420241643651337650206) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 9371909865326282195008) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3162411) (lf 1130538759688732742) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074117765) (lf 3408255) (lf 8707800028486463782924) (lf 11074117765)) (node (lf 29140078370853) (lf 9664299024) (lf 29140078370853) (lf 29140078370853)) (node (lf 12819292335) (lf 1008905279020367912) (lf 12819292335) (lf 12819292335)) (node (lf 7986798631) (lf 1130533258238197772) (lf 7986798631) (lf 7986798631))) (node (node (lf 42334217805837) (lf 13087522846) (lf 129753513033766) (lf 42334217805837)) (node (lf 90673421238057828838834188) (lf 6715425574329711493144) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912455614661) (lf 7896107278036934131756) (lf 114912455614661) (lf 114912455614661)) (node (lf 16309182643) (lf 1130511268676403222) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161436819) (lf 900825483422752832) (lf 7674728341350577111096) (lf 14161436819)) (node (lf 64324987297813) (lf 7822194192156302082076) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 7822320306140008218676) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 1130531060959739942) (lf 3195139) (lf 3195139))) (node (node (lf 7896026205551489900690) (lf 9371648630159615164432) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 101717107974297) (lf 7895990176750040891422) (lf 101717107974297) (lf 101717107974297)) (node (lf 15101321431) (lf 17046683724) (lf 15101321431) (lf 15101321431)) (node (lf 3522881) (lf 1130538761970434152) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9597689991) (lf 954842291477176336) (lf 108861583835156) (lf 9597689991)) (node (lf 88858040197222780681601030) (lf 6715317487938654404632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1728707) (lf 954873077803057192) (lf 1728707) (lf 1728707)) (node (lf 15638241481) (lf 828747553117241358) (lf 15638241481) (lf 15638241481))) (node (node (lf 17043571204103) (lf 10939367464) (lf 134153572876356) (lf 17043571204103)) (node (lf 61026049777679) (lf 7896071238244798824472) (lf 61026049777679) (lf 61026049777679)) (node (lf 15772246155) (lf 6715425586424339398702) (lf 15772246155) (lf 15772246155)) (node (lf 69826975031351) (lf 11141341222) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 99516339626131) (lf 1144024264971190339) (lf 8707800059272789360708) (lf 99516339626131)) (node (lf 6936804533563976614036) (lf 819740899189112860) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 9371810780636921724982) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195149) (lf 1130531062167699512) (lf 3195149) (lf 3195149))) (node (node (lf 101715094462613) (lf 864770297587630096) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 900806791993557022) (lf 1564861) (lf 1564861)) (node (lf 843811) (lf 698136016694919176) (lf 843811) (lf 843811)) (node (lf 3457357) (lf 6789077433839769534472) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3162467) (lf 8560036922513145774088) (lf 1138821)) (node (lf 103914386137229) (lf 783705505100316688) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 783720896249823272) (lf 4094074925) (lf 4094074925)) (node (lf 7047258181) (lf 1130531058946473992) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432583) (lf 1143997876692082712) (lf 108861718052886) (lf 84122371432583)) (node (lf 57727112241161) (lf 810731499300388888) (lf 57727112241161) (lf 57727112241161)) (node (lf 127008023060679) (lf 783720898263105580) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906668716) (lf 1130493676355878932) (lf 15906668716) (lf 15906668716))) (node (node (lf 9346855575561) (lf 954857684640038947) (lf 6789149506826970382372) (lf 9346855575561)) (node (lf 385065) (lf 6346391615862070296604) (lf 385065) (lf 385065)) (node (lf 123709085524113) (lf 900815588086579246) (lf 123709085524113) (lf 123709085524113)) (node (lf 2007273) (lf 16510050422) (lf 2007273) (lf 2007273))) (node (node (lf 17044108140563) (lf 17047249022) (lf 17044108140563) (lf 17044108140563)) (node (lf 101717107859607) (lf 7896161312436369653788) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 12885524544) (lf 1810635) (lf 1810635)) (node (lf 3522847) (lf 1130538759554515012) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 8560226073697495678984) (lf 4630585349)) (node (lf 999903581552459926) (lf 8264961079325340647440) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592287) (lf 11677319208) (lf 4362592287) (lf 4362592287)) (node (lf 16443547813) (lf 1130493675819008012) (lf 16443547813) (lf 16443547813))) (node (node (lf 9597722763) (lf 1008913529384468508) (lf 107763145932836) (lf 9597722763)) (node (lf 15772000427) (lf 8264916047727113371672) (lf 15772000427) (lf 15772000427)) (node (lf 4899528713) (lf 7822239236948668891180) (lf 4899528713) (lf 4899528713)) (node (lf 909417) (lf 1130537656821645332) (lf 909417) (lf 909417))) (node (node (lf 936828446616682632) (lf 963869282075697204) (lf 7231952430489609371686) (lf 936828446616682632)) (node (lf 12282405043) (lf 85767007567900) (lf 12282405043) (lf 12282405043)) (node (lf 7852433429) (lf 9371954891426951331886) (lf 7852433429) (lf 7852433429)) (node (lf 210015244632126) (lf 1130537657895387172) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 100615582834823) (lf 83572547584016) (lf 100615582834823) (lf 100615582834823)) (node (lf 31339772813353) (lf 774706002426953758) (lf 31339772813353) (lf 31339772813353)) (node (lf 794717) (lf 116561655005256) (lf 794717) (lf 794717)) (node (lf 3424567) (lf 1130533262801600592) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 1597475) (lf 107761669537806) (lf 13221798021)) (node (lf 88255274414891845003001860) (lf 116557896908816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325167) (lf 100060658843688) (lf 17114325167) (lf 17114325167)) (node (lf 15638257863) (lf 1130537656284774412) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 94568939094056) (lf 108863999754296) (lf 95118293049483)) (node (lf 130303739076749) (lf 8264952076524132401176) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614601) (lf 963864884029259820) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564565) (lf 1130517865746268182) (lf 7852564565) (lf 7852564565))) (node (node (lf 29139004465171) (lf 13087801408) (lf 9002902921859335503928) (lf 29139004465171)) (node (lf 101716973740197) (lf 6715398554930970476572) (lf 101716973740197) (lf 101716973740197)) (node (lf 5839052823) (lf 1008905279020564532) (lf 5839052823) (lf 5839052823)) (node (lf 3285391) (lf 1130534359494672422) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 6641539514444890226704) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 7896017198347805163550) (lf 12416639129) (lf 12416639129)) (node (lf 14967038111) (lf 1144031961552699468) (lf 14967038111) (lf 14967038111)) (node (lf 3227973) (lf 1130537662861443182) (lf 3227973) (lf 3227973)))) (node (node (node (lf 10134610055) (lf 1144021517400522768) (lf 130851816718356) (lf 10134610055)) (node (lf 100617059360903) (lf 7822122132363240767512) (lf 100617059360903) (lf 100617059360903)) (node (lf 97926681079912863791333380) (lf 116553870311464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726091) (lf 891797947900542990) (lf 15906726091) (lf 15906726091))) (node (node (lf 81604190059559036492267526) (lf 116561319460904) (lf 129755660517446) (lf 81604190059559036492267526)) (node (lf 105015105872015) (lf 10201169944) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 7896017207143898185774) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577880279) (lf 13153894427) (lf 16577880279) (lf 16577880279))) (node (node (lf 99516339658901) (lf 1597516) (lf 8781713136357328388164) (lf 99516339658901)) (node (lf 9002857884217955877012) (lf 9371765730346996776988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5839167513) (lf 12214435894) (lf 5839167513) (lf 5839167513)) (node (lf 3244303) (lf 1130537659237564472) (lf 3244303) (lf 3244303))) (node (node (lf 84122707067016) (lf 954842291477217296) (lf 84122707067016) (lf 84122707067016)) (node (lf 2056381) (lf 9371846796239801221150) (lf 2056381) (lf 2056381)) (node (lf 1925349) (lf 1130485978969063432) (lf 1925349) (lf 1925349)) (node (lf 3211609) (lf 107761266884616) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1138823) (lf 3178857) (lf 8560117987306438590472) (lf 1138823)) (node (lf 990895282651873428) (lf 9371729694952907980816) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 499757) (lf 900814488306286632) (lf 499757) (lf 499757)) (node (lf 7315693605) (lf 1130534357481406472) (lf 7315693605) (lf 7315693605))) (node (node (lf 110510650499205) (lf 107212853018652) (lf 130851950936086) (lf 110510650499205)) (node (lf 31338833158153) (lf 83567984312344) (lf 31338833158153) (lf 31338833158153)) (node (lf 1035937878814244998) (lf 8264925065921484406828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140203773485231) (lf 1130504671472320532) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 44531361898505) (lf 900815587818102830) (lf 8781397866791225835556) (lf 44531361898505)) (node (lf 4362444841) (lf 7379409283991684235292) (lf 4362444841) (lf 4362444841)) (node (lf 15034097808) (lf 954858784151928878) (lf 15034097808) (lf 15034097808)) (node (lf 135256306679992) (lf 828752501791981604) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 30238650327059) (lf 1144030866671910996) (lf 30238650327059) (lf 30238650327059)) (node (lf 135801968418983) (lf 774706000279437342) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 116561118134336) (lf 1827019) (lf 1827019)) (node (lf 3260709) (lf 1130531063107223622) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483200005) (lf 3391869) (lf 90169349013516) (lf 2483200005)) (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 8523341879) (lf 1144009971319816232) (lf 8523341879) (lf 8523341879)) (node (lf 7449944167) (lf 882790748511567884) (lf 7449944167) (lf 7449944167))) (node (node (lf 7453250302387237781643) (lf 783713201077731358) (lf 129753378816036) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 7084333434206809341976) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 864785691555921964) (lf 44535120437257) (lf 44535120437257)) (node (lf 893009) (lf 16845553686) (lf 893009) (lf 893009))) (node (node (lf 114358941221000) (lf 878307492667850806) (lf 8707691956389057855526) (lf 114358941221000)) (node (lf 16308953267) (lf 1008892084880736284) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 7379562419573154644020) (lf 117112149942421) (lf 117112149942421)) (node (lf 9408965512754617893054) (lf 1130504672680280102) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118208171532435) (lf 702640709391581200) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772715033) (lf 8264916051025648255006) (lf 31339772715033) (lf 31339772715033)) (node (lf 6241820701) (lf 7896161336625625464904) (lf 6241820701) (lf 6241820701)) (node (lf 3359035) (lf 1130537660848177232) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617319431) (lf 774698305241579536) (lf 130851414065166) (lf 2617319431)) (node (lf 125906229436549) (lf 8265096187314162008080) (lf 125906229436549) (lf 125906229436549)) (node (lf 106115624304824) (lf 1144014369366392872) (lf 106115624304824) (lf 106115624304824)) (node (lf 16040911015) (lf 698140415144149006) (lf 16040911015) (lf 16040911015))) (node (node (lf 95118293049477) (lf 98959536488483) (lf 130854232637496) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 819738700165857304) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 128106595131529) (lf 117659287601196) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662517) (lf 1071941933532561430) (lf 16443662517) (lf 16443662517))) (node (node (lf 46732801155093) (lf 1144021520621748288) (lf 8781695115361749106744) (lf 46732801155093)) (node (lf 103916265447589) (lf 7822203199355556839452) (lf 103916265447589) (lf 103916265447589)) (node (lf 118211661586583) (lf 8265105214304626065460) (lf 118211661586583) (lf 118211661586583)) (node (lf 3547567) (lf 1130538757541249062) (lf 3547567) (lf 3547567))) (node (node (lf 31337759301641) (lf 86871082516496) (lf 31337759301641) (lf 31337759301641)) (node (lf 12953526425) (lf 819741998700740638) (lf 12953526425) (lf 12953526425)) (node (lf 15101321425) (lf 123159664394326) (lf 15101321425) (lf 15101321425)) (node (lf 3162439) (lf 1130538762775740532) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355901063) (lf 819738699561877528) (lf 8560027921910960783380) (lf 13355901063)) (node (lf 1035923583015338118) (lf 711652306692849688) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 117111478853765) (lf 14362001448) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 1044920335231418382) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 87420906365063) (lf 123158389325864) (lf 129756331606096) (lf 87420906365063)) (node (lf 855780147877691534) (lf 1143997876692156440) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100344827939107644646129676) (lf 819750794793762862) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114783927) (lf 13288824902) (lf 17114783927) (lf 17114783927))) (node (node (lf 117110136316053) (lf 117660831105100) (lf 8707908146763358076998) (lf 117110136316053)) (node (lf 31339772698647) (lf 7896071240443822080028) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256201) (lf 116560447045686) (lf 6510256201) (lf 6510256201)) (node (lf 3162391) (lf 1130512371275055172) (lf 3162391) (lf 3162391))) (node (node (lf 101165338624136) (lf 6420241635954756255760) (lf 101165338624136) (lf 101165338624136)) (node (lf 2056383) (lf 1008893184392658974) (lf 2056383) (lf 2056383)) (node (lf 1925351) (lf 1130493675550572552) (lf 1925351) (lf 1925351)) (node (lf 3359067) (lf 129751499767816) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 8560027915313891016712) (lf 155653)) (node (lf 1269907) (lf 94567664025616) (lf 1269907) (lf 1269907)) (node (lf 2056363) (lf 139648580960286) (lf 2056363) (lf 2056363)) (node (lf 1925315) (lf 882790748243132424) (lf 1925315) (lf 1925315))) (node (node (lf 40134926016521) (lf 10201096216) (lf 8560117993903508357140) (lf 40134926016521)) (node (lf 22542605918217) (lf 711652309108768792) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670170696942895236) (lf 1144030862041055272) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 892973) (lf 1107970730014720014) (lf 892973) (lf 892973))) (node (node (lf 6420178585566483398790) (lf 810742494416699427) (lf 130857453863016) (lf 6420178585566483398790)) (node (lf 8781505959233624260750) (lf 7896161310237346398232) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6510223437) (lf 9371765740242601426990) (lf 6510223437) (lf 6510223437)) (node (lf 9372058511608756486326) (lf 16846225512) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 6641530511650192507012) (lf 14227767363) (lf 8781695128555888640080) (lf 6641530511650192507012)) (node (lf 93694038668630720082395158) (lf 10469605404) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1549285556453179416) (lf 9371900852629469298742) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 3473693) (lf 1062957274601717828) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597579) (lf 3482023) (lf 8560172030501967134728) (lf 1597579)) (node (lf 1288063580369010710) (lf 9371756716550672252944) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 12685058221) (lf 1008900880973791272) (lf 12685058221) (lf 12685058221)) (node (lf 16443580645) (lf 698136016963354636) (lf 16443580645) (lf 16443580645))) (node (node (lf 900799099506311300) (lf 878301993364799516) (lf 7674674279463350894614) (lf 900799099506311300)) (node (lf 7046766601) (lf 1143997876691861528) (lf 7046766601) (lf 7046766601)) (node (lf 4899528773) (lf 7822230229749414133804) (lf 4899528773) (lf 4899528773)) (node (lf 139654017663150) (lf 936833944576983060) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 5435957257) (lf 1144021519413788718) (lf 8781478931584518651940) (lf 5435957257)) (node (lf 368657) (lf 8264852999531353325596) (lf 368657) (lf 368657)) (node (lf 14295916691) (lf 123156980039726) (lf 14295916691) (lf 14295916691)) (node (lf 208914994659388) (lf 1130512369127571492) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 84023517546408279781031942) (lf 5829855753602429288464) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 10603528222) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 8265096213702441074752) (lf 1728667) (lf 1728667)) (node (lf 3227943) (lf 1098987171132375110) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11074084997) (lf 3539325) (lf 129751768203276) (lf 11074084997)) (node (lf 1400995) (lf 109960827043856) (lf 1400995) (lf 1400995)) (node (lf 12953575599) (lf 12080021544) (lf 12953575599) (lf 12953575599)) (node (lf 7449927751) (lf 1044920335097200652) (lf 7449927751) (lf 7449927751))) (node (node (lf 42333143965709) (lf 900806791725080606) (lf 108862791794726) (lf 42333143965709)) (node (lf 7315234853) (lf 7895990173451506008088) (lf 7315234853) (lf 7315234853)) (node (lf 5436416009) (lf 9371810775139363586092) (lf 5436416009) (lf 5436416009)) (node (lf 16443662515) (lf 828747553654112278) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161191059) (lf 1008913531129298998) (lf 8560226090190170095654) (lf 14161191059)) (node (lf 31339638464533) (lf 7084324429206577840156) (lf 31339638464533) (lf 31339638464533)) (node (lf 990909030104334484) (lf 8265006135112823734324) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17047486656) (lf 936839992360697894) (lf 17047486656) (lf 17047486656))) (node (node (lf 118209782145159) (lf 702640711807500304) (lf 118209782145159) (lf 118209782145159)) (node (lf 11511025036863824265240) (lf 783713201681711134) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101304989) (lf 14227767372) (lf 15101304989) (lf 15101304989)) (node (lf 3375425) (lf 1130534363923857512) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617434119) (lf 107212048007184) (lf 90169885884436) (lf 2617434119)) (node (lf 8412526040113556504708) (lf 6346382606463792283672) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1614019) (lf 1008911876090232872) (lf 1614019) (lf 1614019)) (node (lf 7047028777) (lf 1130493675953225742) (lf 7047028777) (lf 7047028777))) (node (node (lf 774704907479523460) (lf 109955995164712) (lf 127556503011396) (lf 774704907479523460)) (node (lf 7449468967) (lf 864774696439644184) (lf 7449468967) (lf 7449468967)) (node (lf 1044945627757707400) (lf 8265105209906579554348) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1103514964915290292) (lf 1130538756467507222) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 86321931657363) (lf 954873085252239432) (lf 8781541999571487998020) (lf 86321931657363)) (node (lf 103915996881045) (lf 8264952078723155656732) (lf 103915996881045) (lf 103915996881045)) (node (lf 999917328870719638) (lf 7822284278442500816950) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293449) (lf 936849887965347896) (lf 3293449) (lf 3293449))) (node (node (lf 3825410069) (lf 783705503087001616) (lf 3825410069) (lf 3825410069)) (node (lf 516123) (lf 7896071241543333707806) (lf 516123) (lf 516123)) (node (lf 827459) (lf 9371954912317672259668) (lf 827459) (lf 827459)) (node (lf 3342663) (lf 81372987424776) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 548883) (lf 3490145) (lf 6789149491433807593480) (lf 548883)) (node (lf 10478164998020038606868) (lf 6715398548333900709904) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362575925) (lf 8265105202209998159902) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 936833943771676680) (lf 1876069) (lf 1876069))) (node (node (lf 79791760605869319544422404) (lf 963877532842246168) (lf 9003074038853966594068) (lf 79791760605869319544422404)) (node (lf 7046766631) (lf 9371657641756916432920) (lf 7046766631) (lf 7046766631)) (node (lf 12027664485213765386246) (lf 6715398563727063498796) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 130307833233580) (lf 10403086356) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 783713206245908614) (lf 107213927055404) (lf 135255768875116) (lf 783713206245908614)) (node (lf 385069) (lf 9371909843336049639448) (lf 385069) (lf 385069)) (node (lf 53331750363153) (lf 7896071250339426730030) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023657) (lf 16846274670) (lf 2023657) (lf 2023657))) (node (node (lf 7822230220957683957892) (lf 15033172035) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 93696104730988573316399126) (lf 117658213859356) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1558296054108602394) (lf 109964048269376) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3408159) (lf 1098986071620747332) (lf 3408159) (lf 3408159)))) (node (node (node (lf 872488965) (lf 3277175) (lf 8560181037701221892104) (lf 872488965)) (node (lf 122606218043535) (lf 100065222246416) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564735) (lf 864786790262095912) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1130485979237498892) (lf 15906676933) (lf 15906676933))) (node (node (lf 1138699) (lf 13087506460) (lf 8781695096670051434518) (lf 1138699)) (node (lf 90068884478223274941366282) (lf 774702703892070424) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729796874311) (lf 7084369473998944649260) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976913) (lf 1130533258775068692) (lf 7449976913) (lf 7449976913))) (node (node (lf 114908697059465) (lf 98961147322420) (lf 9076689887159191650340) (lf 114908697059465)) (node (lf 532497) (lf 810733698323644444) (lf 532497) (lf 532497)) (node (lf 1744981) (lf 9371900848231422787630) (lf 1744981) (lf 1744981)) (node (lf 210015244697710) (lf 1071946881670430756) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 87421443301511) (lf 7084234350616960499728) (lf 87421443301511) (lf 87421443301511)) (node (lf 9076653868811560468630) (lf 6641602572536254922782) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 13422395464) (lf 1810525) (lf 1810525)) (node (lf 3457325) (lf 1044949473161969744) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221601413) (lf 3441023) (lf 90169483231246) (lf 13221601413)) (node (lf 88253503491431971867082756) (lf 954842291477512208) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12819292319) (lf 1144013269854748712) (lf 12819292319) (lf 12819292319)) (node (lf 6912794663) (lf 1071941932861472780) (lf 6912794663) (lf 6912794663))) (node (node (lf 81000834017446539126980612) (lf 963857187447791646) (lf 130853024677926) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 7084360455804573614104) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 9371846803936382615596) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224480056519836713138) (lf 891797948437413910) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7748434236364146507923) (lf 105558217089088) (lf 8707746009480191049784) (lf 7748434236364146507923)) (node (lf 93091568025198314593337380) (lf 7895981168451274506268) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1098999269653250196) (lf 7896107282434980642868) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3219847) (lf 1062940781927301158) (lf 3219847) (lf 3219847))) (node (node (lf 7896026202252887867526) (lf 711647908646338576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 8264925058224903012382) (lf 12416639157) (lf 12416639157)) (node (lf 17114603743) (lf 963886874261880908) (lf 17114603743) (lf 17114603743)) (node (lf 3547567) (lf 1130534364192292972) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 954870333050617872) (lf 114359142055956) (lf 10134560903)) (node (lf 88859811084653856798556166) (lf 7084252369413516525592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1613893) (lf 963880277192015912) (lf 1613893) (lf 1613893)) (node (lf 128108541542600) (lf 1130504671069667342) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 25840603766799) (lf 13086851112) (lf 135253084520516) (lf 25840603766799)) (node (lf 96218744414351) (lf 8265006119719660945432) (lf 96218744414351) (lf 96218744414351)) (node (lf 128656485138570) (lf 7084360467899201519662) (lf 128656485138570) (lf 128656485138570)) (node (lf 13798732086116386390102) (lf 16845684774) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 117108525670547) (lf 1144024269602144328) (lf 8781587035567761784900) (lf 117108525670547)) (node (lf 9002857885867424759972) (lf 100066027552796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 900819986133090358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 1130533261190987832) (lf 3244301) (lf 3244301))) (node (node (lf 101715094462601) (lf 900799095143464976) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 109961766567966) (lf 1548467) (lf 1548467)) (node (lf 942147) (lf 698139315229851656) (lf 942147) (lf 942147)) (node (lf 3490125) (lf 90169080578056) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3195235) (lf 8707610875103090622472) (lf 1204357)) (node (lf 121506572181645) (lf 95667175669776) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 810742494416699432) (lf 4094074909) (lf 4094074909)) (node (lf 7047258149) (lf 1062934733338279944) (lf 7047258149) (lf 7047258149))) (node (node (lf 110510650499207) (lf 1144021517937393688) (lf 114359276273686) (lf 110510650499207)) (node (lf 3825541157) (lf 819738698689347608) (lf 3825541157) (lf 3825541157)) (node (lf 118210990497927) (lf 95669054717996) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 747682760227078164) (lf 1957999) (lf 1957999))) (node (node (lf 1140973581) (lf 963864884029186092) (lf 7305658340891777351716) (lf 1140973581)) (node (lf 4362461201) (lf 6420178592157042720796) (lf 4362461201) (lf 4362461201)) (node (lf 15034097864) (lf 109962840309806) (lf 15034097864) (lf 15034097864)) (node (lf 2007225) (lf 16846340214) (lf 2007225) (lf 2007225))) (node (node (lf 30238650343447) (lf 963886881576763476) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 9371900838335818137628) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 954868679756578880) (lf 2056413) (lf 2056413)) (node (lf 3178789) (lf 936857584546742342) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3187075) (lf 8707908112678497615880) (lf 1409392645)) (node (lf 999903581552459918) (lf 9371765723749927010320) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523358271) (lf 954858784151683112) (lf 8523358271) (lf 8523358271)) (node (lf 15369543845) (lf 747682759690207244) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624254603) (lf 1144021518205829148) (lf 108862657576996) (lf 13624254603)) (node (lf 11745452171) (lf 9371720692151699734552) (lf 11745452171) (lf 11745452171)) (node (lf 57729259986953) (lf 7896026213243641315372) (lf 57729259986953) (lf 57729259986953)) (node (lf 909393) (lf 1107970730417373204) (lf 909393) (lf 909393))) (node (node (lf 936828446616682632) (lf 1008913530995081268) (lf 7305739406784581795878) (lf 936828446616682632)) (node (lf 12148170899) (lf 10469310492) (lf 12148170899) (lf 12148170899)) (node (lf 64327135043605) (lf 7084369478396991160372) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720444884563640382) (lf 1107975678689460260) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118207768879239) (lf 7822104113566684741648) (lf 118207768879239) (lf 118207768879239)) (node (lf 31339772813337) (lf 94568603549726) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510321693) (lf 117661166649416) (lf 6510321693) (lf 6510321693)) (node (lf 3178809) (lf 1071971070926241872) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1105927) (lf 878287698908119056) (lf 108861181181966) (lf 1105927)) (node (lf 88255274414894044026257412) (lf 117657408552976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325151) (lf 12214255656) (lf 17114325151) (lf 17114325151)) (node (lf 15638257831) (lf 1107970729880502284) (lf 15638257831) (lf 15638257831))) (node (node (lf 86321394720901) (lf 107213926793256) (lf 114361557975096) (lf 86321394720901)) (node (lf 846771849111306380) (lf 9371756720948718764056) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 128106595147913) (lf 1008900880974053420) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852433461) (lf 1044920335768289302) (lf 7852433461) (lf 7852433461))) (node (node (lf 46731190509587) (lf 954868679756505152) (lf 8560226100085774745656) (lf 46731190509587)) (node (lf 101716973740181) (lf 7084333436405832597532) (lf 101716973740181) (lf 101716973740181)) (node (lf 7986667543) (lf 116560312827956) (lf 7986667543) (lf 7986667543)) (node (lf 3293443) (lf 1098969578946330662) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 6715326490739862650896) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115288703129) (lf 8264952079822667284510) (lf 106115288703129) (lf 106115288703129)) (node (lf 17114587295) (lf 117661971955796) (lf 17114587295) (lf 17114587295)) (node (lf 3260741) (lf 1108016360619688046) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 711652308504789016) (lf 134150351650836) (lf 11208351879)) (node (lf 127005875364007) (lf 7895909108658213191704) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681115941660810297348) (lf 123151745384488) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726059) (lf 1130512367651176462) (lf 15906726059) (lf 15906726059))) (node (node (lf 9961448974183116652550) (lf 117653516083240) (lf 130855172161606) (lf 9961448974183116652550)) (node (lf 131404458746023) (lf 954846689524023320) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 8264952088618760306734) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880247) (lf 13154607172) (lf 16577880247) (lf 16577880247))) (node (node (lf 117108525703317) (lf 116553870311491) (lf 8560226107782356140102) (lf 117108525703317)) (node (lf 9002857885867424645268) (lf 864776895462899740) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272585) (lf 963870381587398710) (lf 6510272585) (lf 6510272585)) (node (lf 3457297) (lf 1107986673805738040) (lf 3457297) (lf 3457297))) (node (node (lf 101165338640532) (lf 963849490866176016) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564851) (lf 10603823134) (lf 1564851) (lf 1564851)) (node (lf 1990885) (lf 10402988040) (lf 1990885) (lf 1990885)) (node (lf 3277145) (lf 108860778528776) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1204359) (lf 3211625) (lf 8707691939896383438856) (lf 1204359)) (node (lf 990895282651873420) (lf 6715425569931664982032) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 499741) (lf 94563100622888) (lf 499741) (lf 499741)) (node (lf 7852564549) (lf 1098963530357309448) (lf 7852564549) (lf 7852564549))) (node (node (lf 110511187370117) (lf 878296495806578716) (lf 135249997512726) (lf 110511187370117)) (node (lf 57728185999397) (lf 10200875032) (lf 57728185999397) (lf 57728185999397)) (node (lf 8486466154191170060422) (lf 9371729710346070769708) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203773452463) (lf 882790749048438804) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957263) (lf 95668450983982) (lf 9002758795676143108132) (lf 5435957263)) (node (lf 3020234769) (lf 711654508132024348) (lf 3020234769) (lf 3020234769)) (node (lf 123159329702032) (lf 963865983540887598) (lf 123159329702032) (lf 123159329702032)) (node (lf 2089211) (lf 1130504672546062372) (lf 2089211) (lf 2089211))) (node (node (lf 47830836371475) (lf 1144031961552699459) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015642742935) (lf 783713199668396062) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056415) (lf 117660629778496) (lf 2056415) (lf 2056415)) (node (lf 3309861) (lf 1062958374113345606) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630683653) (lf 3416479) (lf 101164465455116) (lf 4630683653)) (node (lf 352291) (lf 7822284257551779889168) (lf 352291) (lf 352291)) (node (lf 4228243487) (lf 819754091852234792) (lf 4228243487) (lf 4228243487)) (node (lf 7986815079) (lf 1130511268005314572) (lf 7986815079) (lf 7986815079))) (node (node (lf 1155085) (lf 878297595452440606) (lf 134151425392676) (lf 1155085)) (node (lf 1417261) (lf 7379481339386699038744) (lf 1417261) (lf 1417261)) (node (lf 7047028805) (lf 105564659515436) (lf 7047028805) (lf 7047028805)) (node (lf 860241) (lf 738675561106538518) (lf 860241) (lf 860241))) (node (node (lf 1204243) (lf 900819985864613942) (lf 8781478932684030279718) (lf 1204243)) (node (lf 8929043885775664726162) (lf 1144000075715117084) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007206597) (lf 864790089602433076) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089185) (lf 882796796832153638) (lf 2089185) (lf 2089185))) (node (node (lf 118209782145171) (lf 6346382602065745772560) (lf 118209782145171) (lf 118209782145171)) (node (lf 35737953542185) (lf 9371720695450234617886) (lf 35737953542185) (lf 35737953542185)) (node (lf 761933) (lf 8265096218100487585864) (lf 761933) (lf 761933)) (node (lf 3391803) (lf 1130538760359821392) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4764803079) (lf 878296495001272336) (lf 135249460641806) (lf 4764803079)) (node (lf 810742502000967812) (lf 9371900831738748370960) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 565315) (lf 105558217064488) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1130485979371716622) (lf 16577781959) (lf 16577781959))) (node (node (lf 702640716170477700) (lf 98960543219752) (lf 134152767569976) (lf 702640716170477700)) (node (lf 8707709974640019669132) (lf 100065759117336) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128107132035209) (lf 123156845821996) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547861) (lf 1130534358420930582) (lf 16443547861) (lf 16443547861))) (node (node (lf 29139004465157) (lf 109956263641123) (lf 9003074058645175894072) (lf 29139004465157)) (node (lf 103916265447573) (lf 9371729701549977747484) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804653068487) (lf 9371954894725486215220) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 882806692436803640) (lf 3178761) (lf 3178761))) (node (node (lf 1677910025) (lf 7822131135164449013776) (lf 1677910025) (lf 1677910025)) (node (lf 864792845495992472) (lf 8264961087021922041886) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101305041) (lf 139652339056726) (lf 15101305041) (lf 15101305041)) (node (lf 3211591) (lf 76974940848136) (lf 3211591) (lf 3211591)))) (node (node (node (lf 13356032135) (lf 864774695835664408) (lf 8707601874500905631764) (lf 13356032135)) (node (lf 1035927981061849222) (lf 6346391613663047041048) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182341) (lf 15033172008) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 1130531059349127182) (lf 1941613) (lf 1941613))) (node (node (lf 96216999387271) (lf 139651063988264) (lf 130855843250256) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 116558433779736) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100344827939109294114897932) (lf 100067235512366) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781975) (lf 16845946950) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 123156241842252) (lf 8781695123058330501190) (lf 99516339626117)) (node (lf 65424767508519) (lf 8265006121918684200988) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510256153) (lf 117659958689846) (lf 6510256153) (lf 6510256153)) (node (lf 3277079) (lf 936856485035114564) (lf 3277079) (lf 3277079))) (node (node (lf 237595) (lf 6641602564839673528336) (lf 237595) (lf 237595)) (node (lf 1466539) (lf 1144001175227039774) (lf 1466539) (lf 1466539)) (node (lf 1990887) (lf 747682759421771784) (lf 1990887) (lf 1990887)) (node (lf 3391835) (lf 130851011411976) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 8707601867903835865096) (lf 90119)) (node (lf 1269899) (lf 7822194185559232315408) (lf 1269899) (lf 1269899)) (node (lf 2056347) (lf 7896161313535881281566) (lf 2056347) (lf 2056347)) (node (lf 1925283) (lf 1130511267736879112) (lf 1925283) (lf 1925283))) (node (node (lf 79790579942186610048679940) (lf 13087473688) (lf 8707691946493453205524) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 86871619387416) (lf 57727112241189) (lf 57727112241189)) (node (lf 1026937276495052932) (lf 1008923970718318632) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315497005) (lf 1130538755930636302) (lf 7315497005) (lf 7315497005))) (node (node (lf 711647915559436422) (lf 864785690750451747) (lf 134155988795496) (lf 711647915559436422)) (node (lf 3154485289) (lf 8265096191712208519192) (lf 3154485289) (lf 3154485289)) (node (lf 53331750395921) (lf 864786791067549742) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023669) (lf 15838961772) (lf 2023669) (lf 2023669))) (node (node (lf 7822122132367603810436) (lf 14228676692) (lf 8781713142954398154832) (lf 7822122132367603810436)) (node (lf 93696104730989123407855638) (lf 1008892084881031196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054145536024) (lf 8265105215404137693238) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 3490077) (lf 1130533261996294212) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597587) (lf 3178869) (lf 8707745983091911983112) (lf 1597587)) (node (lf 1288063580369010702) (lf 7084369458605781860368) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 12685058205) (lf 1144008871808172072) (lf 12685058205) (lf 12685058205)) (node (lf 15638241477) (lf 698139315498287116) (lf 15638241477) (lf 15638241477))) (node (node (lf 900803497552822404) (lf 900827138327379996) (lf 8560117995003019984918) (lf 900803497552822404)) (node (lf 57728185999369) (lf 6420241640352802766872) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 7896017206044386557996) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017630382) (lf 1130517865612050452) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10035389073414974177288) (lf 864790088998453300) (lf 7305793448880598712356) (lf 10035389073414974177288)) (node (lf 4362412049) (lf 9371657643955939688476) (lf 4362412049) (lf 4362412049)) (node (lf 16309215443) (lf 139649654702126) (lf 16309215443) (lf 16309215443)) (node (lf 208914457788476) (lf 1044925283906158628) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 87421443301523) (lf 684626310882066448) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 954849988058611742) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 9371900858127027437632) (lf 2056395) (lf 2056395)) (node (lf 3309863) (lf 1130537660177088582) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 135249326424076) (lf 13221568645)) (node (lf 1466531) (lf 7822320286348798918672) (lf 1466531) (lf 1466531)) (node (lf 12953575583) (lf 954862082686615592) (lf 12953575583) (lf 12953575583)) (node (lf 7449927719) (lf 1130531059214909452) (lf 7449927719) (lf 7449927719))) (node (node (lf 42334217707533) (lf 86866519416862) (lf 114360350015526) (lf 42334217707533)) (node (lf 7315234829) (lf 8264925054926368129048) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874249) (lf 900814488574951468) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577880275) (lf 1130504671606538262) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013723795) (lf 1144014369366499382) (lf 8707908129171172032550) (lf 12013723795)) (node (lf 64325255864357) (lf 774704902915325980) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364884) (lf 900818886621462580) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3162371) (lf 1130517866820010022) (lf 3162371) (lf 3162371))) (node (node (lf 6715326495144419672198) (lf 85771570872336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11511056563710483300376) (lf 95668115193886) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 14832803997) (lf 14362001484) (lf 14832803997) (lf 14832803997)) (node (lf 3408193) (lf 1130537662458789992) (lf 3408193) (lf 3408193)))) (node (node (node (lf 4764917767) (lf 9664225296) (lf 101165002326036) (lf 4764917767)) (node (lf 1368103) (lf 6420169582758764707864) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 109956263641128) (lf 1630403) (lf 1630403)) (node (lf 13282128667113555558440) (lf 747682759824424974) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 109964249595944) (lf 129755526299716) (lf 1171471)) (node (lf 7449468943) (lf 105563317338136) (lf 7449468943) (lf 7449468943)) (node (lf 1044949476249747592) (lf 9371909854331165917228) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 2023543) (lf 11007123492) (lf 2023543) (lf 2023543))) (node (node (lf 99516071190675) (lf 963880284506996808) (lf 9002902928456405270596) (lf 99516071190675)) (node (lf 134702859460757) (lf 9371756723147742019612) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 7896071254737473241142) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 1130517868027969592) (lf 3326217) (lf 3326217))) (node (node (lf 3825410057) (lf 810727101253877776) (lf 3825410057) (lf 3825410057)) (node (lf 417819) (lf 8265006123018195828766) (lf 417819) (lf 417819)) (node (lf 827427) (lf 698134917183275016) (lf 827427) (lf 827427)) (node (lf 3375437) (lf 82472499068936) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3514795) (lf 7231871349203642138632) (lf 77978150488493595035746308)) (node (lf 10478164998020038606860) (lf 7084333429808762830864) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4362575901) (lf 9371909846634584522782) (lf 4362575901) (lf 4362575901)) (node (lf 7315726437) (lf 1130517864806744072) (lf 7315726437) (lf 7315726437))) (node (node (lf 79791760605869320014209030) (lf 1008913529116033048) (lf 90170020102166) (lf 79791760605869320014209030)) (node (lf 31338833174537) (lf 774702701744554008) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736542807803314182) (lf 7084333445201925619756) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 130307833233580) (lf 16845537300) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 783713206178758790) (lf 11544059948) (lf 135255903092846) (lf 783713206178758790)) (node (lf 4362461225) (lf 9371954879332323426328) (lf 4362461225) (lf 4362461225)) (node (lf 5436416017) (lf 8265006131814288850990) (lf 5436416017) (lf 5436416017)) (node (lf 2023609) (lf 16375832692) (lf 2023609) (lf 2023609))) (node (node (lf 7822230220957885309060) (lf 15033983072) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 101717107957927) (lf 123155772080156) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 8265042170506912530496) (lf 1827037) (lf 1827037)) (node (lf 3440927) (lf 1130537660042870852) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1409359877) (lf 3309943) (lf 8707754990291166740488) (lf 1409359877)) (node (lf 855771350710796430) (lf 7822239221555506102288) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592311) (lf 900815587817930792) (lf 4362592311) (lf 4362592311)) (node (lf 15906676901) (lf 10403020812) (lf 15906676901) (lf 15906676901))) (node (node (lf 1006739467) (lf 954870333855924252) (lf 91270471270436) (lf 1006739467)) (node (lf 11745468587) (lf 94568200896536) (lf 11745468587) (lf 11745468587)) (node (lf 44535120453641) (lf 819749695282135084) (lf 44535120453641) (lf 44535120453641)) (node (lf 909421) (lf 1071941933398343700) (lf 909421) (lf 909421))) (node (node (lf 114908697043081) (lf 107214463926324) (lf 8707908128071660404772) (lf 114908697043081)) (node (lf 1466419) (lf 864776894657396764) (lf 1466419) (lf 1466419)) (node (lf 7852433477) (lf 8265105211006091182126) (lf 7852433477) (lf 7852433477)) (node (lf 1720444884563640382) (lf 1130534359360454692) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 100615985504407) (lf 7379382255796850196496) (lf 100615985504407) (lf 100615985504407)) (node (lf 1515577) (lf 6715389548831227346974) (lf 1515577) (lf 1515577)) (node (lf 6510321749) (lf 954873077803089992) (lf 6510321749) (lf 6510321749)) (node (lf 3424565) (lf 1130531063778312272) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074183301) (lf 3506559) (lf 91268994875406) (lf 11074183301)) (node (lf 88255274414894044227608610) (lf 1008885487811264528) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 17114325175) (lf 864791188308672552) (lf 17114325175) (lf 17114325175)) (node (lf 16040927463) (lf 1130534357749841932) (lf 16040927463) (lf 16040927463))) (node (node (lf 86321394720907) (lf 1008913529518686238) (lf 135251071254566) (lf 86321394720907)) (node (lf 103915460010125) (lf 810731500911099928) (lf 103915460010125) (lf 103915460010125)) (node (lf 110514274869385) (lf 11543347244) (lf 110514274869385) (lf 110514274869385)) (node (lf 2007157) (lf 1130512368188047382) (lf 2007157) (lf 2007157))) (node (node (lf 1220629) (lf 107215269232704) (lf 7674737348549831868472) (lf 1220629)) (node (lf 93091568025198314593337364) (lf 9371720694350722990108) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9371846808334429126708) (lf 1761367) (lf 1761367)) (node (lf 3227907) (lf 1130533259983028262) (lf 3227907) (lf 3227907))) (node (node (lf 7896026205551489900678) (lf 6346391609265000529936) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288719513) (lf 9371729702649489375262) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101321375) (lf 1008922871206674508) (lf 15101321375) (lf 15101321375)) (node (lf 3178821) (lf 1130537662727225452) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 963877532305375248) (lf 127553281785876) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 702645109854011416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 1144024264971190312) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 882790748645785614) (lf 1925227) (lf 1925227))) (node (node (lf 25840603750411) (lf 1335336) (lf 114362497499206) (lf 25840603750411)) (node (lf 131403384971431) (lf 9371810764144247308312) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 810743595539005486) (lf 59928820162629) (lf 59928820162629)) (node (lf 13798700558169410289718) (lf 12349300792) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 117110136283283) (lf 1335372) (lf 8707908145663846449220) (lf 117110136283283)) (node (lf 9002857885867424759956) (lf 7822239228152575868956) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272597) (lf 109963377180726) (lf 6510272597) (lf 6510272597)) (node (lf 3162383) (lf 1071957876786708536) (lf 3162383) (lf 3162383))) (node (node (lf 101715094446217) (lf 79169937801232) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 7822320294045380313118) (lf 1548459) (lf 1548459)) (node (lf 106994141370981130044981282) (lf 1130484879457419272) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424597) (lf 91268592222216) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 9002758780282980319240) (lf 1335429)) (node (lf 846763051944411276) (lf 7822203192758487072784) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 499765) (lf 819749693805658152) (lf 499765) (lf 499765)) (node (lf 7852630117) (lf 1130533257969762312) (lf 7852630117) (lf 7852630117))) (node (node (lf 110511187370119) (lf 878288799225069596) (lf 127553416003606) (lf 110511187370119)) (node (lf 2751766537) (lf 864774695634141208) (lf 2751766537) (lf 2751766537)) (node (lf 1035945575462789314) (lf 7822203208151649861676) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8523735147) (lf 1130494775867523092) (lf 8523735147) (lf 8523735147))) (node (node (lf 44531361898509) (lf 900815587817930787) (lf 8560036937906308562980) (lf 44531361898509)) (node (lf 532527) (lf 6641539521041959993372) (lf 532527) (lf 532527)) (node (lf 123159329702032) (lf 9371846805035894243374) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443580601) (lf 747687708499165220) (lf 16443580601) (lf 16443580601))) (node (node (lf 47830836387863) (lf 1008922877850550356) (lf 47830836387863) (lf 47830836387863)) (node (lf 135802102669463) (lf 8265105201110486532124) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 1008911876090331200) (lf 1810587) (lf 1810587)) (node (lf 3195173) (lf 1130517868967493702) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3219847) (lf 8781695088973470040072) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 7379562399781945344016) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228309039) (lf 963865983540641832) (lf 4228309039) (lf 4228309039)) (node (lf 9003074085041038983332) (lf 1130494775330652172) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11476787339) (lf 86865915215902) (lf 114360215797796) (lf 11476787339)) (node (lf 15772016811) (lf 6641611576436974796824) (lf 15772016811) (lf 15772016811)) (node (lf 5436416069) (lf 8264961094718503436332) (lf 5436416069) (lf 5436416069)) (node (lf 7315726417) (lf 1130538756333289492) (lf 7315726417) (lf 7315726417))) (node (node (lf 114358941237388) (lf 1144013269854871604) (lf 7674674288259443916838) (lf 114358941237388)) (node (lf 16308936883) (lf 954848888546983964) (lf 16308936883) (lf 16308936883)) (node (lf 102762974726246480931749908) (lf 100067638165556) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783983) (lf 1130538757407031332) (lf 17114783983) (lf 17114783983))) (node (node (lf 118209782161559) (lf 8264825971336519286800) (lf 118209782161559) (lf 118209782161559)) (node (lf 35737953558569) (lf 7822194193255813709854) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 123158724870216) (lf 6241820749) (lf 6241820749)) (node (lf 3211577) (lf 1130534362313244752) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1006706695) (lf 711647910458277904) (lf 114358739402766) (lf 1006706695)) (node (lf 99517413499013) (lf 123154966773776) (lf 99517413499013) (lf 99517413499013)) (node (lf 1581121) (lf 963870381587218472) (lf 1581121) (lf 1581121)) (node (lf 16577847527) (lf 1130538755796418572) (lf 16577847527) (lf 16577847527))) (node (node (lf 95117487743109) (lf 95668450738216) (lf 127555697705016) (lf 95117487743109)) (node (lf 1062952877763674276) (lf 7084369463003828371480) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 128107132035269) (lf 1144008871808434220) (lf 128107132035269) (lf 128107132035269)) (node (lf 13724904574675183108148) (lf 1130531059885998102) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 29139004497941) (lf 963875879145463872) (lf 8781587028970692018232) (lf 29139004497941)) (node (lf 99517816152213) (lf 783712102170083356) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426780905495) (lf 117659824472116) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 1130537658029604902) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 7084261372214724771856) (lf 31337759301653) (lf 31337759301653)) (node (lf 12953526453) (lf 9371756724247253647390) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 123159530176596) (lf 1843297) (lf 1843297)) (node (lf 3293509) (lf 1130538762373087342) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13355835527) (lf 774702703288090648) (lf 135249863294996) (lf 13355835527)) (node (lf 819750800901554310) (lf 8264843990133075312664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 97926681115943859833552900) (lf 139646433067048) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943819) (lf 936833944174329870) (lf 16040943819) (lf 16040943819))) (node (node (lf 87420906365067) (lf 117660831105064) (lf 135253218738246) (lf 87420906365067)) (node (lf 131403384938639) (lf 963853888912982040) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 7084369475098456277038) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114783975) (lf 16845930564) (lf 17114783975) (lf 17114783975))) (node (node (lf 99516071190661) (lf 116561319460940) (lf 8707800060372300988486) (lf 99516071190661)) (node (lf 1499191) (lf 105563585773596) (lf 1499191) (lf 1499191)) (node (lf 6510272537) (lf 1008906378532192310) (lf 6510272537) (lf 6510272537)) (node (lf 3195157) (lf 1130538758749208632) (lf 3195157) (lf 3195157))) (node (node (lf 828746454143238280) (lf 1008885487810969616) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1564843) (lf 954849988058906654) (lf 1564843) (lf 1564843)) (node (lf 1876163) (lf 16845438984) (lf 1876163) (lf 1876163)) (node (lf 3293529) (lf 114358336749576) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1335431) (lf 3260777) (lf 8781478916191355863048) (lf 1335431)) (node (lf 8117414155484147122316) (lf 7084360451406527102992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953559221) (lf 11543085096) (lf 12953559221) (lf 12953559221)) (node (lf 7852564517) (lf 1130537656016338952) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187435657) (lf 783715955829489692) (lf 6789140491931134230550) (lf 110511187435657)) (node (lf 57727112224777) (lf 954846689523728408) (lf 57727112224777) (lf 57727112224777)) (node (lf 1035945575395639430) (lf 7379508371979579588652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 139654017663206) (lf 1130511268542185492) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1140957193) (lf 11678277678) (lf 7305739405685070168100) (lf 1140957193)) (node (lf 368681) (lf 86871887822876) (lf 368681) (lf 368681)) (node (lf 123159329702032) (lf 1144009971320061998) (lf 123159329702032) (lf 123159329702032)) (node (lf 2056435) (lf 882795697320525860) (lf 2056435) (lf 2056435))) (node (node (lf 47830836371463) (lf 1144031966183538774) (lf 47830836371463) (lf 47830836371463)) (node (lf 135802505322663) (lf 864777994169024542) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 123158187999296) (lf 1826971) (lf 1826971)) (node (lf 3326245) (lf 1130533262130511942) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630814725) (lf 3441021) (lf 107761535320076) (lf 4630814725)) (node (lf 417827) (lf 8265006115321614434320) (lf 417827) (lf 417827)) (node (lf 8523341871) (lf 864790088797028392) (lf 8523341871) (lf 8523341871)) (node (lf 7047274567) (lf 891797947766325260) (lf 7047274567) (lf 7047274567))) (node (node (lf 24740957888523) (lf 810734798842003486) (lf 135250937036836) (lf 24740957888523)) (node (lf 7315234859) (lf 783709903146827800) (lf 7315234859) (lf 7315234859)) (node (lf 4899512329) (lf 7822284272944942678060) (lf 4899512329) (lf 4899512329)) (node (lf 7986913395) (lf 1130493676490096662) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675923) (lf 13087719478) (lf 7305793449980110340134) (lf 1543675923)) (node (lf 1482805) (lf 6420241642551826022428) (lf 1482805) (lf 1482805)) (node (lf 121510330671253) (lf 105565196386356) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089153) (lf 1130511269750145062) (lf 2089153) (lf 2089153))) (node (node (lf 100615985488007) (lf 6420169578360718196752) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953542169) (lf 6715398556030482104350) (lf 35737953542169) (lf 35737953542169)) (node (lf 6241755165) (lf 9371900862525073948744) (lf 6241755165) (lf 6241755165)) (node (lf 3506491) (lf 1062977065811017832) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1543626759) (lf 878297594512916496) (lf 6125057700878335901710) (lf 1543626759)) (node (lf 1026919682631049378) (lf 9371954874934276915216) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 581699) (lf 12885426216) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 10403037198) (lf 16577781927) (lf 16577781927))) (node (node (lf 774698310208405636) (lf 107214463729704) (lf 135252279214136) (lf 774698310208405636)) (node (lf 1062952877763625100) (lf 7822239225953552613400) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1044949476249747652) (lf 139649520484396) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16443547829) (lf 1098963531296833558) (lf 16443547829) (lf 16443547829))) (node (node (lf 46731190509573) (lf 109964249628744) (lf 7674737355146901635140) (lf 46731190509573)) (node (lf 101716973625493) (lf 7084360458003596869660) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976533143) (lf 7379562420672666271798) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 1130511270958104632) (lf 3211529) (lf 3211529))) (node (node (lf 3825410071) (lf 8264852992934283558928) (lf 3825410071) (lf 3825410071)) (node (lf 516157) (lf 9371765731446508404766) (lf 516157) (lf 516157)) (node (lf 123709958095056) (lf 139653010145376) (lf 123709958095056) (lf 123709958095056)) (node (lf 3227975) (lf 7674476113383164837896) (lf 3227975) (lf 3227975)))) (node (node (node (lf 7305658333200028598407) (lf 83567984271384) (lf 7305658332095684329492) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 6420178589958019465240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1026937276696404162) (lf 17046683688) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 893035) (lf 1062934733740933134) (lf 893035) (lf 893035))) (node (node (lf 96217938927759) (lf 783720896249823267) (lf 134154378182736) (lf 96217938927759)) (node (lf 1071952929991475342) (lf 117657945423896) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1712209) (lf 7822239238048180518958) (lf 1712209) (lf 1712209)) (node (lf 16577781943) (lf 13959913552) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 123158389325900) (lf 9003056051943247773766) (lf 117108525670533)) (node (lf 65424767508503) (lf 9371810766343270563868) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510157849) (lf 123157516910646) (lf 6510157849) (lf 6510157849)) (node (lf 3326231) (lf 1130517868833275972) (lf 3326231) (lf 3326231))) (node (node (lf 253979) (lf 7084324422609508073488) (lf 253979) (lf 253979)) (node (lf 1466523) (lf 116558836432926) (lf 1466523) (lf 1466523)) (node (lf 1892547) (lf 1130494775062216712) (lf 1892547) (lf 1892547)) (node (lf 3440987) (lf 135249057988616) (lf 3440987) (lf 3440987)))))))
set_option maxRecDepth 524288 in
private def p37144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c3640287a6a617183c33353098ece1f0c3f2848ea60f199c982d27b10354c0e172826c8ad7117430e852f08e915a62b485990ad5485603e9214a60314842b352ff8d8218c430552fd8a6211d28d3c465234d4bee1c192eaa5f319242ab8490a5ef4b5c02e882125eb02343b2c8050ec90eae03680a687530ea41fa83aaa5e7010409492c6a4d708e493552eb84764baa978c2e1021920ae11d82e304da03cc3d2c7a50ee720ac3b952ef802a00440e352ed80220722975c64100ca09ba24bc467092d1df6411877c86eb01dc24d437186ea0fb41b852e98b864b9e2e585dea3e701f48f952e58362174c2b352e382ea171c2a341cf83ce078c83341cb839e00740e552e1a5c24b8c85c829b21ad4b8e14f82a721614b867fc8ff1053a3fb296fc2410096097296ec3c107660ef456b52dba5b6419c0ef9060a5b707940ec9090a5b305040c246938b86177a348c6930be61a423d6c8250f594b5e31f8666a5ab14ec2d5423587e20fac2e78234a5a7112c1d152d182820722967c5f10be61a82966c5110a1237223edc81b106a1f6c2474251847200dc1648250a59705040c552c981660422963c0b301bd4ae60b692b884ff197c13f52c5888a13f2961c109056202cc16e52c188ca170c24347c190a20fa43e687c0a57f0e1c95ec84d0f6720cc3d952bb88ca18c424385c70a82463a95cc5c7231d4ade1d0871a843b080410e52b58b9e177a959c0b301b94ac6103820101b9148e29186cca55f02cc08352ad8e6e1a7a955c245056200a2946c05d25194aa61be826ea54f111422d52a585c21a8a951c01f0c154a86326848f88be123a94fc45f00d2124294ec33308114a6e1f8840305a94a66121865b0c154a5e352875ca52b196c037827aa527022c3cbc797252320dc3af528f8d4a206a946c45f091e022c945c7db106a1d72944c01d0046041a943c2af05f54a1628889f0a5073dcc1a28eb28fdf20cc3f74255847247ac12a5281881e1162391c5b30e4511ce22e8472a4ff117c245527d8f2a49ee41a87daa4f349e48648281217149e614c828d215d49de1be8c50a4eb08e412852738542269a361c71f0d8549c622e8613097211ca937c76d0f3149b635182af08111b0e36185aaa4d70d1430a803b04a51ed630984bd0ccd1e861e287a1106a1ed2934d2690246045482b5269a072047482140e58282061a070c0e1002603928d4c44d2351499e0ff8439032a08922c5c41b0d121c9a119c203046513f6157830089f313e42c584fc831f07f4299820c8313062400a818e81570904022863306c2098a054c0ab002202a2932c06d01511d3602884808e97003c3a6874aa4c719dc276449f80f6127a930c5d90e66497e4238806a453002c0009228893f119c2b0865d093d4976229873aa4b7189c23f52598c5219b292bc61504a14956121827aa4a3090c92852538486198413d5251872609f2927c5390a7a16aa926c2430caa09ea915c00b000248aa925c6e10e35492619983a4a48f01440c547b7a46a1eda3fac02303911d4e3a987f50b0949160a081cc8e771c7439d47b990461ee213bc24304ed490e232824100a600a2920c52d0b0948fe2669230a47b18b424351e3801200048f14777906e1dda740ce831d0216aa91dd235103948e631a805309051f5e40287d6a3c7058c8f18584a46f1fcc91ac8370f2d48ce26892318ca64882917c53115e148b60a184088f3f013c1b4818a8eaf1d5c3cf40bb840e02ea915c6130cce478423a52298b0a479423a5227903e489641187f4a44702e4083449988ce1262910c4670935487e32c921d8cc20bf2904c2432411485623392148eb71e4c2ec875b1021482613e86550cc213923c5d2090f15486e34a8300a433201c2ec52178046071a90ac6610935484e32f827ca423090c13f520f828e071a906c141038d46462e29190a41710a410d52099092201a903c17f02da00a20bcc16902f200a210dc5c70435481632e920388ce127a900d1ef0bb147fe2338661093d47f6121866104fd47ee3e9876d90561db28fcc3db154947b610091eca3ef058c3ea877990461de28f1d1e30eed47d641b87d0a3e7198413e51f18e9220228f7c83b101147b6211821ca3d71f5c402879ca3d310848e151e78b0a47963e891e3906e1fca8f0c7d1106e20728efc203040e041a8eec6710d19476e3d78833107d476688186af2209475e15782fca3ab17f4301869ea3a717c42f9869ea3a31d6442151cf817a19f48e151bf883246fa8e6c8471071472e210845aa3930f548cb51c787fa0c128e2c245048e10228e1c2af05b546be21791ae8f5746dc22c47838f8e1d2641e8782855b1d243d582aca38311a423585aaa37f17043428726a37b0ccc8ddc2af084a10228dcc1fd0b8208328dbc83b0f8d46d62138173231d46ce21282daa363087410c8427031546be1988386a35b170439251ab82f607ea8d4c203035e08ca8d3c63109091a9e3ca86a5906a1e82086c6a50bf61a9a085c10b003604323e5c75b0f95204e3a488130bdd46960d981f8a347050401451a1840608d28cfc5210a8d20ee41e883aa33b1f148cdc8490f1546664278791901e1e42423c849108d465e20f845aa32b109416b5193908e21243e25191885208723acc7590f0d086e10081750435463e100821aa31b07f42da840f0419462e0ff84330449) (ReplayFast.packedGroup 6 0x4eee85b849910914ee67918f250b554ece3aa87a6a75f13c42395127a766449c0208047275d46c6311866ca24f01b4893883d2766011c8d890b6a24f4ecc85b80470082449c9d7d0b71b5a42cc278903aa24f01b424c93af225612e489353b380da4ecc05381ed21614ede03082e30c8209b2898c6bd0d6a44c29dad2a1261a4c729d9d0b700da12649d590b51b6a154485f8c6924264ec614490aea4e313c493853af895a128c894436786ce150a9d2c06327494bde97b92a0a75b18b424153ab895642d29d4c64f0cda1cf48e953a7819e00a29d2d2a10c9a0b8c97b537790964dbe41d91bea6ab050496881cd266b113498bc5cf23414bfe1bb8704a5f3171410c47a581ea1e9413652f78fca1ea4136529585460a2488b52578cb649528d8c4b70956449a8d7c779001d212626184ab22551276330849c907b194c24e477b83b21dea0c7c5b5031d20de0ec9354905701844154835896a4bda419c201236102463208090905b12c49b7482580ae4dda411c64f0cd9206602d93168bcf01942f3481788ca4bfa407c0692669203622f92f8900b08e492b420d83fa0832113c1ff044d093e11c824e849b08e412642538472094a107c1fd041d08460fe8210841707f4105447188ba11c223bc45d08ed200e1d891ae845307fc114422583fe0892111c1ff044509c611d827084d708ec135449188be1242136c23b04d91f3625e92948f271f343c947898f9a1e223dec80f0f791fb6407880c8f87203c3f647678f861d9a3aac8050ea91fde40287f68fc720143f147eb904a1faa3bac8250ee91ebe41987ae8ea320f43a843e9907a0fa23f4c83d0fd11fee42487fa8f6321243d84801904620b23b5c8370ed51d1e41a87468bdf20642f747ff902e17ba2c6c8030b191ff63ff858c8ff71fec2c647bd900216323a8c7fd0b190fa63de83e8801f1d44007474f8e9e003a3a3c747001d1d563aa800ea747180c346534984024d22998c06326614e862e292b4a63b01a498e439f89660e7a1bac46706e9148e38f852284a3186c12852a180d24a82931c46924c549ae14e926a8e9b11943a6539f888a472a91ec4652479496e232925aa4a301e4928539d8caa49628c8c20123210536102814c8d9b1c7c36642bb848a0aea13cc24304f113b623484ec842f080410b42198402086210fc201043d0996120826484c70904131425f8482097a130c24104c112062328480890f1194243467b8e4219ea24ec46709390cf6123833c8a5711ac295425d84820972118c203046108de1018236845f080c11751ad883a46b2241c465090511fe232847ea42701e490953658cba4d9298dc079263547f603e91fca473119491c505f80c601a482f539b87fa0fdc1d2427b805217fc13d448b8c7e117c983848aa733069c014526581ee00a28f0c4bd23c10b7e0f6926484df190411d938b04dd0b6616c83ef05bd479626792208b1315ac8f28588a72f01c490152fd897a4bf29cac65d24414e4e05780f4a52b00f497e51bd80e21efe32c92208f0f18b499e42f5889646f2177c78707d2203c3df427d80de090c94a865b05de0bd413e5391867e062a99fc06f26591ea63e187a8871f0a4499f427d84fa0e3c204538f8ba249728f0c03d0f6a478497e538d80de029a048c29101224e2e9478666a427090c1d09212a6a74d4c0d1538984860e5432f8278a65b090c9965387867e058a97ec45d0c264bf29c2c55118d94de622f9378a5ab01f48ff453f8a7e4b529c1c62b0d1511d622e8474a70308ec137533f8476190499f537f8c7e123a9bec113011509fe03c8243074209fa8f9c24323e54dee01781e301194de62a98490a60708ec98151f3872647ca9bbc641262d4dd605a85aaa6e701dc9015371823e022a9b7c61125ad4cb632f932ca55b19c4956536d8ce616aa9b5c6710d154da6948808ca6a307bc9a8455da52e021a2acc55d0ab14d9e32984a124414d96233807b0ac212729b1c6530937119c038849a8edf20d43b747bb90921eec1f4531784760a2c98b477f8f861dfa9b0c62323b94d7e3b387c30fca123622f848ca6bb180c35147d188ba07943e8535b88ce194c26a849aa6b3090c8f953578e020ea2417c1e9014d153602180a08a9315242c8854c8fa314c401e85850fe61fdc41b88050fa220bc23a85e30ddd4d5609f8531034616149a9c77f0f861fe29a8c043014d4d3e3808568890b1194242534d891e4d2e07a87730fbd4d262e38218a68f17cc35153458b42166c2b1534387fa0bea3bdc03d0a6204fc23a81a30f9e20d43bd534186fe1bba2f3c5e70bc24cfe1bd826ea67b1194026848286bb0d741aa8408a6570174995808c812308ec048533b86c6062299cc5ff0c0200a299bc2e102114cd622f838325f24c74986d30d0fc54cce2338623009a133424145598ab216aa998c645091d4cbe0db81f8a5531a7c378860a873f0174989439b87360e7c2044829899a19b240ac837102a17ba413c827106a20a2048c64b2551023e047800101214cb61ca827ca6571d9c3e187e525414ca633886a2a48b07ac92253278c9e1a8a992c73702194c8e3a4878ca6430adc2045291a5221f4298fc0330ad54c7611d864d04dd4c6e32a9250a633090c13e531785c609b298ac2e1021d4c4e22f86490aa21242988c455261f175411952eb9042199a3d0c7a125d5)) (q (ReplayFast.packedGroup 6 0x8328edd1db069d54661b983fd05ad545e1fb82d6aa2b06048c75513a39a1c92a88c7bd109d543e2228300aa1b1bac398550b8b32150aa84c3310f750d061a082ca8b6f104c2db80cb02c20842a83c0ff262d541607f8300aa07474c41155018caa09e2a7fc045014d53f632e849a8f871f0c42154fb89da16aaa7cc0d9043953de16a94f585661a2aa79c051275953c6301868aa32f110c1e49196a9df013c12e54ed83221b9c1d354eb8c52097aa74c5c50439539e03d8498a517016c259864d011a4a2c24854e58c425162a71c1e925a1538614a94d2a9bf0794298803d23ce11d2a6ec62929b7011413054d9a75613540db80a6a75713549d554d780ae046404354d583c2515c3cb808ea9a700fca3991eb0ad50856024818d040208542d551a380e6468aa68c1450051533e326826ca99b516408f9292a9971d9404754c982860cf2a05c0752815531e018811f2526525aa62d40b05ee070c08754c383ce530608f808ea97f044494654bd80ee1efaa5dc64f24b152e601981e726d34da42b554b7827627ba9f0c53527c1495e03a9256a96b190433354b38c821ed2a58c0af04d6066e079819b0e9552be3ae86a510494d762fe935ca95b00bc25f943aa957012c130424d868a0932414c6271051523631a948ca9530a5c30f834b010e529e3cb8252a8fb013ca3e53918c424e42a52c5d32341528e00882628d8b1b1419e54a1a4aa0bd498c549f809e0d9412e842925b15276027863306d2098aa4dc04d0901526608c928c8abf157c90154978c2a5162a4ac63500a6121a931c0b524c5524e016928c8cf319e415d5491806602329bec02d00ae4df2a47c14106be062aa46c05309094bae3b292eaa917132c99e54898c4250eaa43c62124ea0af496354858c4e135c99e548380a650c28d3c051234d5206019928ca8ff187ca2c54658c4e5192981c647260551f6314835f04c551ee03e923ea8f3191c40c5473868e51caa3bc07b246151d63108472a8d3194ca3454738c3e094a9d7c621275d51c6322802d02424a32a37c6530cd951b619983a68f6f1edc1e254338a6250caa35c08b252e09b2a34c4d106e9519e03c9430a8cb13342415463805a044ca30c05726624a2c044545f8e8e1da4066545d89e2319aa2dc06b025202cc99b5459806e0b0c93a5457807a51561a28252a8a701941bd93808ffb1fbc3fe5441807e129ca208252a833506440e54518666112c1d3544f8b1e159aa26c4252385512e0d5814ca89301b40f680a6a88f01140379430a88b18a41305443851a4f6c94787b4a88348d440e92d6a87f16642ef543d807e1884a1d83450eaf1f643ab8252a87714c423a54398dc21522a1bc1e9014150d603680a4878f0d1493587b7078d50ce310927523d611d2a18c6550c5250be98c925504c60bd4130542d8c6a098aa15c42108b650a61fb82da8e5f1f043975427808e136405254258c6a0982a11d3790aa61d4e3a987e0a84301b40f680a0a83f011412e541d808e0292a0dc06f0141506691a8252a82f01c426a80a4a82b01c49ad5413808e136c0524c57875e0ea41bd8c56a823134c052540f80d602829c8c03f08ea094c2969390a81b1904149826ca5ef193403482e525ed500e01e9402a66f193403486a5266e09b2a05c2f7280b196c908526582824994968525785ee495a851c5532145500631f87daa7fb4ff493f537980ce4de2826c6bf0ad61bbc40087d48bc7178c82653cb879e116a9dfc06326620b9c9a5535586660daa85ec2b70c15423e0a68028a0cb1504243484985ce28522f1d40100c642dc244940500de2124250940b08da137c32a925526320b841bb908f20ca4cfc98d90bf277e4c4c2f187e1244a160429790bca11f047485b506590925014a008489216e01bca05846d09be018c250940f281a42c42a893cb03a6077c8329355211d503e037865526320ddc92a82e10942178ca06c70d217d178e0318649262615443ee87df0fc247d43b9880101ea1bbc00185e30a0a11ca9aad3551bb5502ea0588492166136c85c540b8d7a42daa04c5fb0d1544b689690a0a80b501482654078dc2150aa02d0af216e0474a0088490942501426d90b300c64a8417187df0ee603d400187dd23ea15ac9d28289216242f638b90bca80b21242509401274a0a3485c51fb8c3202bc01c82c7019a47ec23954019092500485b86bd2171500e2988470a803135485a53ff889e10229fed2250fc14f2e989855127954fee1f7821c871f01941c753f986c6150a9fbc65924054fd62e18544a7e71f3c9f8d27b25414c1e31f848f0c264c1a9f7c4550baa46829f6c6130ccd4fae40d92d6a7d3184c13753e7a3ea20743da5065a0ca079485853e582de05329f1c6110ccd49c601c9270a7c3187423a53df833212429eeca9918da065c5d053db85c609b29ecc7b9001d1d3e3a780f4a7af011c9eac62709054f4e17187a4a7a3114411753cf8846463a9e6c447045d428e2a890a2a7971f849128586a7930cd40a653c79a46068467e53c580de029294ad29522420a34889474f8ee61d3a9e1c59b0bbd44b62a9855522594f0624184810c62151a893c5cf046121269de8849224e36d49dfd0b50aa6423a8d3c541234d4ef60388498a75701c441e4849909201c49d553bb8baa08da424c849107a4eae9d590b6909342dc9dd80711091) (q (ReplayFast.packedGroup 6 0x129c78147999bce011c02280432b621ae472287131c4e38c471d83f10b2e0ffc2d28e5106e6152c7c240079c5e001c35c8f02898f1ae47c041518942131ca5e8f9881831e743b294c0800f047c163890310ba00ac1f8840305b608041ff890b049208e430d829728b21e543ce87650e2656dc003845f00ba533404384a9095e3df47dc805106e63a941a58b41194203040a88746800f1c4c14b861b28b21e743b287990eda1e5411c811f058e020401583f108060b6cae684a1000e021c42d8135297a3e9242dc02b0402280c4de885b09e656bc06080510e8e05447524007800e015c06684f32b91573614b861b28b21e743b287990eda047c16394cd26fa001c06684f32b5e39dc7ca84cd297956de48582970c3651643ce8765120621740158207040648ccae694cd26fa017402d8e732b6e3d02ae6c71309663e961f882c708060b6c7d2824907e2165c1ff85a5097e3de402883731d42151c1a585331949572e25984c51f29572673b94bd1f29571e1008b470b2e16940b0854519a1385623992910115242e70a82c701020fc420182db12163efcae24fb18c4e19b2485c2c710ba0fc420182db040a165c2d282072486013c31494eb1f62242c12f854b2b8a0a2c79e8e951eaa13d429a8cd0ab8b1a0c60e490b858e3ce47ae828b12153ec61f883ff075e571270ac90310ba0fc420182db07fe3ec41d78e15009e53acae2c71306dd3856327931924ae398c0578e14ab87081c10195b785ee043a70ac2a1023e0b1c01583771c2a1d7c3b1876b0f72033427a8f1f00a23a4472483c5069256ce3898f309f63240c327811f058e0fc420182db040a081c92b93191f62490ca75939d079a12847358f5d23f713d48fd4fb18c9e4c641f8840305b6167c2d28f1b26364cb475e8f350ace15540ee83d315613e1629a834b19493ca61c992ee9c93081410181d303c2075478d8ebd0726071a70ad4c3023e56c401585a90b3e165c2d284a103ce535c0438e6300ba01649dc8ebd28d212740db90b709e62ab2488c05b2605243e10382032b65242e27a8c1c92071abc785485d87e2100c16d8e7f121e0fc420182db040a0fe410395b11216240c18082fd048600a442e89110d5e3932488c46509ea3bd242ed5b1040222742328e491e523e1406284f110ba3ec409695b7052e3852481d5b11206081c101810f040a081cae08243122156c6ae195b11c91570e16182c71e515706ae082e705c63d42ae0c5a90b3e165c2d28e6705ca3a02adfc2070406043aadccf3d05c639ba73fc205040e56e2487ce7f07e2100c16d8205040e243c16282c72b7238c2adec2070406043c8ef82e1022251aaaddd297011556e613082410bee00a2487c3f108060b6c48755b588661162485c205040e242c4868028ab5f56bc27984ef1c7556be72184f51ef9243e1028207121e24464888028a62b3e7426d8fbf9f7e0a0414b8dfc9f7f3c5c1458df89f3b3e7414c828d1e2d3e7679382811e913d3609691de9cff0fc420182db040a081c7248e7f0052090479482c3121d39fe1f8840305b63efc7a68e49040e080c23284671f0a3e7401c864d00d256bc79482c30c420a0493a87950d4a4f6c13693151cfd56ce09681049f7f08141038243005217dcad98e491f7e09847944fbf88ca3e142fb865b058624342788fb12b6a3efcadb82970cda137470a55b785862352adac29911a956cead982c50d062432ad9c5f708ca56cc163890d09ea098478f55b384c238c2481c205040e240c4808028ab630b1471855af8bee0982ad6c2070406023ca6b8111020e38923a9c5510ea64c4a12fc36104bd56ae065820eab5318b43158542ab4f16cc3d58726ab4b174c38081c30acd568e122824305f556862e380b9016616ac1f9821cab3f16d4a8d5439830650e2acec1bb038200a2acdc44d0ba6070c119559989d213843299202ab2f11340d7822eab2b174c0d88230ab27174c0d88232ab2311340df822eab1f16d4061958da3e21762ac5c5a10b36159a061c4190186083aac4c67309d9561e0b98370ab0b401c897829322310c0e30186e485ff0c0c1fb82feab0705d49a4556d884e55b2aa6d54d0e4d56060ba8544aaff4e6c17e557d836a07e2abdc5c5236955e622282fcaaef197c13c55758a520532ab9c07504ed55c634c956f88821ccaab6c173042d54c60a79530aad711148e45563883216dc36a8789108a558aab4c5bd0e4d1b1e363852aaacf0e4c03c920ca437039c90d5565829e085aab1c6890b7a1ca22c5c5bd0b1555863878568aabf1b548ed555d84e64b4aaadc4350e614f2e22193caaab3105c36a8724aaaf10a406c821702ca05c404992ab2a71554606b9550aaab0abc2298300aaa71a64399555181a200a2aa7c62d090955363de8842aa971f0c27b52bda57a1cc2aa4c17b0a8d551e2e29191231e012406981650051476e20b91db0e491e3e3d9878eaa8b18c4241554380ea0c02a9fc4292a7d5506292814caa7f1714a7c553d87b6116aa9cc0d9042e54e416d553baa6e0b52a9cc2d502e254de3178262aa6b05cc1b755338a421592a98c6cf06dd54be06c8216aa5b05ec1b7552b80ea00a2a78c5f529e154a61af804f04c553fe09b813b05aa01aca7f5527888654961e8845aaa47173c8d4550788a2541aa90c4410e62547e8cc8226aa3b19f416d551b82ae) (ReplayFast.packedGroup 6 0x390c25d933b1c75530e0a893672985157602d855d260557a68d88006a9871f44a058151000e188c99d936b005a119c102820729860904014804f2bd2016c045875f0eba47d435293031f6a3e2475784f1280557a6a618207040a119c1208029009e3d1479e8e9509e256fc3af91f5280556fe0f1808ea98700b4a618f451e7a3c5ca7291eb275d530e016805b01161d7c3ae92350d4a4c0c79694e51f1151e67a28f3d1e2e13c41618cc6a67748fc0a848298ca620a20a8c4890fa20e54201820507e2081c7228e111f5a3d24016811f0516016c35a8fc326763e0492182d51e4e0b0c4f1813502a253342f095bca677016c145811f005a13c425d808b0ebe1d748fa86a508e6178440c826d298639ea787c13113c91f461ca87d11e0537ae1508f6898533ca476a47d1abb6001c20183f10c4657bc16a8c291bce3c3cafd8e091c32191410382052486381401c840307f219b42508fd91bd656fc17e931906ee57a433684a10aa2413470e8717293a38043e88dec9e1f386410382052486100c1fc86550ca6194499c8dfd05fa013c1728ded1c423824702859f0b2e16942b185450a6215446944c29abf23c3c20195db07f20c0461486550ca65704aff828b186530a6afc8f0f2676100caed83f90602081c10283f12bde0b5492192090482001c31182010b2e1694afd92552b8257f40148257009e1514aff828b00b62cac614808b186a1d740b086a51d5e51e472c55ff9c6a3d447a08fd91ccd57f6ae08920abf7134433655f9840e08141f884032bde0b5492180070c461284a3795e69e1f0fc420195ef05aa576c1fc8f0f09424e74afbc2fd2b7d482601680331c753c3ea348207040a0fc420195ef05aa490caed8ef51df638bc019805d023e4824afb87dd0fca47d43b3808b05423bbc38b931f1e1d57de78594691df6191410282030c76153c0e485531d714826a348efb00ba081c10292431dea00cc20183f90406074c044875f23ea043c17e939d24120f4c98f81fb293a3c3aafac5310ea557ce322928cabe30a5c1508f1aabdf1a44003526fa4de0332af6c30124a957ae1e6836eabc30a54af055e98e1a3882af0c7191c01576e00386712bb6578caf055e7896612fc7bc55e5806200b471855e38c461a32af0c3951e05577e2a7863aabbb193c34f486f90de15bc43655db800e0fc420195d985aa18bc9b555d78a5e23ca1cac007080608141f88207072a575caec924305aa5312aecc4a10f7e132470484a71c09575e1ca84c90d663862ae9c6b31f11487620183f9040e080c087921d06e957363598fa0ab5b38eca62c62d23b9530e17095bea92f18fc946540b824a047c721533b8232047c71252d98276477a7ecc0af022a4efa7bac65725593d5614c9496872b081410383951eaa379c70292431bf20a64a4b86b3246a386440e8207040a490c6fc82990c2a4b5c35e8e091eea38327aacef5054a001c201820507e20804103924305aa3d54718861500623f6440e8821246a1d9412995ad067e074c0ee81e31c56389c91dc05125b13f661038205248638c430a86b325ae1af47268e3f1c863dd626587be9eab18b41528fd91eea3d527ecc207040a490c31686b31fab47747964f758c2a525c91d95c89eab0a94a4b94c70d661e7402e805b0eca1a3c7aa86711f410e561ca80069eab4cec32c865d1fa918ee02e8490872b530c15283950ebe1d948fa88211fb21ed21cad4c3054a18ec3098f5523ea207435987b52b924b5c31c86411eea4cec71f8fa11f523d049be8395281639ca99dc59f0b4a081c901933b1eb2159c7ea8e55298a4df4742533b893e4ab472695cd1db53dd67b792ad1ee93d5615280330c261f3423a856b0a5a3bbcaeb811f2982022c0e995d300b608047aa933b1d29574eae995d78402389c72883630312074c0f5808d00b238aaae9c2010406047ca60808b03a6077402e95d32ace06241b18edeaba73a848f98e88a98718ec6f38e010072530c14c828d1bf237f4ae987cd0ad637b4a4e8e1caba74cb4710863d0b3e16943e7927b0d66386432d92511be2159c9bc92031c11530ea61863d0c8238849968dfca98700e430982050402199c8f0881d1bda47d491a84750ad653942968e1d1bf20d8c027818c8c77184c1028201054618ec33391e1103a20848fa92350eca57546f38ded0072539423a856b1bf214b470e804f06d2063231dc2a30c7218ec31e95d70ebe530caea95d2abaf47d47ec55d58066079ca6095aca9873864a618e4c9fb318f431d86391fb23864ae9d2ad1c413f6698f95d31fa24ab47ec55d38c561c1c9b58fd4aba319c494c55cf88ca119c27253f9840a08042cb85a5030e4fe40c255cd83ba5302ae4c63d0ccd571e12b82d4ab63017414d95b0ab6f0a3cad8c1e701194ce61028207267156be37887130d993e162a2853118e5242e32a866c92070df461e40c18182094212ac46d0942571c12a847290bb048c2788a02800f001c7834799879a4c62263c05903aa021a003c85d07e2100c16d85970b4a240c0038799058e242c02380430a8a3e1404d95b1098e3df4ad781231405131e26e84c6ab630b1c27a8cd1140614c408a81231cb23d347524f858b4a165c02380430a8a1e6416395b109ea33442988f850f7e3a82ad8c0471de93e96057811501993e162528cc69217001c6fa485b9df6)))) (q (q (ReplayFast.packedGroup 6 0x3c9a3e8ceff123e0fe420182fb10ba0fc44ae82d5017e25bc3e884a118523e7460982c31e3e12e47934c298b52167c2cb85a5186648c4614496f840a081c232804700511f4677f891f02460fe420182fb10ba0fc44ae82d5017e16a410282010b3e165c2d282070fa200a44b78f9d1c0a1354614cc291e8138167ce85a90b3e165c2d2923128f230a614093b892df3824617491f87f2100c17d895d123d21764ae840307f2381417d885d123f38d47128e3105020b8c619485d87f2100c70282fb18520fc44ae82d51dfe02fc48f8e111c1a13c44b78e190586331c04d885c9c33048c78b905f1cc6193405782e3269925be102820712de00a2708c3f908060bec48f8205040e011c99c80290c0e384435195c09c23246498a88d6923f081410384a31c1a011c99c80290c0e1a8cae0891e9c1b3c7c7378f3d05860b8c64a4e0587e2100c4ae82d51dfe02fc7178de71be2381470084ad09463e02700cf9d024608047008e0928ba3bd2704c09b137627bc06589e29c033e747004e059f3a011c700cee705860e526f8c00707e2100c4ae82d526c1379e20183f92bed30a61f8840312ba0b54003895f8bee1814347495d9dfe02fc7178207040a0904022802924863bd42cb85a509e223b4775828d05123c0c777947d0a8a3a3429889768fa3119c77d4395840a081c46988d50051097e0228e7e817f100c1fc820704061f4412f8e0d2816576c7da80bf05fa3d1408782e5026a28520a8c347182902fe3e8839502a202fc32a95db08060fe492a92d906011dae145864d2519097e3b5825f040a081caf292432411097e3b5815104be38fc25787d12816001c1ca80bf12ba18e432286491c9a4ab472a495d80ba4a34247828b052e0a843f28e351c6238e43b3947d2636022471381d51c55097e1ca87d102a202fc12f84f112ba001c31186b526d63e224aec76b005a1f44a05825f072a054405f8007080608141f8820724860b549b086b50a063cb47d0829700ba3e123b5c25f072a1f440a880bf000e100c10283f1040e379c2788e0524860b549b086b51c31097e3e8815104be1dac6fc8e09040e08149218e05094625723b5c25f1bce054470483950fa202fc20183f10b3e169412482c305aa1dac14a8fbf1c024c6c9968df10ada38842ab8cda8ed7097c1f8840304920b546f382c3183d097e3e881512b961f44a05839502a202fc102820704be38fc4af828b052e38d43b58e3092bf01741028207185238c492192091c76022c3af91f512bd30a6003862308060fc412482d50d6a4774726425f84be30a414b83f10806092416a8c1c9853097c3e8839502a202fc00385a908060fc42cf85970b4a30a416a93b91c223efcaf8931b265a3af42b68f350aae334a708c62328e23f52614c7d102a2081c102924312bb13846d6476ba48613849ce425f805a1f44003839502a202fc31182bd05861dac3af875d23ea49ec4ae8c2926c2081c10292430d6a3e242388f6f27c2097c7e84c298b52167c2cb85a527723c6c02e8c2926364cb475e880d1e6930a69508f1692bf3a64239495d85421f44a0594b68ed70b0c15e87d128160e540a880bf0ed6017402d80591e823c8c7668e7f2636013c7b08ea105420784047476b805a1f44a05831f011511c67968f6f28fa3aba05fc2050402081c1018e451c223eb47cc802d281612bc22f805d1f721dac1618f270482490c2718f81170225744af80bf0052013c75484710ebe022c044828b0542074c0ea8f4918523da2238d1f50e960554238476b9c8a38447d68f9928163ee402e84af005a081410082070ed63c9c120924309c63e045c08cc712be00a402782571d52351c0ab816101124a44238476b9f720174257802d040e080c14b9471011653347e1875f0bc21dac7d28e7b2b7a043c17b8f489f730174257802d040a081c2788f8124863c9c14b8f85a99a3a662f0928c82a30e54781800702a237f6311936a907b090ca61415182a21f442cf85a5247e37f48f9932d0ace566441e4dfda6ce37f2728c4bf098a3df26fecdfd247e081c102846702a2090c014802b1d3238e471d82a12baa1d7c8fa856b0e26394274ccdfd247e081c102846702a2090c014802b0fa23a647be8f65054257543af91f50ad61c4c7dc4e999bfa48fc103820508ce054412180291d321ad47c44e9989e200ac35a8f6f054257543af91f5275e500c796804f1d5d37f691f81511c3237f47024e1d85aa1a426fec207040a119c121802900561c34389935923fe388470e83770a9e190c8264ded83ce3a620a8c15126ce57bc3e8933b1c1a379c23382050b2e16941038dfd0482490c0148e05009e13c47c28dec9bfb001c0a88dfd0ce2188cafdc40307e20b543474dfdabde4cec6fe87d11bce0544201820507e20fe410382fd1c320b94afd9243099a0b546fc82c3192157ee7068de71c0a13c461855efa67637f43e88e0d1bce0544329800708ce100c10283f90b2e169410382891f7e3804120924328fa38146f6854509e214c4a6182fd1c320b9468d54c38c460ffc2d286710c161c5c38886cca67705443e882050b2e1694103940b26760a2c1508fbf1c6a3d1479c924328fa3cf42a28e9509e214c409d8a4ca6771f44a058151000e188ca618e3500b657bc99d920901161d74352930326d63932afcc08b252e4c0aaf7d4c30fa2) (q (ReplayFast.packedGroup 6 0x2852771cee304aa37d432a871919213b8e38c86231bf2097c003801104c6008412a8df50482100c1fc83ff0b4a0e9c648807504f20c04338860b0db61b32648c28b1921097e025825e9bf309547718df904aa5782771c7192be13b1620183f92712550c9964eb98bf61a32735cec51cd63d8471c81dd28c53a1631684650992090c2d482050b3e165c2d2820700a23cd401493b900f218fc75e81dd0aa64de43f092252482121a4b7c0490265217612a8df4906f06dc0fa425f8c5e0b4c1304255906e3bac0378255000e097c42e483784aa0a24777439789be029212ac59f0b4a09540e981ef03da0e5c7e88243265a25bc2b38e85106e127442d8eb91df63a3477a8f1300ce57d241bc24312de07b40f78205040e128404e933900524c6423383771d723bec74680671dea154c41b4e858caa0f4c98c470b8e16159a702c129000d0e5e12a81ed00d601bc0388e050b3e16942b2840307f20ffc4af8711060a0eb41cb8eeb1d0a39cc7d48fa105d60e0c2aa8d009d0b3c2c1018edf1d0a154c1c18d7c9dbf0bac764d3c7178d0e5e2cf840307f20c142d285651cb63b047668edb1dc615441758d2284ab100c1fc85970b4a09541cb801100d601bc03682fb1d82396c146828105c63b5475e947d01563f547448edf0a963b2429a8d20872f09541028203000e0104053933904be3e7475c81c9038e0e5c7ac4f9d9f3a494475e82991da9097e169825e9eb3167c2d28e9589aa158a12ac2551c1300440208006960b188ca374607840a081c3028607005109567048b051eb20954035806f00e206442cf85a51d2909567ac8e09160a06442cf85a5014e028412a8129235e3e7426a8e958aca4fe474a82810bc546be0c882050b3e16941038243265a00a4233856d0bc60a6438c8f029eb338245828f59014e25bc12193149eb30644201859f07f21694035806f00e20bec7ce895f0e2215b42f182812b823d047ac905f8aae348a704cb050c5e3824130504d8cae1a8a7eac5970b4a136c2a3954e9c130b4c003806b07f2100c03782fb017e38244af8fd52b82025450a4e099c12001a7eac40307e253fc0544b05960a04bc003806f1fa31c647024b058fa206442cf85970b4a02a405084dd09a601bc2b293f90a8a3a541468f811d522c147cc4e958b4a165c2a2859f032215947a08f3d1d2a2c162a9853103b22c127dfd29126f53eb61708fac9f73078c41a4fad8d4a09b27c2c28b05c6076c1bd94d7252e09aa7b4c4a9091d3d36097804101493ce61438c689e6b0814103824300fa00a278bc621007e4a4c93a4e99850a022a73fc35f0a8d1e9617586470f4938ee008810e9c573ed49818f449c43170420e87269c33467422c4e1180fa494a706d5c1142938260378e059e060a347754df185160a947a44c9185423ce2610c4af28e1257e00f80210c9e530a4a7c6231045243e1c18d0091e346bc0b148eb8df2158a3ccc1dd0aa64a2a05fc0071c5e045408f8e5f00d637d2003c007017e09543e8879891a700fc3108e0529c9226603093d28fa318b402384d909051e663e88255017e100c1f887990482090c16a8f9d11a622641618f4d048638d41fc95a31c4a0b8c46b4899840222641208e31019623aa3ccc0bf0f32010c015890f11e238bc77a8e8d1eaa1e743eb92fc91e301147734799921e081c102802911e20a3415185f72672001c20183f112be0b541318eef0f323baa42dc85b1de9243e78187d184aa02fc003840307e20fe431184dd0cda193c32a933905fa011448782d52b8230cc20183f905fa0c7c64a4395985e0c7c6484255800e253c12a83951bfa3eb21cac0bf0fa2090c4b782551efa253c32d8007040a081c3319319072a18bc02282630052119c7ca84a718420a8c1e68f649843119c26f88e6872b095472187d1129e495c73b8115017e090c4b78f7d000e19c42cb840307e208042d282d51be242dc14c8395183a010c7048c1b08de1a3c610862b0a9538168f5847284ab1af400387d1017e090c4b7894f1bfa38140918403040a0fc41038f8109e200e470684670052011402182d51e4e3aa4161862104aa12dc6634e0d92de3e0410282071f32128c4b98dad1496026c0144e05929e001c33886bd1c8a2576311868a929f3bfc05f87d1048625bc0038205040e2574317804504c64ce40149319232e253c77a84f11c5d253e4768329129d257605f87d112ba3814121896f08060fc416a8ccf183e38342788e3105323912706cf8105323c7a702c2bd04be37c47028e450d623932702c2c30d6a3cb26f8ce43058642da4aec40307f21f4432a80bf24aa0c041038203020e090c1028df112ba026c700c8f1005137c620183f90fa2195405f925506024c641218205040e080c083895d013600a46f8832912a537c61f883f92a4925763e886552bd1217677382951ddd1f463e88de70fa221741f8840312ba0b5405f8df11f3a3804706891f1c09383626794bc9c0302fc77f895d07e2100c16a8df11c5e3bd478184b91c01247e2d4859f0b2e169471f82c327711f461f8840312ba0b5477f80bf000e0fe417d891f0fa2570444f8f9d12020b0c48e8f550f3a1f5c70292712b7138160238394923b39ec1718f4892033c5c1718e62913f19c499347d1923e0fe420182fb07e2257416a82010fa2240444f80cb123930a678b8f9d276e) (ReplayFast.packedGroup 6 0x3df475290b7287a3d92354c65309a246c22a0c01126ce01fe03f84c91e0501fe781807f1e0e080410385410d7a1aa4015803300621bc40718901101d1aa635e854100fe3c1c406882511c21aa44128f0708ce095479a95c3009a01240258e6f1d3a3c7c02b81190116078c3af94a9246a30a47c648e180fe1504406846711c23cd402695d291c301fc2a086bd101a209412a8f0711c224043598fb491c33cf448f805b1cde0464470808a920318b4a4548e1ab8237c2412cf0704aa004402a807d00ee4ac441281111d52022c79e94af1cdd20362a0807f04aa3c1c201820107f2081c40688e10022015403b82fb0ee24ac40718111057a0b4c0458f17120237c2412c8251e89238640686bd0a8201fc78388e10d531aa47a2805b1c891aa620183f90ee21aa417d4e458c823912412ce77023256ec4124e4584aa3c1c20183f90ee256f417d48e1901a1af403f8255123e570447080571be238c608c808a9be31d74352940d1cd5203635e854100fe20346f8807d023223826f8c4671e6a012c024807d2b8637c46f64e25823239da6f8c11104aa080407082bd023250cc7314ded82323962406c07f0a82119c79a804b0092198430982551e0e20346f686b31d5e57249568eb49bdb0954adf875f23ea1f32614c8050c560af48ee491f81ce238635985a90b3e165c2d28e810d523ed2406c0110406207441091f5246a1d9423a808b011e01640e9880d1d123ca46f6480d9c92056c129474780b63baa378c25f1e3d150603f80811e0e1d1c470802b006600c4017880d0a8213fc100820701c60b4c78f84e70f0d150612a8f070402081c37880e305a63c7c748862d090e15047428f3118524a3c41648e18402081c48f88e102220372470c6bd123e238412a8f070402081c7ca92b10256038c73982bd05a6015c791808b0f2e201248fcf070ce2247c02580490022095415e80d71be248d44028ee69be337c410282030ebe1f74045808d0232074c77d863f0922153c8ef81c91cb2075472d4df1840e080c02e805b00ae3d0473982f70209247e0258049009a0954100820301c2044448f875f0116023c02e805b00b2074c7bc8ea11e463d04766861329aa3ca47b0491f84aa3c1c91a891f1d3a3c7c30a82530d1e0d2c3158f8c923f47d447087cd1d411d1e03f8747022216a42cf85970b4a04643598e81256200448ef474780fe1d1cae688e184aa525a42ec2bd01c51bc610082070de20374071812b101f0b4c85b47479e0e00ac01886b30e8d20362d482010b3e165c2d2820701e64ee23a3c201040e03cc79646f18402081c0798e628d5304ac8ef40f385a6038a03fc00700fe01d40798e6b04aa001c03f807501e63c1c42e86a90de21d1c01686b31c991d1e0038055017e0954045875d0d4a503417282550c8202fc9468fa08de3001c02a80bf1c8a3d247e1802d2bf103ce42e8f0701e61aa678784b30d523e62079c07f1e0e19c4003807300ea217402a80bf04aa03cc3788e3f1e823b34016808b0eba1a94a0692fb05c241347d446f184aa02fc003805510ba01fc03a80731e0e19c40798e2f0c7e0954a4940f39f3239147a48ed5005a1934407808b1f921d747d6904c80ff21740038055017e095478380f300fe3e647398e3f015e1aa49be875d0d4a1dbc9db8f4101ea0b841738fa10cb64ca2354c4a1098248e47bc407f800e015405f825500fe12d431f94930c7e12d412a8e25261237c203fc00700aa02fc12a8e451cf600b4259808b0eba1a9403f8ed500f23d2411cc64d103101fe7838e7b1c8a001c2598fd91f8619c405f805504aa00b4045875d24f603cc317885d004202040c8880d00fe3f2432d929904720b8437886a8847312cc02a8255005a022c3ae876f272503ce42e800700aa02fc12a8f0708060fe4101929b2bca3c3c045875f0eba48d493d891f08be3b8c17082fb04e60c0403c80f31e4e391473d8ed50472533416180af0e9617845cd819d092103ce22f80bf000e015412a95e501161d743b7927b253618fc2488f591cc638c475e80af01e606740d088e10e8d3d6605f800700aa095431f8f07298e5204ad6491f9f32247c4028f229e1f4a6c2598f9909823de4a6295cc9dc7095494d8ee29ddf398c9988f2c9dc7307c1868c329bd702fc12a8dea9d53132c9d64e6b9e921acc7a84df9899648e26f8d37d1c5d37ae09a89f090bb001c1fc8077080601f417d80bf0102095442e95c11e1d3246900872690bb0fe40038077080601f417d8f070ee319c432c86a28ec33d141718e7684ab3c1c12a885d1be21dc412f800700fa095442e877104be001c6488df100ea01e4201859f07f216941528f991daa39ec3b08ec506023f0c2b68fc905ce417a3b8c2a5052e3c9a3b0c67104aa0ffc2d28df10cb6324492882a5052e3e6473d8ed51e4e117c02e81190c5e097c0038e450042004401680af2532098c1af83611d521b340ea813f27120b8407a87710ee61d2c3ef87610bd63da40448f81094248e2648c2a51bd509563118df90482097c00380211dc6194412a895f8ce24aa212ac2551bea3bbc4af82a11edd257e12a8df91bea3bbc648895f09424e724afcdf904be001c12a8df51dde324403a807d12be0a847354eef8e223b8e771895f84aa37e412f8df5000e01e4648895f000e01cc1fc807908060bec05f95c10262))) (q (ReplayFast.packedGroup 6 0x1b842a3491f8852551a48ec0d92ad9246e0ca918a92331bec1d34917884e086a478c0af006a23c2480c197044923862ec9261100e1a548cd92c501ce089a46bd25f0e6121762c7859910b71b84aa44849835e11341d1483585fa0c04059952a90331704107480f818a083a406c4552775099602582d304c91e9631595d0871700cc30988350c7e184c96b8033103a206c8fa927b08ea15cc31d438987160f8c1c4476f8062185441a476380b650323b0c4d31e991d5e31782d104c11d2e8fa923527211d1e02890648c0f136c9b145a985224fa22aec06d028207a40e64471a6f24c34a2943f98cb21a7a137c5d70e8909561bd826e833701cc0e8402b80e6043a00bc0171bea066c015806b1c0900ae783819b08e200ac037806d00e2044412a87d10a8109562cf85a50aca0fe420182fb09420954783855d0f0e16a47ca87611da2154c61b45a980aa095478384ab098639cc71f8f411f3202bc40787a51f4100ae2508e09000e4ce40158787244215762ae8f95096e3de22aec4a509563df22a0cef5094a3bea238c19b04aa11c47048205040e38041fc82432b46235c77582e31cbd11c6201859f07f216941018071012a01bc036809305f6159461793dd0b51066e704819b2562001a0cdc4711c1209542cf85a500e201bc04b806b00da15940cd83f908060bec10189e5134e27344fa81970b5111c612a8471000e02fc1fc806f080601ac17d89e50a8201c4783891d0aba27b22d4cec105c6396a2aec85b0fa2130c3b0454188e2001c783880f000e01ac1fc806f08060bec05f8e0c88e3382495843ff8c4200fc9f0834b0ead01fe32680690d4a4a94136402b825e4ac200fc03f0c4249d200bcf07002e007c015807f2bce1504ae5419ba56202fa079c38319f900ae00f84a11e0e2c1403f401f802e3c1c03f82550806081410083f9040e007c2a080f30056119c79a84d128d20bec3b895c1123200a402a807b03364ac40718111057a0b4c3b1419b87f2100c17d95c1122e246c1ff80bf01161d7c3ae86a50ede11c49818e351cce3b040cd8719074633e2238c5a90b3e165c2d28e4d1ea23a04a588eda803f007c015c02b1df5007e00f801700fe095478384671e6a4ccc2ae847123be04443a38ef508ce081c10280290482080407182bd0e9511c623380171e6a11c402d80571ccd11c61fc8467002e3cd420182fb040e08142ae80290482181c00f807f1e0e4ccc32982550d4611c22aec01f00fe3c1c9998467002e3cd412a840307f2015403b82fb0aba097c238455d8ca64ca2238c81908e21ad47be8e2b006656ea238c201040e3cb47c4885d1e2d007e2388255002e00ac00380bf00aa3c1c03f8623010238fc016808b0eba1a9400f80751e824c0c9b58fa0803f02fc20183f91ce604d400f8fa106022122238c007010201dc6f5402b802e01fc12a8f0700ba00ac016802f01e611c405f95e51c4e390ca3e8e3903ce023c3ae927b2626395432886b5255a3932238c02b00623b9c12f8f0681e700c40198201040e150490480f31e3d00ae02e801700fe09547838201040e11c42ae802b0a824ac409580e302220af4169808b0eba49ec7778f171cde4cc47c4402b8aba11c400b82551e0e238412f880d1032017412a808b0402081c42e802a901b09541018075255e044440648e188060fe410182fd12022384a5f810a91c324049468819824a38923b1cef50e973c5c77345eb80424a8a238cf0700fe005c238801f800e007c311864f004219c430583ff0b4a17ac36686db04c657ea2f5c01f0c46193c010895e833702bc0cd447180ba095405f808b0ec61ee43ae927b0d4a1d7c003845f002e3c1c03f86230b52100c2cf83f90b2e169440c830111c2195403c928d0bc217ac3228e4d1d023b6ca6680af1dde1d2c131813f04f20cfc238837703b60f1240cc0bf000e01d440c49018c8a19347a848e1891257fcae094ce90331dac94686451ea1203e00f80210c4619c4327860b0d3e0ffc2d295ae8a83135c9d64017802201fc20183f90a8219542ae80172bd91b0641281e125ea1e72015c75f0eba48d493d848f0bc2191493a8f2c802f005c2ae86c1002200ac12a91df02223bec406d5f31e151b060088007009a579a2aec07f1bfa3c1a2a0c541002e3c1c03f862304aa4dac0088007009a3cf47a084a900563d446f386452932399a2a0c0170022001c026807f04aa3c1c133805b2bce37f46f395c10a821d74352930304da19347d045418022001c024802b011602340f18dec802f0044003807f1e0e1504354805b0ca6012c024804d0056005c00880191e0e188c12a8e510aba1b047488ea5024a022c78b875d057a1a9498193611d5d1b060268e5100b609549bd875f0eba47d43529303295a012c78386211bfa3cb22aece5100b609547838e9d1e3e3df40f1812526f61574a54875d1f123e3435286710c161b047c8864b103256f4737454180fe004491985408de3078c91745418a8201fc0088007009601240268255101a049438c86f0901b01fc008800700961504775804d00560954406880f03c6023c3af91f5246a23847ae94891e3523860088007009a012c01588e11e3e4f84ad948e184aa2094a3987131f1920f631094d4904b1884a2b480f8b4a004432980191e0e167c98d883d1d8a159c8ff480d8022001c0248e8c8de3) (q (ReplayFast.packedGroup 6 0x211ca6b86952add535e21c81ff2336211c113838101ce1eec1548300837f06fc0dc8028a9ab533403c82fa870310ec67c838104493d8638f8f60a99f01240258370a99b0c0417d94c78cb64c627f6cff91fde0a1c7f654c588aa47aaa54c011021119e605b8678a7270c6437994a892ff11349c9497d92fa25fc01441818dc2171c0c054aba98652ac1b553078882466c4239306a9870dac319836e9dcf0ccc77341818302467aa5fc043030d52de03981c6a967174c11b54b1a36e46b2a57c44723414b0e2e981c3046d404e22391c88e531e24394500da5860e9a800d00d20020a7480954038b4616542a2500fa806403c7f854a998720c7464d54998f0611629ebd43500824f5aa4bc5bb081e05641065493850e4302a44c06b00de0beaa31c1b32ab93d067a09462a903121ca4a804d05a951e6212825727c150ce2cd80d301751bce19694330de611146cf5475883a203a807c2a5051644e2397c289201d1bce19694330de611246cf46f3865a1cbc6cf4527883a46e219bc5270de61b6c19b472fa866111c221832b0e5d51c63878f28a61b1104986956ea8670cb4a198d9ea75f11049d7546f86660e8aa31cd0f06223192394c8450e5150ce1eb9432a8bb08cc03991a0a8af10940be80db042d510e05094350086085aa20c839108e396aa1dc2e5221d50d602080a086f3380c1518e1285d30de41745433865a109422d8d9ea84b010405152c38cbe4b0aa06c06b2591502e2208e5b03424c329dbc43d276d5016a02829b051e42baa02cfef05063fb2a01d40305220a3c7fc5403a1920a9c7f7472f987231645d48c8b086e4eda1abc35708110ba621b837d05d21cbaa00c14f03ed4fe619986fb07494fa603681cca5b3107496c43898f660e229f0c04105a94ebe15782fb23ae039c34a93af044d4f7618082fb0cb64f6e0379318a333466474053d7803603729e9c4a10ccd4f1e0379404a777010c1b853b78d323d749d7d1992add4e662998724a72f11448dd53938e02070c1d353918b7a13cc393538faaee47f413b80790ad14ce619992a905ea1c7c99c5389885e0ee422c537da6fa0f0c1dc8c58a6fb2b8c1db8aa2a6cf0cd40a0836aa69b104439253478e061cea99dc6e719f14ce619982f508961c8437f53338dc24cb60bd8370a64f3c0c428531fa6b215a298ac1b5092a15a2986d19904494c1e67c94ed0449091e1238f98a54b10d4952521baade486c11352fda3a2206297ac6fb03220e9a96cc83b0e9210942e08c2910321c9c949c3fd25254b0e03a9254a56316b48da52ad8e420acc20452a9884a096436f836ca54b20e442289f51e054a8e0d69398a53701ac0525293817a5472947c1a72a814a360fd943503e949c629092e2a4a717043935243840a0cd48dd51ff8b8210748ff820ca48319ac7c84fad82063eb2917c25702ee0dc2904c24906d54806076843d044d47fe8e891aca3f71b3c39251eba34202cc7ac51af8baa46a285ec16b02fa00a2832c43108662f3282fd59d046541360e682329fab17c49a34fd18cb63f2603c92549f870ff41f784031f013ed61fe83ef06d93eb608080289b0f059c0144bdd95c6361c0cb8bdc866f0cdc3664fa99f2a1a327d0c36d06de013c1304cd58d0a33527cec6f9271d3e6619a80289f2b18ac311871a9f231b7c38d4f8d864e0c846124f8985fa3dbc1804f85809a13a27b4d18f1ed208727c0d1c5217a10227bec433085e2f727bcc07709c93dbe03a93189ed3012406f4f65843a463c02492c69ec30cdc2044f5d81da089a796c4251e593d6611991a100e604227a8d2c31ea201dc2734f5180d64b0a7a4c04d090d3d1601181cc9e830c9c18a8c389e7b0cb46cf4f3589d24e5c26f4f3180de09da796c2d706a70d4c2044f298baa115439d4f2786be0b62791c83b1e3f104476d4f1b8d3a182a787c35305b937c62e38df09e1710bc3d54f038f96116277dd1ad1ddf053c36785489dd710cc1134ee7889a102271cc4271c713b8e0d082249db71a0cab44ed582f61522768c2af2329030e8df85c123a2030a37fc60b0dfe09d41d2481586ae0b72368c6d110291bfe37a86ff0c153b36213918e9d8b0a5ca664ec1923a555a75ec03b29513ad625194009d5f1904a21438b894e0e2a485c4dd121511c632684708de312fc3784ea980b63e12752c2012b413a8620895a69d3b016cadb4e91896656c2746c299298d3a2631094408b5312f42d44e85894e4c1a6f5c6e11bd53a0621f955292bf171c4af4e7b8a425602263c02f098d39de08a91fa9ce7109ca9a4e6f882a546a735c2912965093601d824c9ccf00dc9d74e63807a50ea72fc06127b50ab611e82ac9c0310647004e5b8876543240cc41d10311d8603887609cb300fca3a4e5580d2533a728c5b92ab1393625f931e9c9300f49f0455f8cb2157a722c1eb2acd390e03694e29c7f10a4a7c4e398b8e545271ac28d276d38ae22393169c4f108c10d42658c5e09923a3c6310e8d389602994249c1b136c9eb449d80fa1272704c4472b2538162d885050bb138062df95aa9beb48e43c382d49be3463c10e80b3240d37b60bf821e9bd70ccc0c095ea9bcf10442d987251072466c423822705ce55ba67cc4410e6130a620e85c10e9220ec106953123592c162dc8159083a08324fad19b108e08941bf8730901f16fc407495f8302) (ReplayFast.packedGroup 6 0x235c2ec5685862a0c8464e568382e607eab40c023002a037a821c4f5208559fe0a28186acfb0a0414b9010acf710d49305679a99e4aca05bc0b708114f961fe83331f113b9e29293e4948f080c77349af948e26ba1bcc37905420a947b548e391c6236418a8858acef42f48c75657881e083ab26d3650e354ffeb2b964d064e4ffab26d64d139959d62bf857b1369512e294944a96ab2d545a28315167d2d56190830b16a959ce2d885af1499412e16282c3209559c691c847f0e9a18c41b846258c4a18a41b652bd80a20dc21c6c43b257a0e32b37cb7f1b3203145204aeb95d62ba42bb8da295d715f42b78aeaacdb282c50d8309148132162be8c84acd726942be89dcacd30f640fd5667884e091c1b7836d048242f2b32c4112b69598e13f8562acc31d6c11153e5866a4f92b2fc62f29b5512e19a944aa38b0d7c8e25519823204747fb53ff939e0c6cb2b51399e5211549b282329b0f01246c351218e92380288bc4252a31444e316847e9e9318b47a450058086361c0534117875e1162089d005022e044c8214fdd83de07b4847411382263fda08bc11702363f7281cc07120370114052478b8f160892802d057207204847f0435b808a4a6a1a9c35b06a5400e38e833327fd4006802901b20060a1c14f9000a037401415382912001400e801829322254016802901b05060a6c800501ba2720a1480d5005a242445c14790048247048c821811f1fed048e09181251fb959761fe83ef06e5594619a8167029951be039807528dd59361908b9a860f593c18351c5a4720d842a44f99a38a3e6420450cd80e204e2647c2e705c64332616c7ed0bb10c1e616964d060e3062616cc8f185a0c74507564faca2593a5cfd65d173e0c541938b9cacbb27444eb830f13992e7e5e08311173d596e21996598bb21e2c1135657973e2ec418e89d69cab0a3472a4307860e0c2c4f556558b220532b29c3c3077227a2b27d64f13f60c6c4f2565186420c541938c12948f15f45234f4580363d12b27c309061e278ab26c311060e27fa90dc84723360abc225921aac97171c71f5649803a00440c655a1834208a236cc6d92b41591e21e8900ac8b0b6c0279536ac1f05e40fd5253883a1d2441d881924a602f4b0756439d02473476d5641a39a1c9aad5c5c12b5646fa181c3030d150ea60d98273075158fe96f94ef042d30360ba821e97bb30345ee4e7b8b8e39ea360c0330d8158f6046879724e9066e2e3821c820b04140cd54b7820a52daad6d5ad18b2312c1d88c64ac77036c0b88216a953004ca545639802600440835637ab4e4fa2b1ac04501410416011801d020958ce14190b6ac63139428e46c98d920cf2b17c2771e6201e40f8562d83fa07fc592552d8dc254b2b15d441237d58a60d0900cac4f20e48df478f8f1e08a282fc5d320bd57a60ca95e8ab9b108422295ccac4b39446eb4ded8b8e10a406d8decac470a1c819473588761cd27aec43f1eb958862e99300ac3f112cae9503da07a4b7c858561d8a3642da1a7c40d069d586e0d781f4ac3310443935617887211046c555b9a3a64daa66ac68319a930366068b00a37356e48dc56158c5e1a2ab09c6f92601584637d873aac1f19f416c560d8e064c02ad7c41d2b5d582e8e787c6ac131b2c294833ca64f10d4993560789a6028ab02c5450a8e1b74241560390a21ccab00d19b108e486aaffc6d50b72056c8ed55fd882e3b6aafdd5b723a23942428c41d10a157e61df94991cdd214642588511e074afc781553d888e54f2afbcddf0d323492afac199201957c619c83a6abdf1bac40153b388be4eca160c2c10f754d1e2279346abdb194c30555eb87da0e9a961c44d25854ece03493b31ca957a621c87b123360e1411495bd84ce039c17d52bf883a56f233cc40905e30bc433c500d88761bac95f8e5a9093565c0d7900d1091579e31795d4abcb09cc17d55e1855e470c16b804b2bb718a413155d5808a098aae9d19b108e4c1c1fe921aab9b0abc8e7884b0f1a486aae5c701036e570e9ab8e110ad1570631482d8ab7f1ab439355bd8e9220ec8dc8349235956ee36e86d91e353dbe32a8f6eab730d2c8d655b7882a16ec0b0820cab6717040b0955eab6310bc22c51cf883a17043a4883b239d486e220921aab5f51d48e88eda9dc710e477151cf9032473c393542d80a650b2ad6d5ad1a720ef46b455ad87660edc6a255ab90861d6473755a7802a007405055a18dba182a394c5c1083a1ca440c557789a61592a49d49321ad55a623584650a85559e025804906d53c6e34d8f1aaabb196c34f55598022061aaabc36f009e0db2aa9c30105fa01d4957554f8036004406f5549888208924fac44113e9551e2208226aa870f5c3a2553188a254c2a9ac4271f1954c6a2181032a5701b41175525a3424bcc0fd550da9da01141b54f8d82e652acab646f38de60f5c7c647c389f21f0c2c5537da6fa35a457683bb18c94e4e20f92a69f1b4e4c379c6f31f194e4ea868427254e4e4aa86c6f32a19547e3118eb923615476314862506e1543666e80c3171d3e367c6950d198530360cc81951819546e34a80e705fd5456315868caa1b0c74632425b82fa096c1b854ff80f20bfa993d3270e650916122824305f953e6ab784412a3d53b61b594c304c11cd63758734a9c70ccc36f86db0dfd4c863909320a9af))))) (q (q (q (ReplayFast.packedGroup 6 0x167438e810d07f608dc7388e790d6a3a0a738c71d021a16741fd84010b460b8c7388fc50ca20eb42b68ec89ce30b8c2ce85a3178e30cc5608289032e1ad47b38d231f5e1c442b64761895a3eda079c5ef094210141f980f3015204bc77e8761094e3bdc71287d105b51d862f7813d00d601bc03680f3094202a40978efd080a00841f987611dae537416d87d1094a3b2a3b0ceed1dfa0fec20282fb0e421c7c2ce84010b4609043b08e7d0c52182c328864f075a15b474396d91d051d861fd840505f60fec2ce82370e421c7c20085a304823c14314860b0ca2193c1d6856d1dbe3c32079c3fb027a01ac036806f004217bc39084050e3e100412087611cea3d0c7678e711f3618a430582fb0ca20b8c1d680f31f5539c609e806d0bde3b3c0378f4307f6100473883af05220dec1d18c548ec312c43b04e718bde12842ca85a32da65b74a4680ab1cfd1d8609e83fb00d61674036806f0bde10142d182fb0ec23c14328864f0aaf15b41ec83fb08020eb42ce82370aae3b0c7638e5d05c60a2461945578aae39a47368e711d0d155e9d98f3b1eb63d4c2ab837f05ce34029d9cedf1ee23f5c738c2890aae315a3b0c3fb080a04f4035806f05f6024c01087210e3e0904305825923920c1a09ec5ef094204f423285f70bfe5b4c3368f9b094a3e0a09ec4a1008a029420285a7027a1d8471ecf4d025a02ea09ec0450942029c0e980a50bde10141f983fb0802168c1208029027a1d847a6812d04ba0cfc802814d03da06a4a8694cd05b658bc3e88e3c847708ec9d94e3d9c7a3d0c7208e751ef63a8c11d806108ba5bc271ec4a51c7a39c479f8e9f1ebe00d4057823b05c60a249d947618942011405385ef0b2a168c358942d10b65232358c6b1096e12947cb46b19ef612ac7bf45ef89425b9c358804500e2029c81c8467080a169c12085ef0ec204b405d802904ba40649de425d880a0fcc12e82630c5e0b6a2f7c5ef1dee5bd4b6686590d7a3edab73c5ef2dde13247c18df9adde5b9a358c5ef1c0e5b3432c8e1b2dde384c3588df91c1d17be25e96f484e308ec35f83830bde1ea413856f5adde3c12b79c23b067e029c0e9845d080a169c096812f1cfa391c05d80610052401409e8eab2de314c447856ef848218a4af6551985d633f2985c7210e3e119ca8c527f8aa249fa3edc72126161acc3458fcc86d301743ed426586d20992b76c71f0e3a197c1d08704a91f013ca4756eb8e421ae43458e16add3130c707548b9e96016c7e293030f4e1d949b88e470fc618d4a4592a11f355b9eb6686591f8a37e435a8faeabdb1c8438f84672bd95b967eb86ab22190486016812101155b8e390871d07f152462609490adb30e0c2ab96d8adc35b8470384b31ef55b8625284bf1c155b7e0308eaeadbb12c47b156db897a130c7bf56d985ca34027dbc6b31f6d5b5e37e8562adab12c477e56d3896212f47bd56cd8e421c7c12084650c6a182a9f6c4670e421c7c12096cd0c1618e432c93ed2da31acc7c556cf8d663f32b66c62f0c665b3432086b91e9d5b3635c93e31f9d5b2e31f86411e8539867768e351cc15b2630986111f1d1a9e32682811cbe1a9c00f56c7858a49d29bfc06326fd406e037901aad8b14143418c90a15f184c25392d68ddf108c10b46498aa2192437742939fda0a7c14990ae92df010c4b756c38d324982b5fc51101da5afab60c41b0d0a3242b5fc5b32cb15af621091cead771f1c0c7c7491076063c8d6563d8b9e111c1195473858a0a5cb1e4471850611c28ddc42523764ab4351482f80da010c41747978f2e51cab5cc32d14194dc6016828b26e13a660188e98ad6f07742a98584a53f193494f56b5807e51caa02d405216243041428ff0ad6720ec7105687ad0e556ab58c5c30a85497e2ec925f19f15abe211819aad5b5ab4803901d05064052b56d6ad05360a3c88c56ada2460a1489d56ab8a16144452156a980de4952b53c49d2d4b1c049ac45898a5e1622aacc01d2ab1417e223905ead47170c8cf4f0f884a0ff478755a98026004404e960ea6db56a4345872126d94c8e293932304495a867379323120157d619895f4ad3f11442ea93ef0466069c7d6569d8ca6125ab4dc66909bd5a662da89c68f830aac3e08e80ad2f01d49264229888208a2a51c27904ee17c4a5153f9879a4fe2ac0c5c72b011dbe14f876ea43b52f490e4e9180623a42ad0c4392b414a3e0b4928e9bd7109c6f5559f882a567a2afc07b0abd521e20180170cfa0fc416d530980d24c22470c44111c120d601f9486848b091441a554d88225532a9cc4292a71315e0c88c56a4cb01cc932477b88ba1dea6f3c43f1bcd32462d98c90ad2b109c85e824706e55a4e23d8ee70051534621d8cf6a267103c899543994c615dc59c48bd887e22f2a03c6e12ad250e4a0394d10a915a4621a8431085e3412a25d1a706d54d3e0db934e97b32f6472d8be892cf512c4b3856f12c94cce1ec933281c7006c00880e2a89715d42bd899484f7090c13d5133a932083a80cc16728951cbe397913305164062397c2a10e5d5a3e3188486ad1b47442c5568b88662402b3ac749103202f421282db07fa30a2940c43325011e2e3c585d8aa33198430549afacea26ba8a2d2130ac53f86a8c8fe1024a415a33dc29f050a451215cc2b90cf55a262d085930a8d5a1e616884e91af) (ReplayFast.packedGroup 6 0x1224390871f0b3a168c0d285631d6e154447b8c6d0aaf5a6c30541a58aae154c0d28e8b0c9a484c74b4557a8061224390871f0b3a168c2ab856524263a5c2f5929f1d561f8c4108e6a8bd71c8438f86510c1623cc384852f1d65155e47b8c6d0c16194426f41a58e3e1c742a785531d16484c74b8069091e4ed43f1837710421c1473586511d55024607980910bd618fc0d2949d1dee1ed48f0881b24f64de474585571d6e484c9508e968aaf18fc93f41a58bd618fc0488557091203cc38f85950e3a168c12085432d921d4c7c786671036207c352927b0f724de476586d10a663a7c0d284e51c0e1b4c1cf863b067e0d7c7c9854f0ae63d7c42983c50be24bfa368cf8f0b4616542a180f307e6100463584e5008a069474f877d0da23d7a3bec40507f6378ca10812d1cc11d4e2f580910716168c2ca85430c7e03cc3a9852f0a62387c75981a50f6a3b8440d927b26f11d4e2f5809101e618fc9158e848da30dbc1a48c468123155c24480f30e3e024427286d11f06384c02e877d0c665274a018eab0dca1bc40f1853106c207dc3a98f6b1f960a3c9098f4a8efb155c3688f830122384c01980f31f8e14bc72687cf0faa1f6493d92250ece0e7cb5b8fcb1dae484c7a58e9d0e1e3daa368c0910da20a9470346d18aae024438f83790da218cca4e836128061b92368c5570122122427280f30e3e16542d185430da218bc1528e1f0a5e0a344b28dff2ba21acc70d46d181221ae435fc2a51c2d02462ab8091293a02ac78286d10d7e0a8c74d46d18aae02440558ec91e091afe0798557012202ac782863f0f9a1f3c93d86bf0e0e49fc7bb46bf8aae0a8c782425d83ca15448f187528123155c0488f04834b01b402283f30b2a07a4b1a80e5025e0872048c5a30b2a150c02280f3080a0fec31f96c901223e3c0d293791dc209746f1828d1ead0976048825c834b03cc3ee91f51cc63acc0d2825d85463dca0d2d52906be1b44317823729dd02460d2809104ba1c3c079863f051a3cec79f852f1cf909760d2825d0c933bb41488ef084bb09741468ec284bb0114079840507f61c74a10812d025e0bec086828d1c6e39a47ec8f5281230694b6485a30b2a150c079864904ba14bc2998f931d963a7c04881ed291d09760d286490b3a12242d185630b2a150c022855701e61c6c40085511b761afc765825d28411afe2a880f30d7e1fcc3f891f524f615ac00093128d7f167424485a30ac61afc3be4801851a3d6a3bec04501e636ec76e85848d7f0154035806d1cba3abc76146498b3a12242d185630c7e16542a1855701e6154c9bc87e1244a2004324852f1b76160475885d7012a146a324cf931e7e1afc1c18648834b18fc2d185950a86155c079806f034a1df49bc87e110023ac429785331f263a7c35f864906ee0dfc9ed8f5f0be254a2758c5530b3a12242d18563008a03cca118dbb1dba1c6a3bec59d0912168c2ca85432d9206942b1806f008a03cc20283fb0efa378c7728ecb0aa214bc6dd8eb11dbb074c12e80a09d631544914875284bb011438e8513025e1d141eb825c9bc701bca108393025a5334798477d8b4616542a181a50aae1c6a0d2c63f01e64cfc90981a526f2378a0d2c65f27b60ddc2d184890b3a484c2b2933f0dce13fc079871d0fba1f848fa877d244a3ac40338ec90a5e15ac00281a49d930a8c7af4eb1a4264cfc6f1c2a31d8d06962a98de30b0206942d9925e9cfb077ca1148e786ee153c2ae4853a4f61c8438f88e70c16197c9508f3e8da731ac36a8c408da301141af81ef2b4e062a358c3a5051e49da048cf3f01223d7a2f7c7210e3a5572048c06901210d6e096835a8bd73c142abc6290aae1ac42f7866904821c7c39086290c1600942f585950032576ca03871d0d3e01747588ec91dba191422f80f31cfa1a5c247898710a61f7436986d09dbb3e2c7e68ed38a5e1a0c4bb4ec98e1a1c4c7ed4eb1891216742d186e70aa2158c4c54e839fa6527475848658d06219273ec71d1306266c3418f870a6214bc756949d1f9d1ac63588e7d0c52208c079840507f61c749ce82fd1cfe3a0c1958a109d071c7434c832b149139fe6378699185d39f631488231e1939e634c8db88d6303cc2ab81111dee00cc3b5939d1dd9155e31485ef0aae1ac470b4557808a1374a6e95db046e0d6c05480a500da16742448629104610141fd85a30e1a4e741828556846f10141f982368d63381c30c86b11cf21c347114e799c3e381c314848901e61c8438f859d0b2a168c12086e70a86158c29785511b762654738c6690c151ac670380f3293a37bc38b87091c06388c2a894de8bdf1c8434540f381e617bc77e84b31bed04f609e8e0b098a3e5a09ec4b30956383a079c5ef008a03ccaed942d027a5b4c7cd4237825e0b6a09ec5ef01e650b402295db027a129c782413dada63e0a079c5ef01e61ac409e806f01e639f473c806b046e39c273cc4ab1e8d39c62558e78846f12842f7813d01e65b3411b80a907f61014035806f05f60b8c7388a1518660c9c1448d0907aa3d9a73ec5ef027a03ccb66823707f61014035806f05f63e5c73a8f4305c639c608e8a14846f0fec202806b00de0bec036871d0126043411b8f970ec31ad47d1423787f6101417d871d021a1d8411b8ed30d6a3b7211bc3fb080a0bec38e810d046e3d1c35a8f52846f)) (q (ReplayFast.packedGroup 6 0x10d422c488f9c8e13fc232846709be39a444786050bee1a2c10480270032384c0c3841d08ca25f43c488451db625dc441815918e641a24bec819017a25f45828e5d110525f672e8976911f107430285f7004e008400c8465004a223c345897d1c5a3b6c34188430eb21c6429381e5229939a627f846508ce138404f82090c0a17dc00c80250d1603744b98e5d9c5a3972438c8710de624d272ec4651cba398627990e69cbb119481f488d9cc226542be85111cba2232730c56f0aee22242888e5d813e21ba727c41d0e9220ec9c888189c8f14144b94e378e9220ec77d85269c5b13c42778d6e9c53474471045358e9220ec29385352359384e232846b0b86384c2a286cf029e47fa709c46508d65ac26fcc71d0b9a47026b7d2fd1c4131ce297853123fd31ae0208f8498a7186ca394c478506534a621c6710cea0c02610c6551f6125960ad8157166d24466238b2d02b22a4a474c06f26a1214e02c885291a71a9493d93df2701214e01881db0536023240fc5351c920d248fb481383da4fa23f8c41b0d0a16cc39347db884637c23eac4f111a51f3e3e790930aaa43da3e7c5530aa242723d5c6b120d214bc83a46b18a6614c487546578a0a36b229ec53d21f212c4877453d898612ac878437985320a5486b4369852a45520d2c62b08fe14f429c936d0bb61452079c03f08e902460d28f01012250b407986e1292903ce04880f30c6a54a42ca85a30a8e5252079c09101e6525211bc65f0e3503ce04896cd0d62197c32b823709ae1364079837906d2522c7094369812208dc26c84d706f25b34358865f0cae132c31c863501e61eac3ed881b0d4a0da47a189111f450da604896cd0c7203cc1b447ab8f9e382a358c091046e135c3584761883a1eac7104753899e4ef21b0cfa30aa23f5a0d2c6bd034a024411b84db1e0908de91c8090834b069404896cd0d7a37e47cd864f0ec1069624484ff01225b34a16863508ca1c8438f85950b4608dc32a92990ea6139ca4687d506f20d840d247d58d7a1aec7e08fc504be30847234753812208dcb6686550d7a384a11bc0912d9a18d411b96eb0d6a384c3278e1a846f1aec07981250d7a1ad43ea8fcd1ea608dc12f8753005a1daa3eac0912d9a18e4079871d0c9e3f047a5825f1c8e00b497883f88f9f37fc70d828d25ed1d4e97b8e4e8da336d46dc8d6f28162fb2358d24b285908de1458f52834b54a42a34091812208dcb7781a50d761b4211bc2370ea63c2211bcf050d6e06960488f01034a19f43ea86b1046e3e6c70986af0fe108de31496ef1c161374a6e8823046e1f3c7d146b18faa3c0404888131f361c6404886b10cd202440d287210e3a1abc34f8fa28d6303cc92c86519ec60fec20086510caa3eac3588f4290275bbc3ea8f04900301b4a1b47f189a646f478647d59e021ae40d247cf808a1a54079840507f6406c94d8f431cea0c141758d148efb0b943b141a581220694368c7531f3d069607987210e3e090423396ef034a3e0c7e0825f0c5e391c985860b00723d2c31c86591f8a0b941fc8e13008a01c426990392de6098a1fcc28b023e016ca3541a58e421c741fc81a48d7f4f9c2b541a5848206942ab930b0c5e485426986be8aaf0a3477641a5ada203cc12081a52d9e18bc98593ec834b20748fa80f30d663f3412f8e4f00721f342b58e8281231f54390871d0da257743688557012213bc27887531f82069438440918122122407984df1b591c26390840507f61c7434f810d0cb60bea0d2c1a50122122492b870900961f3c152877d1bfd1f3e14681a48efb01ac09483968e130a3471b46d18d6a3c32356c1292869155e39085571f0618a4356868b1f0d1ab62ab8f8301223dfc390871d0d5a57747c5455781221af47bf425d9cf234520d2cef701e61c8438f82410aae1b4431481a509de200463341a58da218a42ab81a5029e024407982410efa500c38f86e50e121c5c19f8fbd1ece14c412e477d829e1c8438f85950b46152c7dd87f10d062002368c557034a053c04885950b461b44319854b0efa1adc7dd85350d0631ca3becfaf1f8e13bc29a8c728da3155c30c81a5007a024422f80f30e421c7c38e82410da23ebc27788ed11d231dc239867f0c161f3c35686390d4a3f1440992990cae3d2c7e586e926391b4635c855781221c842ab96151f65155e0d2814f0122122407987210e3e0904a0186d10c6614c463588f30aad1b460d2814f2806024424480f30da2198c26f853118d51b460d2814f2806024424480f30da2207c29a8c6b09be1df43a9c7212c291b460a783f30b2a02f4278821f18e62ccc29a816102b23f1c6218a9b07b21b420d2c5950b460694a4e85430ea5207e7e7825f1ca520064768e708fe314bc63547538ea61f560488f008ea70694a4e872118e213bc3a986290d161df631480f30e421c7c1208fcf2bae182c32a864f1e9e4bdc7e6475389e213bc3ea87530efa391c6f4805d1d6a42ba3a9c82f0ea51f56048848909bd1d4e3be8e2d00ce1d4a3bec25f1e111d4e7428e468da33dcc47687210e3e0fec20082410c52182c32a8651074a3d5c7ed837d18a50696048848901e63a9c3688c672806069463984e10a5e02ac75946d189de13c4756825f1c5117ae35c8eac834b3a6c048848901e60fcc200824128060694319862929863acc26f86d2834b) (q (ReplayFast.packedGroup 6 0x111417d83ef254d23de048840507e60b5a234c6050bfe11a434f48f388461c6495348eb8846116a234c469116315b44c74865813e14522b6c8eb0ada11542ea81270c0a17fc013802110ca22c43518f290df64132458c56d110f03fc9f74883ad164674ada456d8ada1cfc09388eb1106104420b892891075b14441456d824e1cfc01380210ada009c01083cd10be23ac0e4456d838e221c233846b0ba21be42b648879196221c479919d116123ce4a987ed127d22c693388b1086624ea458d2671202250a432c8ed10ca22c2476c51110d12196196841110ca3242471c535112d237e20896c4919f14d445048b38a0a5aaa458c73f12a5220e4bd8577110522be89088088a97163c2a5436985320da2456c43d2d4122a6048942e914f1b8476a48a5804e006421488a48cf30cf433c48a581b2592c0c582169147146c87d489b8a3643f2446ce21239a55ba438c297213d21be22a959290db3b6c34188410fd613e242fc333089e246242cc4a91ff1215688e828b2015202e04f81fa8f071e0c10647ed88224e222a0c5110bb1049e09389530a821826234898e8a831cfc2d98e2f0a82105c30485350fda1764404883b1db622a23f6c46708ca13fc270809f0a2221523bac535116918262fb8541067e0f6c233860908ca11acac086e50eea23f44cd86d50ade43744cf83b3269e25223bac54108d61194ac0841710161dd436a96c512ed1dd62a0846b08ca56042d984170e4a210c3f687751c12232a405c4410b66202c3ba88071012466c423883b044a33e472885551329202e22084671016466c423822519f206443738568901720e472889868a83384c4b1812712a614d41ed854108d224d443888b28a83391c29a880b115a119423384df0c0a17dc23595810d161c4c2a0480b8a6a202c1ed84690bfe17dc010801910be146c04f92a72d06495442c485f9146226cab5831311412166131940511bd202e211841f1145049e093841108d2202c49a96c5125d202e42c84110a6a202c44d83bd2b621164ada88a5086a225c8d788b490b31044093880b10b216cc745846508d6560419488f31ca247bc3ba485988d224d447d83bd2b621164ada8945086a233c8d789a09017049c234846508d61f1c41d853d101624d4ac08e51132d202e29e87c90fda1f1c41d8e8b08d616cc9a686cf25c61dd64b3846708ca176427f877509c1049e745853508d2119409388b3116216cc40587c710764d34367856f1daa22ba405c1270a6a226c208885f076e56c2093c3d91d16009c010846b12be05cc438886d0d9e39cc19981f5024e07423bac88d12cd049e74583d908d6257c438886d0d9e39cc45380810032561c2fb8261123a05cc1fa85b3084e55b48c780bd0b1e4684073886f0822202c40887750f96217cad883b711da2164283812690df11942ec87ab10de141c4bb48a782e659a2438c33f08d2384c4b48ea710e121b674584110b664d3442287cb10be56c41db88f70ade23ca42fc3d90a6a2504436885f0652226a42fc333067e115c23480190402109c0b98e7306d653b4b0d86cf0122247417a8871173e238c6f3832710bd21b619985351c2617fc2fb8021003221b4453896d0402109c0b9871d1d5650bc1b5486d882214d4234886d013e5a0c45996c5115121b622b853510da226c193885490db0ccc2ff85f700420064100842702e653b41b58091285e0bd4755886d12493aae22793f892833a2c29a846908ca11ac4a288a5128656042b789409d4f027cb414e8b91d6115c23487449d07141c2ec4e718b96158a486c6830d0a243271bc5cb0ac938be70989629c5b111ca524e29888a4a1a709ce290962384c25085ff0bee119433690e49c531194709846721c1384e2528e289bf3186cb634c73858a007a4c5c4512b2525ce2c7918e91d71744475478b88721e2a2a0c46521c643ec76990fe8a7b14d445644f588a24682234c53508d21714456446988d214d429e84f50a8237e44c586050bfe119c23285df09be1a7c2e5870d18e625cc35a910e98e718142ff869f08ce1ad487a498b88ce119487785df09be172c386910112e715444c545978e2655a22a0c53d12c511a64b985350a7a13d430285f70d161a0c784846889eb18142fb801908ca00941008ef5114e150428980dd11521a2c71784f51e0d15062cf85970bbd14f6233846518e6384c2a0853c9c27119c77e84a71c263c1229ec46908ce384c29e446988d211ac2ed85dd0b5531ce716846708ca31ca29ac53508ce11947098e3721c212c48724e378a6a129429a8e2988ce384c25e90f09c2712842ff85f70cd931ce25590e092b738a4293488fad1a3802444c23d047e0fa2439c43d2d7d21b6439831512b514d629a898f1c260824013801912c621b423384650a26138404f818709be39c44478c73111241b40f2871921a921b67388c731c2625dcad7886c9c2714d4709898e91d7119c23588ea8a6b14d47388e3710121d2441d881909ea388271bc88f0b82176229ac88f0b8217647388465101214d471b89769ce3223c71685c108ca39c471b88090bb2263a738ce71111e38b474189969ce3223c2e08e711d0b176440487491076149c29991ac9d0739a44bb4e71911e38b44c74e69883a5b12716ce2d08ca176c2ee8ef71dea470272ec759029e149a716c46521c5223e447896292fb) (ReplayFast.packedGroup 6 0x16742ca871d08020e9c3a285df121e0fec1f9845b01220e7c4a18ee8873f168c2ce856708020fec1d38ec71e763ddc1cf83830aaa04b46b3832d1461250e1a38f10869302444a18f1d1e660d247494943a5060d1c1a58e9a921f19549ed455781223cdc1a28eb6873f10141fd82fb1eee39b479d855505c6243a090ce6725220482082c96f020a132438a896d0e1e25ec082855712d220843b289432dc60e7a4a1c091080a0fec38e82fd185e39fc7768f2f063217e602d8e98820b1c6408296e3128504162fc8105130e5b4c3e884b113071ae47cf410592f617e4b658557012216741fd85a30e2a1c3c4b6856312d2207440d92350d4a49ec4c18e231eb63cdc7d58e351caa4c747aa93791d0e0b841bb8e571dca04b48f581049307168c2ce85630aae260c2d1859d0ac602444b4881d103648d435293851e4a3d0c7aa8e3525f6390473a8ecf025e010403581ed0145260e4c193851c150e7e0488ee91e2a3bf430a839f260a57224bdc5f912f6260c38792151bee13242ce85a30ac631b477e805d01220e2c2a885531e6e3e4c7728e8d24a2395c2f8933c930f12c4705498381220a641528dfa92f71c3c04888e912f63ba478a8e8f1dee0a6431e91e092fb09d434f497b803223a40378243080a169c1fd84010b46011ca138de31c7a423a4bbc0911dda3ce4774496f8e323c124b6c0910c2a18447994969a96a199c31e8f5a92cf1324b7449658aa236d24a4c7150a8d250e78686b31e0924e62ca85a327811c260488dfb058a385a2fcc7190bf21c2449c8faf0d763f0249cc7090d7a24e2486c091128624347954943858a0b0c72549398d723eca384c6370e4218b43464637812210141f982d50f0e23f22fcc7191e0a18dc04886bd216e0a647db8f7f0bf2383c3848925857a1a42384c091216e00fc39088050f3a1a2c3eb862b1c9a3eea2fcc9210e421c242fc868a9243024420283f31c391c2649087090032010420085a3025202cc7ee80a2924301ac384491181223ba231bc7190c6e3e0cb6d8f8301223c8414c8f87058a10141f982d7183518de38c86370d721aec7d7463781223ecc7958fc1053212e438a80191f820244390871f0c6e3f3c48886390c82182c1218f4e92230244795803f0d7d24361638e3291ef386c3578e1691c7024420283f305ae168c2ce85631c360d8447184b3199523b66ee86991a45238e0488f2f058a3f32467c12f2849232e021806d03d2028a45ec3bf110522d600c844b055e0ccc17a9243040e521cab3802928de5792452c3fd07de0daa451c01901aa4e9a450d0911fe20754833489d803225bc014889b819e061244bc9651221225644a8897190615dc64048978afa15cc6434895953e2a8c2b78aa08d832bac3604869803218bcae84741802a4bb232bc50b0cad1b066d28da90ae62bb2304cce30afa2ad2302c6051ff20a2c8644605854a0a347f745ff879651422fbc0ff2b2d15b607f845109f914f620683bf08b111a62289504824f174c27a40198c1215b42eb80190e890096207897c80430a6c3604019824e11a401287410bfe006446a8021113a14f2010c1270bfe008430285f701b21a2c1ed942a8bff049c01084210c0a17dc43480d90d1650a42ff4869912e0094465896d10d21d0c4c780250e8217644038847112a226c7408992912b25b44348743131e1d042ec88090e92201c8cd812711c22254933959f1292465c49c489b908e249449088bc912f25b44348743131e00943a085d9100e211c09388b5112e3a0447088a090d31d0c2d9898e8eeb1a2c16c45ff824e008430285f701b223ac45286ef0d163c9a29ec8e30eea233c8cc9546804b14f430285f70d16111c09380210842116c2fb80d90dde54a416c402180421d0c4c7856d004a1d0c476898e804b1d0c30285f70bfe1a2c01288a28bff17fc490874308d2226a2ffc127088e108430285f70d1614f447b88ea804b1a0c4c1402188d2049c0128021020e4b143a1898f11da146c434905688d7110c235427b87924922013c43f2d85006609384690bfe006422282af12863e2200cc02700420064012827a91ab11148eb489d88d2323c467468f81b20b5229ac1950f15049e29a8743131e049c44e868f0b2f13fcb60446b879251b2233c3d72725119623291230542401a232c295052e4072093c7430d1e1454232846b0846049c34780270042006401289670dde062c1eb939312d2116a232c4232a4e24343a1846b024e1a3c23485ff0bee119c01380210032119428d859709ca04bc37782612632062c17f83d711b223522cbc6050bee1a3423485ff0042006426e944526320bfc46a87192d5911ae34785970b8e47b4097846508d625dc2a187132b9d165e2e385970042049c00c80a10d1e1d0c23384652c61236694a829529251f0621f87c091ab235418688d892ef1a3c3a18514925f108c9e5468f8c0a17dc347892f12db1d0c723898e92d3111c08749678032009409580de92c720244afc83b0fe123f620288fc92431a64490486991962484076886892a759f485b494581220b5247bc447040617dc00c88f7055e0b5c7968262917b55bc45e873292870f3c9cf49418876498227ac0ff09e924feb20956e927702f409b493589e213bc822492f921a43ea458c0e7017a04d23a0c741116124a6871904321f523f604882d691f7)))) (q (q (ReplayFast.packedGroup 6 0x6401442538c82016c30a829b0062094c9c082c9011a0ed4a0c94b48593185497542538c82185414d938a849f48842fd84ec846f04b494d41a580e2479209ec04f286104167df94ac81e7011c240400180320004079824f034a090c09e8663020a1c8438f859d0b46094c38d865f24265a9c3058565059218b41a482371ee21aac7b643498e3a474a129c2430b3a168c31887072616158c12982c981223d8c14e8f2484a708dc4b28f76846f0a7411b8db48003069490a800080ab00c402c808c80030064079824f034a090c09e8663020a024439085a70e3e16742ca85a300024ee431f823704a60cfc164865f0c16205c306834925ae014440d927b26f218ec2488ebf1bf60154031827f074205040f48e651f5a4832164c5a30b4e02442ce8595277208dc78e871f0e3618c48d386e51d2614b40f293fd0b09094e0d280010b46169c048859d0b2a4ee411b8105027a03cc127866307e6100412986e70ac63534a25871a84a700640d280010b46169c048859d0b2a4ee411b813d049e090c390871f1e6e197c305860d091508de048854f0aa2154c79b96ed1d7d000608280f3049e02441f984010002469c1b58c41003204f430a8105034a093c38f8721048603cc00086310c16469c32f823704a6154424542539ec60d1475142378aae3dda000c019027a04140d280f30486198c390871f000218b411b860a8003041409e8615034a093c33182c91eda3e7c7e7863f25ae0d1c40e881b246a49ec38d825326f2000476c84910a9e5bb2164c09108020fcc082836d027a18540d280f3049e0b241cf83490c7e4b5c028881d1036208491a927b0eca09449bc8ef10032090c1a38e911ca63b8470f8079028207a4014889b01450b26048840107e604141b6824f188103ce127813d020a0b24488861501e63d7c7bd829d0c7e4b5c40e881b104248d493d876524d64de47488e9f1d9620bc70340f39de2185414e94d306c217ac1c58fa70b5200fc30a871f23ea48d40798e59003e094c296833f0dca18ac3438f9e8bd7185438f8e0b1c3e3a2496b833f103a47d491a80f31cb2007c29686e50c561a2470b436186c23bf22d4c81d2b921c1c7d54361853a50f4a6986150e3e18fc74492d7067e207440d91f524f603cc9bc852d06c23acc372862b0bd50d8675d82dd828207a4021874a859348540d2424f834a04f4127813d034a132425884c3242a382c7cb87d11305093e90a96d2834b04f40828091080a101c1f984010c92093c2d489670c7a19441b084c91bf6387c25e8e070c62469c0d2933d06d637bc70b8de905ba0d141648c148ca31324701463d899237fa1b0c09108020fcc367836d0c920fec2648dfb068e12c41b08e0b26ca0e8c6f9837b187918068e68cf88b5325dc09e44718f960f1e1d895b084ab53f42b2424f827a041438e824f122218543008255105e1c1c2d48f5b1e763a5c31e926b03ca47843cd9235078e3cfc912881d08ae011c31886670e8a121425885d70a5a3d0c23885828b533bc412a882f1222180474786410c2a49ac0f2834523c21e6c91a87b9103a0f14a5a837d098612c43838fab1f7a3e4c3e896e32dc9095677689110c023bc475d86150b3a168c1bd8065071e16a412a87a3096248d493587070ace3bdc8d393bd1d4511c62a794e6849f04f408280910b4e16742ca85a312da093c78e8f19052211c41a4882f1d7e0dec03285a904aa3c8426184b1216e4ee4b7187d11e5e1aac795447181223c7478c829108e23afc0ef837b0f4111c60488f3308020fcc1b686630b4e16742ca85a3105e151c74985331a9612c438d93652771093e082813d0cc611c441783490ca21c6c9b2824f1eae14cc74b46518b2a168c200882f0a8e0d2404883f306da198c6a5964d0ca1093e09e8641020a11c4300896d0ca252d440e881b246a1a94129824f00020c341364651ada6011c1d581e9127111c6082813d08e201c433193950e3511c608284710279180614e82871e7511c6b6a8efd1de23bb42388eba873f3e9c1a38f62872b1a143418ca086c3388c0488dfb1c060fec2008dff074a0a0c481413d9e0a0e7c082895d0e26024420283f3027a189c31182d70b4616542a1809106c20e5432886011e663c8425f86d28ca3168c2ca85431ee625a436946018c020b147c38fcf097e5382300cc1b182a0d1c25f8f8e872b0d840488e031bf61c240a88e1e86c302443288e03052a37ea09ec13d0c0219b209ec0190e3e1c84411870d2bda182c32a896f0c6e578c31b840507f6195417e85a30b3a158c38e88f7072a04f4a42890d0ca2309c6098c230d320d82328c091052e0a8478e43958caa10141fd82fd11ee1c741ca86511cf2238a4b7c40507f6208c17e871301221c74b70825d1ee23cbc7e994e11f1525a67af84bf1c05257604883f3080225721cfcf05020a02441f98401073e2576389836c873f0414782895d1c1a01b4389839f0b4616542a18ef71e2214bc6a584a524623bf24aec713020a0e7c1fd83f308b616742ca85a30e1a159c706854312ba34ec6a185711a8125764b48091080a0fcc191895d05ae329a4b4c5a30e2616542a18091080a0fcc4ae82d70646327c2b88ca492bb1c844ae4943808601b40a081cd25d2062a1cfc33f0e260d2402185950b461c341cf81e90282062c7068542873f1c4c1fd83f308b6) (q (ReplayFast.packedGroup 6 0x4bdc88786bd2212193c14086bb221a19c4389807f22221e54a3f40378c9a0a04097812d208e417416180371cbe1a9c3d190ed246a3834402910891cf239ca1e907691cf193403482dd0f461f749c088e7253d322614085690f9e31b2626c071099e0292624c125152717e494b8994824304840109047130e41da518c1e303ba41dc4c3909c92f71bd419d83a68f871a243e149198a42569246ec231045e163c4bd48db806612fc9b4472d897e52e22f7c015002207322d4c04527190b3e1028401290d09d622595a3055e0bec13985ef1bee13f42d48c270d2a0b3ca438409084209d4a8392c30e5a565c46e8a3112322a5c46d8a92946350e459d49199232312c2bb8c48923328c4632857718c523766458c890aee2a9246dc4352c051cb644382758896568c15782fb04e6309c2f782cf290e10242108c5f174a112cad182af05f609cc61385ef1bee09d459a92f50e5a1cf463e472d8b8217ae75d918a84eb112cad182af05f609cc61385ef059e521c204840b1bee09d459e930710723b6c59943c58d761c9a13ac44b2b460abc17d84fd0b5209cc613869504ea10cc1bb930d2ade4c1c42788510f021f143c888db11ba206429380252a8e02bc09f803503ae0f1402f93d884eb1704219844b2b460abc17d8273059e521c27e85a904ea31347038aa5026247548e980990bd622a416c42cf8896568c15782fb04e6309c2f78401040a102421082cf0816035c06880bd1bee13f42d4869512323b04a8381bf101a0e9c373872d16665b1459d472da4a635bc425872d0d0631da760cb111d822e8a48cc9190d0631c248ccec30866112c6b78b33165a3b6c41c88452c3e1f2c59e853d14c606a448c4ec398ba2cbc760c6831add17be22582af05f617bc27e436986d242da613c44b07da0ce419d8401184d16a621285a89d7f027c0fc4ead8ba23ab275dc78d233620ec40396190d76176275bc40f0f8a1f1c8cd87492316076410646ff879a1bfa75ac91d2a710b3604882cc917b103445e413d812204f2759c203272d3ac602d93709d5f0ed4afa4ead836e5832755c09129053a9e04894669d470244a18499580b62652705c3d31c15200602188009903174c640427b888609ea42fc3cd10bd3a7e256937e8c770fdc31d4e9b80ee487274cc091288d3a5e31495d49d27134c8de42e985d60ba22c2c44b0b091bfe22586fe98af099c62b48f7884e23da747c3f527c918361e6860c9d1700dc762483d853620f2744c5d522710d4e04883529d0f0f64a96463b880a18ea366c33b0d9939feb0f87c49c4b1f1429e4ca7a61e329c9f748a7a66638944534e79867206a49694e758a0e1e2a736c45308111a3e214868e9ccb00dc93792749caf144c95a4c8f866258a2172cc8f20b60b948274e558b7e44ca6fdc241048637ec38c92789bf7090c1208dfb052a4ec21a7c3b106620d3a729d2010a221d6a407c415101d392e28896c29c8f0f4cae54e4185261c64a024e3d883a0edc22c4e238d9e388a709c6930b86542a6ffcdff208a0b1e16382c520750f8e70983e32bfd38ce19895fe9c6352c422c4e2f881e5264a4b4e2baa8e546cab74e23829e5a8a2dbc41b2d890bbe17785b69c3f0f5c22d4e1b8a261a4a42ace1b10a93876843908d068e41f270dc2970502405a70cc46f10d9041e083811285270a4c7f690c9050a42e270bc74910764afc8dc90b08e17170c290870b233d385619895b29c2739448db853c9c1f428c8964e0b836e4d5a703c4152bf1380e2e896128f6f0d1493581e50f6d37fe16382c3217537ee121824121620a048604df788960abc18082010852102419c833b10d2034c06d80288a471c0c2e885230da649726f9c50b148937c63428683140537be28889b291fb141457945eb860217ac17d45a9866622d438f809111fa16a41b640dd8036004406e4de99c3208926f3c8a724724cca69dc01b002234ea6f1c33307960dba6dac5b90ea1361e22893169a97114407f822e933f11444cf4d3b8b9e1c2407d8230994f03dc00c4c2f88461714a748c2f231d327e8d0945d0c15320629481bb0acd30beb1e89871c5521a61578868984f0abc27e886985f6470c43482d498370f640fa4783881e1e0c0124b9f8a8e48ec2a14aeba336462a518c435134310342e095f8933f173c98b80190465266e98d91f309bd0b461c98f30859b0b341688408932f027404b8028932b0a2c9814993807211d24c7c0330976016c70a49878166012400c4983a34225ee1f5821c92ef17ec1e683330bfa17c42c2496f855e475c1f582d692db015c718496980ee12624b3c6710cb20b22361c6c3249e1b924b2d10120ba046c7ff48f18a4e23c440c495d8ce624e605a84ec803300648d147db80321f6a48fc0192d3d244600c905e921b0064ad4490380325a4a47bc0192ced238e00c966691370064b4a42478032091a40bc0192c1d1ee600c8f988f4b00646c347a1803240123a5c01921791b6600c86d8837f00640df470980324a8a37fc01929c51b4e00c8f1a8ca30064add464980323eb231ec0191f0118ee00c8fc28c1b006499c460b803237c2122c019048917ae00c95d08b5300643d245a78032247a2c2c0190dfd155e00c959c82f300640bc448b8032481a200c0192aa10e7e00c8ec086d70064932436180324aaa1a4c01925310b2600c860a8053) (ReplayFast.packedGroup 6 0x39149288079072617c492284850ba614ecb6b448f83a61dbc1e9935921ed0fe626481dd15310b7e00188e90457007c86740b7800602dc86f81a5217e0a7c1438fff11d2433a0d2c6352a5102de0018051054e0a741488fff217e433c2d48635291a05ec131403ba42a433a01bc109045602da001c003221200dc029803a80ff4a84867403b834a48e485f403780764174001803721ee44241fc807f05bd0fe61289108806f3ffc0019109054a00dc83b802f00063ee48844037800644240d290bf0d66443c31a860f006d0b7e2658374834b00ec82e8003003e433c884925700c100ee0019109034a00ec7ff805389b2094201dc1a50942014c85f800322120a6483b803b12da0b7c3af910d246a18b440282bd23ba018216fc003049b1ae488441a580a642fc0019109049a3ffc02b86b9221a1e1c8238e8d034a1acc25a8011221e1efc87b424d808e0692124d21521ed069635c93ad2219014e001910920ee014c01a9047023b097c034c6b92219014e31a80530006442478980691ffe047403788a90cb6018208ec0691ffe000c88490cf1c6a1e9c3f1811d21ee3a7c88084d9247104760018087a212069403fc65900c101a6001910920ee078c91c8069058e43da034d2390942046431a86b928c201a2001d07700fe417400190f7099a181c7ff802f023251ec867801f051642fc029923f291a01ec296909d03aa04fc263875f0eee4e1caed4003a0ee000c880948509ae411c70692391ffe021c85f41158d5e443a001c07f20ba018c3139077023a000c41184891e26128426d8fff005e1dac0f190cf01121d7c3ae923524f6123c24685e10f9e01e498d8eab21be42fc14a9454800701fc82e811d20ee443c08a84a109b64efc7ff800303c6518208ac07f1c1a417408e84ff1ffe04e42578a4480ff41dc03f807300d601dc03a909d1ffe43dc867802f05161e6203fd23f21ee01fc85f81151ffe3c4c75590cf20ee078c01784b305164caa08acf131d56433c029860709b6029c74b823721ee440425583d90c0e43dc26d862721be0a2497b8823221d01fe83b807f22025214a3484d7208e43dc0438fff008e08da043c2c300760a5c08f81e300ba3af404391110ebe48d4126871721bd01fe83b801f219e01fc08a8249283a3ffa124c297024a13144f64115a0ee00ec25084db099a3ffc87b8297024a57cc92b910e80ff00ec31381111842128426d84cd1ffe43dc14b81e300ba57cc6298069a21e00de9b5910c803f00dc87b80691ffe007c8768607221201fc128408d808e313203fc0691ffe00dc87b801f21da181c03f401f803e0234880401f803e41740348fff006e43dc35a910f297a1354353408d803e41740348fff006e43dca34807f9d264424030c6b3221d007e01b90f700d23ffc038807f208e010400f8111023a5044880401f80d23ffc01b90f700e2007c88086bd26b6442200fc0691ffe01fc823806105c6039c236803721ee01c4140826709a63a4c467812f221e0bfc9818a110f4648d400f82bd142603842378a171cf64ef203fc0610c4201a47ff803721ee0a0416194e5022a02bc3ca8e650d4a13c498191011d26443a034c07f21da12fc046910900fe43b4310803100b600dc87b828100d24174a349101024a31244c78f17221e13bc15e9361221901a608c8068811b01fc876803721ee1ae404686b3221a0b843b8910e80ff016c01b90f7050201fc8848249260638d4887905d297a0b1e26582518d7a4402124c0310f461a9491a8df71eaa37e425090470f0e443203fc03100b600dc87b8281099a01fc124905d05c625b43af875d246a1a946fc826d221a17843c39459208d092601b90f728d252f48808c49221d01fe01b90f700fe4174a3484c5220101fe01b90f7099a194c04082810492039c08c84c5220252148238131058646c416c89e280d30b8c14080691bf2007c88682bd011a44249b0807f221e440425d8a92811b016c14084c10ec61a946fb407f806e1aa487b40698f3a1d9425f896c806f01fc01b84b31ffd00de03f8037094a43b201bc07f00d200dc046406980fe01a4046c4ab220101a6046807f0942193403482810fa25214886904704a21e54352930304da443c170810d0e7a147203fc08d0c9a01a4140824907f23ffc03f9101006e137416f90ed0fa2521488682d9208e0b1c1288a010f2a1a9418c826c85bf02341fc8fff00fe440426e803709120a0464488e705be437a1fcc08d0c9a01a401885f9220220d48238e8b023e0fe430d8a9305c2443444f910e8bf300c4046864d00d20a0497b8125221e17e4327875f0eba48d43528df904da44341709328906b00c40468281290a43b431088350f2a37e493a8925221920d632680690d4a4c0c1368e5f221e0b8482e810d025602cc085933700e64c42046c0692212185446988351ffe1af4745808d220120d688488d300fe440441a8f5527e21e52469d1090c9a0a0425084b5095a129c7ff910121da00dc41a8047014a3d54035879520ba1a9472f4835a21212c4046d0470c9a01a414088351ffe00c46fb86a504721d8c82e82e1025602cc0848073213a234c984808c9bef00c430a875d0f2a022c1929274906b185414093eb0d4a516c71a905c80ff01fc353c6bd221101fe14093a520ba01ac03f90470082516c0948795106a504c876407f8502))) (q (ReplayFast.packedGroup 6 0x41dc08c829720ba51a487b84a900ba00841ff806321bd014e01e80311ffe3c4c08f8119208e417402580751d4500f604380311ffe000c876802d20ee00f4029905d00ae022c3ec8767097e0222045c053010e00c47ff802d20ee195400190ed015a44348d8808b0942437c0fd883d0542269c85f825f026102b60188fff005a41dc00190ed0c3252b2029c059010e00c47ff800321da00b483b803d28d243dc254805d01121d7c8fa8e4900a5016604380311ffe000c876802d20ee3c4c88084bb015a016486f883d217e0a8407a80751d46012c09d80c081eb440401880ad00b2437c7ff82a1005a021c09c80c183f6269a056d101024a3ffa02cc0311ffe4c6c84e8059000643b425d8087005a41dc01e80890ebe47d47248062810f00c47ff802d20ee07840ea90df26364272018c00321da00b483b803d0caa3c4c74c90bf0062411c043905d015a41748239101000643b427882c31f4a1db43e984b71ccd02b626e91b1221a02b487b8e93022902b600190ed094a39da043c65524ae443c35a910109ba46c4357910c8063000c8768f131d3242fc310806f249a19549ed844b06ee00b483b8041015a00c492b82ed02520914a0b93c5014243dc25081a9213a019c04340ad89ba3d32018d05d00de440401880ad26b643da056d09d00be000c8768f131d3242fc310865527b60ddc01690770912128c043c7cf0ef500c6020800321da3c4c74c90bf0caa4f6c037802d20ee4c6c86f94d921ee128c14a943c805b195412180031e263c54016854f010e00c47ff806f27b6010c9d5924d08961f3c0a081e91002390c1cc802906d6468415a85990b1e166c20480bb042622741b380e48063021c880800321da3c4c0408033097600c484e8059015a42fca3e813d293a437c03a911103b6259430e80890ebe47d423984ef09e2443412f9046815b00c484e8087220202b405bc71921bd02b600190ed097600cc05b8052806300b42a7865500f200c490190f680633c4c03c813d217e4c6c86f82a1000643b4043910109760204121848900ba048482e84e10061021e016800321da02b47ff808709a243dc3e7805d2636437c150872d00a502de429829b0f2d021e0568fff000643b4016854f093a43dc2548655236244341218f130f9e4c6c03c90df027a021c15081e7217e417406082de815b00b42a784dd275620bc3e7408b800643b438b8e4d2221018e38b9110805b1c640164031a202046c073800321da12ec040813913d900b6031905d006200b47ff8087a1be0a8412486552362443400190ed095200cc4b6875f0eba48d493d8c73266242fca5d910e80c700c40168fff21be195400190ed1e2601d492b813d221e0a8485f8063220251a48d890f7221a12a402e864518e649f42484063a4ae443c00190ed006612ec09295f3049100c60168fff21be3c4c250803121ee01f409e82a1217e000c87694d300a71c4c8884031805a3ffc02e84a121be000c876848d0fba1f948fa87671c9a3a44888949d217d00b6121806f00864934170802d105e050440084a109aa00a408880f921ee02b482e806326961232016c06f249a0b8432a93db08963c4c74c90bf0086437c121800321da4274a2883a703be0ce401480ad005a128426e84d5220243dc033803120ba02cc82382950fa900c600190ed091a1f743ef87e123ea1dcc9128e5901ea141c2c3402d8086090c037865527b60ce4014924d1e263a6485f800321da4f1407c8c2704921224252856918da35341258cca80073c4c0018051005a3ffc01890f700a6442431384db234e444404390cf0caa3a6448588e900de49549ed90bf2202437c053882f0bfe4d3c1a384ab0f9e3532043c0310006014c884802d1ffe136c41787cf0ad2427400f90bf28fa437c1448c5680a700b47ff8053016d015696b90f6806300b47ff8607010d00b6045910900aa427401690f700f648fa016c0030116442401890bf28fa437c789805100aa427475390cf051e05040f382411e2a12cc11c905d00e6261c00c9047017200b4a60928b0eba153c352931d06ee0744116853f292908e601890bf01164424789800300a2015484e8ea7219e12cca3e90df051e079c11c811929961e9a02ac0030116442401890bf28fa437c0f38081032207e402a85690f9e0a8455040558006022c884805128c900c6115800301164424028946521ee1d1c888803121be189c24184a1263642743e7829703ba01749af80548063187c0188e91068e0a6ca53408b800602dc2508253219e0b1c87b863f0e8e444404590bf053e1dbc41681e703ba206c86f909d24f601e41c995df2489094e045808f803e42fa045c08b034a000a045c0b70942437c1538003011e411c04590cf0c82094c75890bf0eca52741fc408b816e128416390f700ba3a3404590be811f02dc250848f058e023a247d0df219e094c08ec11d217d023e86f86b3221e0a9c92b808e81170a9416390f700ba18fc12180b70942000c31a952921be12bc823802d023e123c04544afa1ee18fc05b84a1095e427473e852d292912be1528003130e023e82e811921ee18fc05b84a10006079c047848f8eca1d1c1fcc82127c6444216fc987208d0b1e16380b7816e0ebc3318003234e1c6a05bc00321be02dc0d290be816f437c00f90cf05be3ffc24780b7000601441fc909d23e6) (q (ReplayFast.packedGroup 6 0x21043f584f70a062582278c4f10bce144c95a84d708c611842d685c512e222ac34181fd2a99181e04f81b125ca1c3c0fc45f9882216f42fc45ff866625fa2f3c5e710cd17e6341954b1db513c627888c88bcf0cb426b45e1886a10443c18e231c6113ee2c5868910821fac27d458d83fe118c230858d0f2608922d4d549044a10cc4ac45a78b8a177a278c74309e225422c2c45d08c611842de87fb0fce1a0c27d456b8e7e25422abc09f03e513c621981ff0e7a13c2291c4330bda17a4425878d0f8e33e411293412b6913c64c884bb0b7a25c226bc74312a1134604f81f6898f1a0c71044bb88c611843de954d109e1abc39944af8ba654ca254c3f9093b47c4407448f88c2118c3a8448b883a3242239c4111e164d3202ec25127f602ea02dc05b00b910060b2825087ff173c09e823287f316c4741439d8bde51221c5c2b50175066e01481850316034c0cd4377809e576a1b5c42904390d9e1d9835b8662557a16fc3f5238d0b7622991d6859f03fc17f40898a22563a018c089006100f6044803c8593022416742c78112329a161c089130d0a9e0448d3a853f0224291429b8112265a147c08912cd0a16044899e84fb02244bb426d8112327a132c089185d094e04488b484a30224451401981120062126c0890fb50926044891e848b0224488424381122432120c089120508e604488f6845b022444d422b8112205a0eac0890f4906fe04487a082f302243a5413d811206fa092c0890e11048604486fe823f0224369411d8112194208dc0890c910466044860c822b022430541058112161207ac0890aad03060448178816f022424540ad81121002055c0890b4d023e044836a811702241644029805202266fd88ee810f085c10c83eb00ff163c119407d8df23ca2034c5c525cd018eac28063228e0a1481a4063853e0a1c80a4061a24a407c142913c80bb24d481f405b925224d47304059887e392a02bc43f0b66392a02ac5112d8100c636c803080a7148498096a50ac900ee38c86048063171c245919e805f4d648a24021873a0e642044009a82a3fdc004947d20da078c010807d00ee01ec8638fe1027207cc14589a6804350547fb800928fa41b401781e31dfe48fc87180210a921eac25f90ff0ad61f643b380310516431c75191f3009607cc09d8123136900c67fb906d03c62a7c9bd81f300b647cc8634009a82a3fdc77f90d50542079c018923f21c6008425f803321fe236c004805b103e431c09e906c806301dc03d8fe1027207e44d340219dfe5054a4e8021218e01f4751804b0276048c38b8ff720da078c86a81fb24e5008687194151fee12fca4e906d00b60a2c9bd81050eba178430c86a504da43ec4ca82e1113e43f200fc05f015e1d3a001c0212212000c87684bd003d00b64b98232803f008488486b3221e01a40108003007600c4272801f219e43b47ff8033005a19c43b882f720ba25b43af91f51c9a4e0c888401f800643b401680212212184ca5a803b1ffe000c87680212212007c85f824100b600b440d88210d4a1d9471a94911d6241745189046807700c40109109007618fc87b84d304a100ee016800321da0084884861300761acc35e910f22023a4c02a800321da00848848613103a47d423a852d103649ec016803109a643dc35f8e6326f2444483b909d03d20b740a0879f217d00ee00190ed0042442401c9047007e0472016c021221200b48868061004244247898f15054a0a3414c82a31ffe433c85f90df008a1d5c13e403180623ffc01d8021054a442201dc03b10421d9440d86a500a643dc00190ed00623ffc0198021221225b482e94bd06ea443c330877d219d014e00190ed00623ffc010838b221100ee00190ed0042442430992d70cce43dc01091090c8200ea018cc69004244240188299217d00c60298031219e00848848003008a0a8c86f80ab289223a43e785490f5615a46dd4053806200ea01ec043105e00a40a2856680630084884828d000643b40109109006241743098e350d4a206ca5a4031803e42fc018835b220100c601086a6805b0934010c021219e023c0168fff282a43dca6e824100620084867800321da014c83b947d293a00f4888854f0ad21874297929f00da050440087dd080247d402c40538e2600c400190ed00a6437c888861d29be153c02b4053805a3ffca0a90f700620084867800321da02ac02940599326411a02bc02d1ffe0084867941521ee00c400190ed007a41dc3898053a2224fcc724403da1be0084867802d1ffe505487b864d29ba3a5c2128031000643b478a949d222214bc73e909d0aba390c9cd8a46806300b47ff800321da1284252936321ed00b605b8021219e000c8768033005a00c43d387651d3900b601690bf000643b425084a921ee194c92c40318042433c00190ed006600c402987d8806300b485f8021219e0a3c02d800321da00cc01e90f700ae427403d92331c9a440488880590bc2186413680312219016600190ed08e6398c27784f120ee4434132904680af00f487b8021219e0a3c02d800321da00cc1bd94530bce09ac323847305c2443c44f910d09de4404a348ea920b900f601090cf000643b4019803d0fca014e3b38e9c806f01cc01b94b6807b008403f403185c20084867889f287500b6115802180a642fc01e805900623ffc00190ed005a) (ReplayFast.packedGroup 6 0x303a1e4c3c9093d0cee8e182d510d20cec16645ed90e62b122f4c8731a61179e2d488091076179c20b846717a5179e76d8bf88b5316cc2a0431d9eba499c68043118622326418e8c3686230c2c1888c228b1b55cc13b807927991616423933a8ad71714a74918f00920ffe22683ff01664c5a1ccc3990a6f051c291c079039913ee24584f78d5e59ea278c05f09af03bc267c7491076002c20e85c10a4e083c76d813f006a517a1c0c44103fe466c42383810f75127e20f833318521172247d42d0a91118e4038e0488c322bc702445d8f1a212c67c95490dce064423543c58cba1172005c00b0c9a16d40fe846308c210743fd880710720f142ec445f8322380a22ed203093e01dc406437f8da646821a6c40f034237a2136c5210baa159a0d1c1b11c05045e22385d30eae38b2006c42901b2087a005c4d7131a22ac1a6800b001a068c08b857d0e7e26620d1c00d034621f42f38880834715f44aa85e712e90036006873f1321045e39f8892801b045c006889310fa175422a826d08520c8c43b400d8afe15dc0d185d508aa09b4214837f001a255a1bfc5d5016a1be4290861f0ac5068e4b580b51339045e71c85b308c6118408b88d11126256449b81ff08661fec71241179c72045c2d9846308c20dfc0ff87fb091e1f143c681a310fa222c8c58ee30aaa21ec37d800286ff21d42bb88cc834715dc4ab8933077e599208bce03032216cc4a888c908661632005c117069a002c27b89990e7e179c4aa4117869a002c08b81a306fe15ac49b83e5882e5b121bfc52d02e61eaca4a83d906e1068e1a6852d022e0f940d1837e87cf013495d437f8b6615ac4ac8e0907b623440fa88370322251c21c858c83471b3c2d9845d08c611840a787470a6e3bcc3fe4117869a179c005c981022e25d42b7800b12f1003648a831b11e9002e1f3856f0b6617b42f4886f0df2000c37688310efe10440e988c7001a002c231846103fe10cc3fd858d0f8a068c1bf845887cf260439f894c87cb0f9439f899d0ade266208bce27129a086c20581750b66118c23083e703fe10cc2c687fb03221f1408b81f487cf14b419684ce869b16cc1a689890aee15bc22f83e709e218d4267832d129913c64c4845f09e213de10d840b2d8913c64c4856f1309133e4ba88c710c612be10d958307da0fac06a80cf0df9117e2bb888487cf118c23081ff2a22110430c43e592ae15bc4aa434d895e16cc2318461069a086c93883eb08161b3cac983e70e490d362578985069a06c4ac99595010e0fac21684510e9e117c03b8109016608742c892e50dce1cc4425883b07c912ee1d8847288bf118c22f84610ad21b9c398884b1df236d21a6c57b03a616cc1a684bb02e64064ab680bd099e0f540fa81fb032206d4020802901a613c4220858c89e3117442b84f11172141c3e144cfa36a163c2c8901909ee133c46244f78e5616cc231846103fe11043a8884b0f1a1cc43738567032216a2267d56d017a05cc2d984fb07b2034c14d81fa87cf0f9c41c44bb8b6612ec41c83e59ca224c21a6c57b0b660f841a6842307ca13dc25d88391ca2141449644bb88c611841f3c7fb03fe23221f2c45d013e0e7c04c892b12121204b1f88e5049642ca1a6c5b308ba117c1f281ff1df23bcc1a684cf11890f962d9846308c21fec41c8e51124e10d425d43e182e64064ab68251036a024c0f9434d88ba118c1f283e103fe0f9c45f8e510daa20e441f87b10f5e1fbc29b814f03f607cc1d783d303220d3446088b705020e1227bc46308c2108c29184f7108e1fec0ff83db254e3a0445d44f788ba11843f388391ca224b434184f68a470f54b414087810e56540b881650da512be442857f0afa26142e385b308c6118425781ff0882148c2c687fb0ea20644403884b0bb21cc44a886e7084647b42b4896125721254128875c895f171c25783e5087610d436188c323da231c05e85848d87566c05a893c895f12bc3a588c8895f14842e385b308c6118425787c50f8e211c3fd883b0e620f8439286e70d9e151c0bf88c90a42174cb1083fb1d4a03d2257ce390ec602d4495853d129502d62e98e390a42171c10084af233e463c2a282190dba0fac1f9847b0d8608cc05a80f4895f174c290816d02fe0fec75280f50052125425743fb8ba614842e38201046246844c180f507f64dd23b1c8bf0a7a230a3afc4292a5d021e0d895932b2a021c1fa83eb01f6463cb2a82508ebb14444334757858608ca2f3c5050bcd1d3e0d8817318351d2e2e986608e5b14a40dd816b27911c2621482168dff06a40d982508dfb4a3c3698125045d1b6636988dc89f7117423088b909f6231a369c0fb0da51b5eacb86a50da703dc01446a988a2046c11746a78d4a11342e3822f234206e42cd825100ba199a352c0fb2b21199e05b93488cc3108c223826c8ca3111c03f93ce8c9b135c4c64649832257aa31ac9751c4e2202278c8c71c12220226bc4f109ad187e9f794bd1d11186e41d87490a4e388c8d644f189e225c230cc58d0c1f155467c460d800216aa2f0c5c10bc1179624b84990be2004424145238822118423181ff0f7a210c39284350ea21e343e485ed0bca240429e8523104e1b5a142c4292322034c8c780db0509182e28c93a08bf34b942b286fd06e9179e22e84610bf113c6278845d08c21a0c2de84111db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b9438d4709916616cc43b85d9101220ec433836b8d06586211cc26f06d608e2378d2390c4e4002294c5f1090d0a3ea54882d09c108e6147800904de174437c8239135d145e16d82d9009e0d82147c28f001259cc0c88a3b0bd659aa24ac71d0e724ab493643598be21252147c26f0df23ca40e0881b037611542e8871d085208042eb85170a52227428d828f0cb2491c26691bb06b20d5438d4529801226ba28bc81b0e1114361f28a4c892b17d42f9833d24d90f9e039920c801309bc21480090b8e37b4701836b02ea1dfc069821e86d7380c37c85d10a42158c03d85c7030237b4214836b02da066a1b5c429231d0d7637c85d11139002621485d700120dac0da835c86d709bc37c80090ad2028c03b807106d6175c1c1c5171fc10dae13786f90852175c98a80a306bb06ac3a5821703561d2c0f481078a36048a051c6f90ba2214c2b3852910ad002613786f90ba210a42eb87470012143428b810706ba085c8c7906d01b6526c2c890e30ac61bc403d80a31fed0d762e888cb06ba01ec3df934724190d762b1859106d60b0c7f041078df2000c2e888530ace15a484a836b0a521ff490a949b0e96217c86390e300e20e0c7fb81dd097e2b62004c26f0df217442148239106a041c10b918f01a6036c2c8856300f61d2c0de8009292a0f9ca32822d07ba1c6a004c1bd0df217442b184a10a22438c1ae87190e26002401790d521fe42dc62390c686bb569c27441078ba21be411c8141020e491c0288885090e4834335849500da139a083c5d10df208e40a0871d0852080444a807b038e1d2c227888506ba062c26a8013020d22161e68884912b200427048358bae146a11cc56704721ff23a3c26f0df217447948747112a206c0e087bf1069225644a85688e8f09bc214931110361d1c10b481da6ba2074351474784de1be479485d108aa175c988889d0cb2146c0e0881b19021c742148201051e1d1c923805128ca1c6c1aa91ba851f1be46408f2908aa1c741ae866b09aa0a3c30183370d160ddc16c435d89d2010c1b0818b06ba10241ac871a913b206c41ac8350ac50a3e274866b0cd20a3c44dc2b305b5225679494bd1019224e33b888b817213b2442c44f0e0610a41009457200651b415881c5037a00a2440c33d0bfa4c6243ec699142921ee9a792151c1521de526857b148517fe1e685fe90eb26e42be8a5c847315a4429849504720daa433ca3d1ca2287a431c56910a601dc42bc74b06d520f641e8e7a90a71644a27483daa8a49c241ac59106d520c64d9857d14a520561fe8814905f576ca1684e4905b121ca4a86270c5a3d42413c7070e1e0dba1abc09106ad207e21a843f29a1206e069881a8cd319a4335808a903b0cf4956450d8a1a141c6d6481b81b603d240bc5930175201690a94bd23ad1f4e011852929f50f1e20683c68eff06d43e9474b81a61dfa374c6e90e951ffe0da856500e207ca3fec4290b2214a41b5918f01b6062a3fdc0712c0d1fbe2838dca8fd7146c7f047e79b2a394469e47e587ee51741b047df8ba611448d082330376046a3edc5071b251f662d785b117ed11ce1d886d508e51f5601493150e1e1e9a3e9c1ab00511e96a2b87a48f7b0d8420447a780520a6cabe47a582e64064ab680d3005206d460d47a385aa0b6431194f4821338242e98447046606ec716844728ba10a408491eb0026066c37747a181a602ec2c9836a8f3f0ed4719423981a608e23ccc3b113d11e5e3b69595036215a464092e500ee164401480b306d51e5600e801103151e4e19c83ac8eff036c014475b879a5142238c75b24010c76206847086230c443a1831c8ebb475419e431194aa0c44195832518450c4652a83110656321a188c31d062229543ae8a5506320cac61b477d88224afcada43f9a8ea47c41fc477b88a20abc214876d005a1aa408d812528664682016c1a702ca00b21c4c38910991dde20a820e8ee717d49d14771808e07ea3b7c2af084247a416a862f2a52123a06ec0dd255d1db6214963a8ed70f6c9cf4767884654f23b2ce810ec74734728475d8b660f6c22284212a7a23ac39f875d0a83473c40485408ebb2c8c2f48b988eaf16cc2ec91ef0b151d560b981f48ea31a0c3428cd28bdb053401443118bda0c42142c5c50509007e78791ba8017002c00f474f801623c2138c00b04e1003e005800e8e97002c3ff46fd80161d52376c3b91af91b0e214856a80b7016c494465d887206540ac9322862336743a183108c9b137c32e8f348c6b526c3a692f88c3f109c2b546198b8239ba2f6c32d14a90c46188831d94aa0cb46ce43119bb62bfc52a8311063a17b428884232a62146c7f086190206045230ccff7010622522f6c5110bda10845c691cf101214d22f6c055169a56bc66945e78d2a2502188c73f063a295418885110bce0c6469845e78bce33cc1f28d1c8bcf16cc01343118a220f5c22388eb07ae107c5c683110a6a20242d4c749107630a440c92931c4114d62d985d8863b29541968d9d1bb61cfc2d48a55063a14d458685b30a2201544708ab08a6b0c742d48a550bce4e7c1e885b30bda362428885348bdb16cc2f4c51111c1179e52a805519b516a652a85e7063b295439f831c893f0ccc614431d893e17a42f685a9100e466c4238f5d2a920c7467c8d1d03221b9cb62846b082e33ca24fcbcb00ae) (ReplayFast.packedGroup 6 0x43e414690c6806f16c401b47eb80121cfc02987ea8f7b13cc74046c98d921ef2402d1fd2cc51fae2d987fd142a009c52c46fda47237d416b467186c20b52075c6710c9e1a82074c0eb01d21bf2362c073241d1ac61a982d48d57188cae045a5a6521692351d0c72c6643522e4c047008615122d2c89b0d45168e03680712a6509fe13f85648a3f0b6c28ec8bf0d150e0e64291f8847316442c796d683b7137c27380472d1d04260ed8fe480a7002439f842102120abc233844500a60e0cb1c82392aa64abc8e9807700e6098c2b48f7505ad08e615784212a7647a2029c51f0212002402982af020604042eb851b273e38242108719048a31ac091963505a9042611c810b0472002470494a9281e08e4a5481090bae146c9598122839f073c7f281e51fe108e62d180530012042439f85d70a3614442d28e090a3a1c4c38684db09aa15a444a906d0a921ac411c451d8a361cfc086851c8b4b4f5c93445a38bae1faa28fce2d001108e62d985c90471147687e86b321f102fe2f8940880a7147443d8052810b16942d140538012042400080850a3a108422281b500a60f6c7048467055e1cfc05f92890a3e01d444091df0811147e46a9503201d02fe00481090002021428e8421088a06d402980e707b6382423382af0a2216cc2ec88092512201405f84090d921b1419e871b0bea17f433640bf840e16942cf80bf0aca16cc0c8877f2cc2012c9298b10836b0abca4480a5008a4f82029c87b1c520f6c2228467055e1cfca6681b503ee59243ae859f00a514760048085088a119c15784210bae02a41c1845b2a4e0ebc387871909161474091851f00760bdcaa9451f800214442d992191dfe3fdc87c840909920cbc6288a992bd22e82245c2af0406174c2d188050ac50e0e9628e290cb64e7c175c3d10e1e494498f408580120bac4628084831f063c3c6408580121cfc04280091166175c28f80a902120f4438c938f21f218147fb84c91195021605485d70a3e22cc7fb90d503ce0e0c042831315790e0e2d9887515210bae1c18e47271e00241ed873f0bae0bac38688cd00061474288905721aa431c87e837d2a310bae2eb851d00121cfc084838307b6391c9c7810d0a2243f482b90d5218e43e4175829116561aac24543838bae02a41c148cda59e208a465cb3107f2319a464c8c723061acc8c348c78d5e1ae48c248c59c12042a45cc20524591e96a7b82d88ebb111421092c51c521d748ea91d326420d223aec445055e5334962801d0eb9042628881090b66002423383d708421e94a93845b088e0c6456088b9178d2306272882f1e920b5a45fc2db0c5e0b52084c20100121cfc21085d7021222fc1578445273e549c1d787150e320f6c288851b21f23c04204832f1182231495c876f067a4754aa948c58b6617644039601160615f4af48d8491831acc46048c384e607149ab48c1980a16cc46045a38b46582420448c1a4c225041ef96c517b522fe08480090e7e175c288851b021a042c82b90fd117e33c41f28d18917f03b445548bb80521d2c05d48b98bb2201c8cd887c91571a6460247a185621e8243ed26719f921d60138aa48b931764403919b2402009c6054109801210842e984471c1208cca2e881b03761bbc0cd804f02120abc16a4109821200222adc4c9097a408a279c41d09e500de2828026801300dc4558009138639a451c44f3831e212a147cd651ac211bc6af425989be011c273403784de00dc279832d00120cdc7ce811f04b25a643fe85d9101220ec768867d2c3100de2eb8835006e391c00184f3006e0f6419685d70a361ff486a938f218e0a241be89e8806f0a3c01b8009065a5a642eb87451c0606443fe85d9100e466c8c589da851f0cb44184037851e1be43738009065a5a6427985d7006e1ff4b438874851f13cc2eb80371172002419684f3084a175c28d87fd1e020a3c086887510fa43f2147c5d304064fbc9888f2900e652a444985c90b56156c050828e917313cc196959b0ba626bc29093010ac647f405489f128ee492c8e28292834714842b1807b260100de3a285ff0ba6080c29084250e3a068c70186f927de115479485630cb200dc8f5932907fa46ca45bc435085e2f7a45ac4350862349a457c42f086233f2454c0f5262113ce4558a3b001222ac4e38a21115e5a6427989db0866381c4d9826f086610347568e03145a06441d88de889e7002445589c7144222bc2909699044256944548a2d085e0ec45258e5509e63a82457c009115628844e395fb14a522ae196800916ee56bc6c948a993b657ec52985212b4a28b41e387c9985a1f22451c6b321f922762b38563036a1efa442c1610f0521dea4682d88bf306c42e985f890cf202440887cb0ef913062608a5c90b311ec2724857808e4eb2260c9cb2bf6289225ac4b50982129c42c44c1a1e213047fa44b5a1c2439425a8ff2906b1be43a2482d808e01440f942399a3656bc5ad4009885209bc11c80090b8e37b40ba821f01a61dfc70147fd8a0a292a3ccc4e10c4e121a3a3c71d055e39b2051c42900521d2c0b8821e801308e41378009269e06dc70580a304e63842004c2390f4a08e413786f910de174438e84290402002498a80a303561d2c3b683610efe1e84085845324ba1a6c1ac868b23851c26384879913cd1c261de83b71439002600487088e73)) (q (ReplayFast.packedGroup 6 0x2d434c843f0e560434004838324c213fc32b88fd17ea111c2e982331c5a06ec369809b1ffa078c839811702750e0e05a800915e61a649868191032a15fc6b9425dac7e49e207ac73f1b9502d6282875701ea02d40298c9481eb02d42d8800911de03d4238830b0e7e014c5de95af0ba62d3c330860881eb23bc029873f11b502d612e80090bfe108c05a887d178e111c2e98e2d2b3603dc11980f50136035410e8591100a0e0c47545ff816a17fc690857d1cd2299a2ffc25d001221f405a8bc7088e174c1198e2d01ee03d404d959b0a4220141c1845b08421a442ff81cf115d17fe223845b0842174c119949f022e37fca028c12870700ec61940b584ba002439f85b11196108ca9385ff088e174c71680b501ee08cc47580f50e32026cab98605004e0e0a2ffc0090e7e21f42d885fe9197002439f887d04ba16c446584470ba638b4acd80f7046603d404d88d5004e0c34304842108b655cc46948d584ba002443e873f1196111c2e982331c5a03dc07a809b021a566c290880511a6116c210869111aa1a0c88548d38b62009c01d8c7e919716c42ec85b1101220ec01388e890fb002439f88cb0b621764403919b10fa110c1e888eb088616c42ec8809100e23c420f8333260e23742d48b5c90fb21f456048cb8b621764403919b001210f411281910e7e234c933857f004e36022bfc70107a2570a1acc2e706b1097600485d70e7e232c28a810d21fa09742bf8ac091e316c42ec88091076131c1f28b509197002439f85b111962c0c2bf8db891df16c4013435981ce0d62473c41d11cd23a62638b2691cf105c58b435985c60d62472c4c714c9232e21f926104ba15fc465427f84fe158a46ecc9d08c22d7246dc30d1415235634c830d19bd234e2d888cb1581233e2858b808fb71f6c51d48bb86c222ea1a6c43906990e760f6839c918f16d475b470b8b961c2a1f1c3bf07c509c603282708ebb0cb43ae47fd8d76231a1b2c5110ff90d5e1b283568eab0f543aa48b7886622da462c05306211ab603586ac84fb112c13e46b1a73e0abc222948708421ac2454c41d1c2d226e2078e30912f10cc6f4464b83d2250a138c64b04e1218e20e96ba905310bc71e47b7853a1eda40ec1d3112d094e21282528d7f12f435f4431886210bc67d435d80a6280a004c00906ba205618b8d188fdf1fbc52c40098a0a00223f6c3b9118914066c985011b191f267008cbc86bb0024187c5051b2500261878009065230ca187cd09001316cc013835d00120c3c63f45ff804e30121aec5b310c600261ae8009086617fc2d985d9100e2024408919b10761f2c11281910f92246c29e8f1f19f6217c67747c98b661764404883b1e3e2afa3bcc13f001500260048bc70bff0c5c1ae44958afa2ffa1efc2b1056613b21aec0090b660d746838abb17821764403919b24ce33dcb6283e507be33b4112819110bd11ce1f28acc801f1de4007435d8b6600242ec880723360d745f1843d044a364c0c883e510be34fa1aec5b300121764403919b15ce358c9338be286b304e487e93c7218d0bbe572875715550b1e6628b7f111e366206ec2ab05dd002645480dd00120b1c68f85b3157e10d42ec88110f9614f43f68cef0bfe33ea163c30f18e1002606e8d1901ba22a4004801f8646333a004c45501ba22a4101800915e6007c21486c5262201f4acd81bb103a19641ae401f913610c422a871d0ba6080c2d98b851c0e15f46a88dc5084a148437c807d0dc2158c32c84952652007c40a871b1052152206ec8a901ba0b1c1ac875719290d662d8835908e61762136c26d14b10d66218835888e7202441d858b062a28121fdc30919b10b1e45480dd0b620024b2586c52b360b1cb48835907f61f2429e87ed19d50fee5618ab708e62ae21acd59b0d8a16c41fd85d910221f2c29e87ed1a6d0b1e0048e3f0b2a10a406c82172b361b14101845526220b1c03e81bb009e0d643d240dd81ba234c18488b5861e307a06ec0dd0b62233c56088b511aa2d62467c8cf11b60c3c59a48db886216c446ac57d0bb2381c2078809102220ec3e5961908b21fb433e83af2cea355448c8d3691a732544478b58915f2a9c4478a6681bb0c5c5ac8ac10afa348406e88af19fa0ee4468c6830ec1233e1878a9c9197009c58148c5881e56c2454cae7114a364c3ab8cbd0012592c39648a59b2639a45bb489b81ae03444544863804e368240bc1591a810fee2e9881707f603ec07b81150cce0fac06a80f50465205e362959b102e20c656e83b115a1205e1848add15a22bf455786d5066210a406c956523b51fae2e9852107f63a9407d812b0ccd0fee2e385d307f603544c1472d8afa366a362c5d30e5a1b1406a80cf0da603d411846c58ba61cb43f586d901ea1b4c36242ef883207f419882ee8fd7109c0be82168fbf294434c8a128edf285434c8a588ebb0c9465e4703864a32ea362d1a107ee205c4c1448b866e1b7c04542b989d60ae2136c32119bd070e387856680a700243f5876b00121fac233805281bb070c381826c80a700242109527091620c4004873f0fd6111415780530842175c28d87fd273e3c0477f870f0e2a10243ae876f0d8a4a2443180dc891720c400487eb088a10842eb939f0fbe38b438787150e32122c3b7851b18d520c60298830912b011402188a528f12206023848690eb) (q (ReplayFast.packedGroup 6 0x11641d7887914c616f46b7820d01921de243ccac12a0e03fc13a8ab28ef3466c08887792c3e2a1a3bcca7f10f255243bc954681eb2bcc07a88d3161e2bbc19689b92a0e0c5c56448d391a6235446ec32d0652269a469c0f511a6237246dc8e51cb6236c57148e59616541c56248dd94ee29b4a83831714cd236ea838ab891a72b9c26388450f96009418b937d2a0e2b0207ac8d301e923564d695af14d9234e4698a83065229ea469c8d315ae0ca454a48d396062b9c2f0c5bd08224a941b540f595f22b9457d8a6f15b62a142e080f5083a10d4a058aad062e4a9457b8abf2c3219f42f08acf289a02f454d83b722651786afd83b10bc22bd2461c7f1192522be2888a1290fb0ca459947e98a2227623e4c00902fe15dc6e34785884a127a353c7810e921e244238809108a55bcadf85d88ccf0ad4014449f879a127a09ecb911c02337a08ac7c916ed02de35286a701ee045433380b707da0354128813d2a811cd63c8884f0e6905fe46f817e8a470c8c46a408f8852036404742f588aa080c38e82af248603fc17a880d0a460bea3adc3171a450b3e7718cac811f4c449f785ef011e085a0bfc17f0e7e0b3a347c2b50d1d181622882be8bcf109415789451d6515fe1fe83ef06dd0b3e2eb82cf08ae1d120c5d2cb2be2062a23cc57711890b3e1678478892b01e492644798aee0024188440787a24e7a167c2cf001215dc6ee42cf859e05fe004817e86af111c06c8e3f0dde163c475945d248a08ca167c3570012101c1c885770a0a16c401384231a4613d46a592a70b1e4f3c9228079059e179c6be440787223814403919b0aee14142d880270012101c35884792d822ee223cc50524ce5b0465a44079a02499c5e543918846549a14fc847053d0e067408e5b19f90db67408b5886bb111c15782be86af15dc0048e6917190afe07f94d51a950a7e72d8b6c8383396c6b1417f8aee367207ad62708224a941c082bf1c4100260c0800915e5007e08c8407115d00260c0857f0012014c00f400983820604004812701ea3e7434d817f0c0a1be42e8871d0402171c24a417f8c0a1be47ce85d10a42171c701811d0a8e158c0d1854302fe1efca3284790e360e4414f425b8e02112c1008427079a09f419983370eb6230c990808b037a0484a61825b00520db415a835681eb03d413741c183020704029801f0afd070600487850afe060400f845101fe52cc0e092c306b91e162bf8181170a1fa45fa457f81ea06046c9435d855e533207ac18115e6002407a81270302175c1ae842306ca146c43e95311fee020c638435d824e0d94093835d00a6333cac78b8486bb5b041ae40f5830203d41b296c10afd03d60c080f5001211140c088d311d60f5c3c288db17460c7c5d948db888a23ac1eb87850e1e108ca93872d10721fc466748d383022fd42d9800903022e1446988db1ae6499c0ca878d261a107441d95be91b70f44b0f95cd107246fc66748d38bb22384404936f199d11ce55689b12b1e29ba0c0c18106ca060446e42ef8a36236a0c0c1810ba613d4004418185de060454342ef85de141446e42ef8302239439f88fd08e616c42ec880910760dac1774473801216c40c088e511fa1764404883b0e7e3e7434d84f908e610941b588d288e723f439f85b10bb2202441d836b08e5239e125961c91cb23940c085b111ce2bbc702880910760daa473c18111ca239c557832315cd239e0c088e7100e211c67c86e70012486c39648e58302239246ec0530bae2372472cb0311fa239c4038009101220ec4238cf90dce1114b0082af11ca23ac1e8872c91cb1d5c47248e78b6223f42ec48d3a39e29b20c0c18100a6175c469850711bb146c34888db8d0643ea469c18106ca234a43ec0530bae146c43e48d586522e6a469c5d70302146c029887d8d221f4e6f890fa8e5b211c8cd95491c56064498f468f88964a7227cc42901b2470c3458429055e036445f44959c06068c3e981c6830313e443e80090e5a12540c0832311a62ed20cdc44b040210a415780d902321a3c19d82170122013c07e88b9033505b60bf816d100b03e407e802889f3381446a84f90652201c8cd926718a913e646a84f9100a201a46ace050e5a10cc43e8009100e20448cd87cb2316089c29e819101ce0cec380875b11970c8c1948c148677112c1008429055e036419d84fc8e5b21f427c872d0302232a469c429055e03646f6868f2a6e470a465c3e51a7d231e2c58b42915f0f34129487d89f238142d8880910760dac2638b768fd3103c3f488c72b6a1e040ef8aea900b466c9338d628fd3463420788c703ca56d2330c323168113e600484450cc2108c475952707ae1c543c287e9092a14842e396af0a8602f427c47e99c0a201c404919b1076499c2c58cb089f311b42828e0510121fa434184f88f0b0abc08b46b1855e1ac408b472988465abc95c82508d6303643584661801239a433096c508ce239a330c73f0cc2118c8cd92670e520f44b0f85b7169d1ca62db8b428cc31cfc22282af08ce19841f28b668cc358042314609815a22fa302c57d1b890d0620d86891c02032c3c087850e521eec3d683408bff064499141178846036434796450ddd02d61559508801302d468c85b3022e02d40048365004e03d22bfc053199d0e0e2109526822f045c05a80f50011045e05a8d190b66) (ReplayFast.packedGroup 6 0x2fb22ffc51113b517ae67880e9932e1b242f58a7301d2107c1ec85b30c862f1c2208681123a2d642d4878d10125524aa385d90322039c27f81f503f204dc2ff809301a206fa340cbc70c8603a420f88c50d021ba4414c49f08b91ba6a05892714191a06462940b083e15bc3408a9116b61a5e1998e868d03389c4978cfe8c8716cc0748bcf0c862d7420e96c51a3d190e48e892f118a20a468240e9953e264c20e80e9114e5b1468d40e9932610741ec80e90c861a04b628c928d0311041ec888f2d82142c68985ff9016027c0a785ff03f1190e64e8a1d237e345c4218e5d101503a655084f3133255bc67c86430882107410485b311fe27ec28886a70d2e1764b2c8c911032149c53d8681006a055449280e90dd12a860448a149327264c1ec8b5902e62a94550880b0cad2a9664e85b71a3d264e4c9899902e62a84457c505115d2a862d985d9100e466caa4819118352a7e5d5841b15275b145e24a738e7e17aa50bc51114c5249664680c31419217e27d885d8d6a1aec49f45eb8bd609ba414d40b0342286c73a8d1e8bd71b245e38d090bd629cc3648bc71a1220a420885b32d8a3aec7718d1c9053265c3648a93178e342441485b31d76462c0c88e03065230d2414c5eb105229ca2f5c5b310be06442f5482990ba247420896c516ae218c4148c3090bb23142b78a1710ba2494b5c85b315373aec7714a17865a285a54cc6b52add2a4e684832319292a465ae940b16a51de602f8779041926fe0b381fa9327264c4df4a7b9012201c1eb841f08860ccc24f930716b929ce1948c2a94c706843c549999436015464e49278b6614442ec88071012211c3a489271cb651d467d4927ab5e347a364c9270d9233c44cc8d088f131e2442287f09327015459f46c993260c4c622402d84061db4214802d23525174a6287e50d92085c2048f2926ba5322365ca4303f10cf6365833c948f01545a04a458e7e34fa521d40d2799280e46c941f201d267e22388ea9327280c4cf899314850f161e293f71e51290e501873f1486249c501899f14761094522821b0a222ddc2da85d910120f6496c4a4590de27b41884a4394061cfc4938a1094635b145564a1d8a165b02508ca3b00aa32f2501c99f202609ba4f6c56f1b3526f641d89b595e6162c55749af8ade29ca4d1c7f11379267e49387c913322b9a4ced59b1b3926662238995883e387a4c0c5770ade2c22493c927062e33c236cc75f1c7e1db40b285930db1249e18b8981132a265c4938d210ade348a4cbc7c9158126564a58008932711542ea93ef2622517407b8167024a0264b34499186462d224c7c32319b526361918cd893132e342b78b8a930f002457f41d5a36a55b406a80cf03a9252e4a58177129606c404c81f2930b1bac46b4981865a0c5c19489e4924b0f3437d892492ff01240218130806317447ce86f90d3a068c018497b8c760bf2160c5c12c4e1d84160913292f3111c2fb953d07de0afa4bbc4232c7d17b604c81ef0bd925d60d495f092e71adc86b497187a607da474c8870e89156e4b8855b11d125c625b84c3098a40923facffb03c641c2015c0730fea00aa4b6d06103ba3f924b5d033096240aa4b3c051090525960098e3a92c3026c04a802892b308fc687831318c9255e008818487bf0f7c2d54955836606a40564951a93a098c04c81fa929b01e40fc494bab2a406436941d5824a16442c7823304620fd407d86d303aa053246ec8dd2441251e19c81692a81251618d83091871250e96f941f026104ce27f8132927b0f4c99742699a4a09a463e4937848e059c1b7493581de34921d6d343075917e62fc9594911339fc22c472d855e3ad2302c2af0c091b6606c86d30db206b445d46ff82e208622dfc0d1015a1dfc04981f8804b07fc01240c987a61bfc0fc4025881e10d401287c7111203222c2c5850e59032620785bf086a009489988970f061f14064813f2336002c113493386ee07ea498d58302ea1bfc0fa46058bee1812496c44f2c2124ae049802892530ccca9a49279bce0f6404f91aa924b113c924946d1fa21cea0b3c16702ee00a248fc1912801182637d8453055e25ec1d3811f07da0ce4304491b8646337211fc329062e30e211ec23d047e1eea48cca61034229aa48ac41d08362992488c0b3021d095e12b8028921b51042c5490b8d3224fa484c317061a2aaa2a3c5c30a8d240eb05966491ef0fbc15a8f6891eb094410e47359dc61a6439a48f186460cb44d448ef8d6a4412474d169097e40ca1bad22106ea4332472ca6d15d2058456648dd8cb2485417f48db862e0c4c54b40f596021d0c07a48d591aa031c0628a6491ab268c06589a890f3188c34585fb236103d607a8b008ef304fc3a740f58e7a03d22f0c20108521d1a07ac0f50bc22c3c577832d064626e4a9f8ab48bc32b9c46e8ae701ea2bcc20884351db60c8c41c8845062e0ca442387cb08b20ebc3bc88790bc2049c46d45e1886a0c8c2088edb10720c5c19488450f9611641d7887911aa54fc55485e114f9235654585e115c521e63bc88792c3e2a2ca9f8a7c8ef32b1ca9f8aa681eb2c0c07a877911ba235457247798ef22bb45728a6d098e223c41c8aab108e239454195071d022aea472c847243655c455d47798ef2234e1948a9a8ef3104421a86831db60c8c41c8843108a0c5c19487590f96)))) (q (q (ReplayFast.packedGroup 6 0x16cc1968a9b13550bbe2d48a6d239e1e32116ca83065a26920f8c1f10f9211c42088323146107c639f845d1c72024411685e7067e067422283d70f922604a0582ef06664c1c403856f03e10bbe17785b71551179e3e48a850b6e29f222ec0910f921cfc00485e708ba08bc2828afa8bcf2a14530846114f915b602a8a2c89f713ec2798a9885eb0bd45a2445d883e245422e8ab114ca502c4148aa888bb0cfc0ce84450fe220e441d919b108e1174aa48cf90aaa535c570454b8b6610744c945378a165b021eac7c900120bbc4934353864632c217ac32916510ade56d858b155108b63e4800915ee16dc55841d7a6b24f6c0c1c65f0ad1037e7f582a5214d028618f89fe81230cfc0ce80a101be00242eb809105ea2492048c0090406046421282af0dc211440eb8101020602441a982d5030637b41164183a566060c2f7804d046616642a54091820604040488ded11c5024621282af2cf2571c04841d7840604640eb4091884a0abc228820303ae0404081811b0f723b9c048936681bf037c19f82b7033908be3e4822e81bf1f246f780de845f08bc55a40a1867e067405082b78f7a114410182af084a3d8407f856d10d2035c08c800905ea0bec32d869f0e424ab492185370d5108be3e4875715f5075e157899881bf16cc3a740a18f92002418888db001202841e6833f033a11442eb80df0a36075c081940f2c6a010c117965d09c61c6412c422f8e2a02820ebd63727a1037e00480a1067e067422885d701be040c28d81d70bae00243e48def0a360abc1769599292a254c31d41d789c61c6427340df81420f341eb8009067e06742eb851b03ae26643e482af056a037c08989ad064626a20ebc4510bde08ba050c0a100121f2446d831081431f246f78009067e06742eb80a10202040c28d81d7281e091c15b88e32566179c31d847311aa41241508fde856f5a3cacc41d78f920cfc0ce80a10bae146c0818def056e1ab4b1a889503ae42dc36785b30d2217648258809155a20ec3418722856f175c19f819d0142146c0818009056e0f54acc44e3a43e4dca1ead49525790ade3e48009067e067405085d70a36040c6f786df0db616cc2ec880910760adc1ea851b084a5204acc43d58f9226d215bc2af056e0bc434886691191028619f819d08a20f54271952b0141138e44a87bc87ab1f246f78009067e067422885d707aa146c406862505f64b543cc85d70a361f246f784e3292a0da454e4625855e0ad43128fb501be525408984e3134e4b54807480d8dbe1b6cb47880d05f64b54270480d855e0ad415b826101be19a40898369134d0f563e4833f033a114410185d70022146c1ea8997299e53340898119134e0c7c4d443d58f9200242eb833f033a146c6f782030b660c442ec8807108e0f5408c87bc87ab1b6c00884510bde533440683fd07de0abc15b849f11fe559c1ea866909c6412ca4a90b68c7b1b6c31e49a385420a9486b4121a64204824ccc45129aa08ba312c3fd07de18924cbc3fd07de555a312c6251f411a2636f86db0e0e1a22492d543124924ae2eb9543067e06742eb8925a7261d120ebd635277504260eb810891ff2aa472d8ab491b715bc2ba8af08ccf199ca6648a5853243e2448c4190b6a083224fd2d5093e0bfa3dec7c90b6623f43a7c5d9137a202239ac9e91cb627e2344c11f1e5118ee4d38325151d127e17d91d523a6196431d43d5988654521e2c07b078905e60bc8216859717d42f88704833b1b242f5817f0d121cd439f83d70596110c19983d50f7a14b43a7843d033a107c7028afb08ba127c53847bd8f7a107c4c0845d093e26ba3deca8d14c21ef454443d587220b2e165874f07aa1074b6282ee8e9f2a3401b8a84859738e42b782ca833b201c404919b260e1d241128227112229e40cf819d0e9d0b2e1658a888e6b15dc0bf468982fe17ac2bb88da8b532a0c7718ad688e32aacb60850515c90f5653c873514d50bbe56d940b15f50b2e56f940b161107c63e48e0515e906063e48afe82ff17ac36488a5027a30040c0817f083e23148e483f507aa1124743892503e2381401b88090b522e620f8c5b3004e374c3de8dcc82ff249c0bf80370e7e2c320c0c5eb027a0c3466d417b8b16106c34482ca827b17ac17788a502f606041ea841f11fe04f49e5818100a610f42d885d70a0a3814b2c880706b2466c112819110ca07e209ec18107aa11c40f8813c88e316c4238413d806e38144048749027923fe39f88a4919f37c441d8e2113450bbe452817b0bd61b24177873f006e39a459342ef914a05ec0c083d5124a07c434885d70a0a0bba0bdc8a500120f5449585eb132e233c0bd880b1bcd233e39f83d503e223fa013cb890d32009c98688cf03223afa47fcb851b9623fc6e241f1a03205ccab680cf01aa09443bf809303e1265e49585eb0b66394c52544718d22175c1b2851b08e21f4a4c9c6a7041924ae3648bf49083026449547ad858607e2165c83910821eec3d6832f24120b2a493c7c915ed09fe8fe827e924b2474462418f883a063a48fc5b50b5e2c82452c8a50bd60c5c6ce48a58bd60c5c45247e98bb238143f4490b86462812452c5eb0d922f8c004890b07c22292485c0530b66394c4ff85b7147123fe27995708dd320e4421919b0eb2089448f85268d031a1420d890a8c870c4c62f450b8a16) (q (ReplayFast.packedGroup 6 0x20241de92850bb10f2608f83370642328a1c4ccdf063631fa1a9c35301ba2ddc704830486a70d4c22b80dd16aa271a1a9c0dd056f262c18240dd81ba0adc1a9845707f90d4e15b80dd1b36221c18b8d20856f037444386c92bf6037444382b681bb0d4c1c480dd079e0b7e22682de81bb0d4c06e8d9b07f634821c4c3c906a603741c48e091baa03741e48dd91b8a35ec2da843b0dd6396c46b8e4f10950e2620f8d9b0d9237641c483b11af50e26ac983f5036256542da8783029e55d41c481f2883f1b246cd841f19c20c24694441f9bb235ec1e3ce5b23260f1a1e4c0dd17150d4e06e811f131611746a580ff0bee06441a985b51aaa04e409884ff017a17648f8877686a72d8c5ca8b6f17260cc480683b3166d037606e86c92bf60d4a1c4c0990da50d4e15b80dd8b5e117407f835301ba15bc1e481392b6e13fcac640dd86a6262c2fb80dd0ade0e24adb87490f8e0f1c6be435393160d4a1fec73f1b350d06155843706810f864238e5b1af50f267048389823e355a06ec56f1b420f244ce811f0712364c65e881f1ac6037468443c9931636721c4c6c91316350a1a9c56f17190cde08f8a20860b15bc18842df835e07e4424809906721b5a167d35d0cf10ade5ac830d1691091e1c48e5a841f201c40488471076396c15b417b9cb628b208fc17b067e047c16f417b82f60cfc08f817f0d920244453856f176d05ee04882cf25620cfc04882cf02e6109c08f80e9087a07fc1ec817f060a0aac2ba856f041e245cab69683017a05ec04f8dae841f0c14123833f059e047c0bf854f041e0cfc0bf80e9064615bc7298a3c860b091c167833f01220f6408f817f0aea15bc18289172d06027c6644305867e047c0bf856f059e153c0748305041f37ac107430589160c545034247867e0244167811f01d20f6439f8929061a091a167c5b3067e047c16782df861a03a2167c33f023e03a4048817f0a9e0b3c39f831706090b3e16782df04dd0c16453848a85bf0ccc19f8091023e05fc2a7841f1d0e15bc27d83c916950b3e123833f023e05fc048873f114e15bc2a7848b153632ca123c33f023e05fc04888a70a9e1a3c27d422da33607fc113823d0ef1083e1b285350622201c8cd8ee306a60c44771856d059d047e04888a7045a047c048820f048e0f8419b8323176e15bc5dc4247845a047c123826186460cb44e74247845a047c048820f0b6604841ec8173084e091c8da873f0dde16442c78305295607ec60d92f3005e0b7c34a826112c61fa2130c9cf175e2ef42888940848f2ec402a89d6823f02441078247023e0484191826107fa237c65743fd812246d42d68a9a84c3237c669425b8d0632ba090c173084e0804199844b0242378a08fc2470646091c048820f02e6047c1f0825b0b6609842c2880704fb0d942ec4261865a282a123c091041e0f640b9842704c255b406780d51f1a091c04981fa84c3024410792b102e6098439f811f062209f41fe856f00aa28f21fec9ff142e32b213ec4530e3a0f640b9842704020ccc13e8de3298618f2130c091041e08b4958826106220ff418289630ade17642888a3c87fb083c116809109160c161ec81730dde553cb40892903a21d52130ca110122083c12d83d902e6109c2eb91b50dde11143aa85910b1e52ac0fd8191005e0ff49798041060a1a5498691d306ca146c130878b0d46316a36dc68319ad1a76403919b1dc6358a347c56f281632ca27dcce30ade339a245ccbf0ade330217ace05199d083e36f820f045a2ed2107c6df0122083cab582f4841f122c36f86db0b66024420e820f09f61a3c42f8ce28d1f10cc2d984f310c615ec347966510120ebc2ec86bb0d6a388439986e9013e333227dca0709f6282a107c41d09161b7c36d85b305c20244ab58cc5120e32fc353854b031e083c0af81550cd10b3e1678cc089171b7c5a486df0db616cc04883370916336404883d90866063c2b7857b2316064434788090bb21b8466586bb013e1ba4710468f883a1d2441d93990419122e503856f0af60f6452a868f14010cde36f80912ad632f208fc3d9066e1be47ce869d0d36047c245951d0e351b7e04886df0bae55ac3a246df8e7e0c8c36f46e187b21be47ce868f0ad21a7424d81f88dbf02441ec8d9b0ade15ec6c6868f1b391b6e36d85b300aa2d2419686df0e7e32f236fc33f0122074c20e85110bb2201c404919b0e9220ec29391ad0a66244c67195490ef2551a36dc22d00aa2ed2347c3370df23e74920811e8cd3552400595468ccf068444b463ba6b24c6432a84e683074d640c193188c4b0ccca31820702cd16a603994fe8aff0cb44f14207840e1a3a238d56d2d02553c0e8445d9a9606b40d385f701fe114404c8666845b1144048822d07b246bc34493ef0202040c0b383710afe1174a6e871b0dee1cdc9ed82fc88bb08b49f7809107b2040408189be845b08b413742ef9b32396c6b0422d88a2472404841f1918e2daa048c1f1067e067400f85a903e20cfc0ce822d0f921094048892b0b6623f42ec88071012466c17784f90bc217ec34d8e8e85df20ec2d9800908ba0bbc1b5918b1dc611c448c45e7834214143c545a9867e119c0ce4471898e2b6a22ed1cf14e908b60f8833f033a007c116436b86d62a12116c33f033a07c423388c50f9202442d9822d08ba2b5c50b89ac88bb) (ReplayFast.packedGroup 6 0x6ac0c680492bf6027c2d783670fe220e48cd822901ce04c21b3cb7306ce2cf2099c57b2bf62e0a027c05d17fe0174007811d093a15ec1fd809f07b6202c08f84370356063402781330d221a14ab18465174504ce02e891f023a12740078b210af60f6c2308b1b10162c640a7835b07662c4208ec4bb093a104c007805d023e2624afd85b3023a04cc50e8dba826715d46d9411d813e0f6c08e880b03f2053c0c881a9031a012410687810e92466c40482230bb2039c09944bb80ba1274342800f07b6047c25d8c070aea0fec04f880b29de2e9c3488464897712ec2b7956317f112ee591856f16411276007811f16c20f6c3f88a1d10861d64448814f10163522245c30b1071118649e8e0b269e027c90a445d861a2e7221bc3db03f1107e21183fd87b64a9a1fdcb1b2bf62fba08ec3db1016027cb2481f902820742007c11d001e32f208ec5b702390f862aa9520823b364c007c323023a003c2088ccf059e381440887cb2b6a0ef42bf400f91be0fec0078323023e32842d983fd013e0f8466886d5097624f465743fd8646003c14f8cc70af633421fdc8df023e104408e8323001e328466982c10ade32bc1d48cd087c305d473d83e1269211ec067877e87d3587c41c43e182ea148410d934903ea07cc1f680cf012617b214fc1750a420a7c9a443cf82ea39ec9a4804d019e20f43bf8556879315bc4ee43a987a624c21c4c575146d0e1e2d9885c86a71c6485c4341979239442f5430991562f1a08ac5b52cb2176421e88090e920c82007c3090b6a003c1878114864317acadb8d0a8613003c5bb42f5911e2762007c991001e04740738433044e1e348cd87c50646047c3be8ca2855706a44a3420397ae3a042f541638a0e080a0b0c84b0f1a0c2208ac5d910121d2408a4153885e0582007c00f02c60aac0a98cbc85572ddc0b1c00f065a242a0a9c0891475003e0078163197a11846c94035806a054c41c919b03fe110411e866883ef0f4c0d981f682c7003c5bb413f86460d4a02fc6fb00f9003e08e82ab0a5a074c4c885b50646003c20785b5023e175c17a8807101220448cd87490f96462c8c696572b6a06440a78345017a0ebc26885150cae017a007c11f19421414702965b100e20248cd8749001e462a02fd0b7283e04d2007c05f023e1984482918d2cae00d409f8163015e003a182c05d17690aae15583051b350c2e8cd88470613183caa4430585562ddc08f95fb1a7d0b3e08f8ca282c3103c198816085830ec433342ab93220aac19195fb19b10aae08f88ca823b0174291410380ba2c7a070c74912761dda03ec3d30752112c4ba802880bb07c439f805d060e07c403e80e102ea0924ac1804d0239038602e83650bae146c155810300fa040406081f101c20924023811d8a921c1c08e8f2881c3017434880e102461f4a08ac1151b250aae9f781f0853f05d42e392e30a8a1b7499e4203893a17620f8c07d0bae07c4713874483e301741b285d70a36047c13785b307b61a440f885d921aa43ec40492bf072907c62d9805d06ca047c4e385d9148e202441d895f2bfa2d1a02ec05d26224fbc07b81250132221c03e84af023e4c440d384550baa51748d793ef0e3a080c39f822b08560b3ca38405d83e2017403e80dd05be35d46c482ab058107c60f882ab00ba0b7c14f8d7305831b2420b964319f90a7e65c888f1af107c602e807d095e0b7c5b981f1053e20e202ec07d01ba017415586c9095e2e341608417060a334cb218c98860b10ec0fe86c9082e0cc4182858b1072211c4768732860b1f0468e42c183fa339c6e983411a610aae2eb89790e89017602e86c9082e16cc1608e5b109620ec393843b06621a0c364841700fa12bc41d830503fa0fa446182ab199d0c16afe87f1168d0b0602e8cdf061a349a02ec05d05810b7e2fb82de81bb148430380dc80bb0c141988e5b109a1ecc42587490dd610ec03e84f51a9603fc02e845d0b3606440d68803070e0ebc1d9897903f608ac0a782b5017602f462e8b2f0b6210541084305823e1b244bc8ca3064634fa16fc3d305bd0b0666f8979064636820b0c3b10581037629085f880fb037403e81610e7e0d941828d9b0eae0cb45034305949a33441908d9480fb01f406e84550baa517498881a727de1b4c0b882510dde058418283fb1b350c1603e805d1a42058606e873f02c221bc2b78d231b3a0c2466d42b789fe04ea0b0c0dd10de221c18240dd80fa03743b3898d1b35037606e8161056e15bc188807d2b2a564c1f58f650b22566c704881f0d924b9437387630e610ade06e82b682c303740b083891c12262c5208cc5061634421c4c0dd0609058606e856f0622262cb4284572cd9037603e808702c233646ea807d02c203746ec87f107c220e20b0c07d00ba1b24043856f02c21d946ee4353916a32520b0c05d010e348a06ec05d23521a9422683d30b1e21241f6833911e9017627a8d4b01fe163c2cd81ad034e094402e86ff005101f60b0807d07fa01f406e82f1865a0c8c503407d86a605849f7811f1c12115437c807d08564b9417891af01090d4e06e830482c30d4c0b08389011233621c4c16101ba294a1a9cb8b02c303742d7835302c20e24adb8749101215bc2ec83111c121f6a1c4c389023e382469f4389823e15bc6ab416186a616bc06e8389079256dc0b087490f06))) (q (ReplayFast.packedGroup 6 0x145432b85d92cb204f440480e701c217aa078c00b00ba1cfc21083fd021a54f41ed80270b6a0c2408a82f507f6053c2ec80f1101104562eb850b0a2a43f2078c83b0e92107471082110cfa02f4a15405d804e16d409a830f0bb2202441d80f1001601748e78425098e1f9a078c00b00ba04d401385b5061e176440487491076473c9298527235a109422e405d826a088c1878027083a04d402e85b503fa00d408885d9022a201c404919b0e920c8421e80ef01e2089411e84ce844708b409a8359061e009c04f813500ba16d400585d9100e20248cd87491076149c40c91ad029e02f436796890a9211ec6d082231ac61e2c77181911c063672111c2ab12e207dc0c8802906c2088c07380ba86b304d402e80270b6a11041ac422d826a08b46c6857b1b3508b601385b5026a14042ec880910761d242eb8de7235a149c367814f0a9248e428a90b7069634fa09ac05d04de10c4005822d08a60abc01385b50bae596c2ec80e7100e2024408955523361d243e5918b2cae46349408191017a053c1d784d10a2a04d4049860927b908b61168657013e0c5c013843309fe16d42f584190b6a1aecb0c422d804e16d40e9822d0bb110c62828430845b20243a4918d100e466c8c5883b0866103c2da8437235a14cc1164431865231c21e2c6991b41069e7028bd080bb002c02e860517c6009c207800b00ba1814b628bf480bb09bc02e8be3062e2f1a02ec00b27de4c4443791af01ee03ec0d38125015a026409d805d262204941e285d70a2a122c060822b08f6216438b854880bb026409d84ff001601742eb8515004e16d42ec8027082a2024231883b2bfa10c2245c9ed1b39118e013880910221d243e5918d08b2053c1d7880a88bb50b477742b7817a0ada21bc41510123c0c40844199072210c8cd8759044e22c43bb43fb8a0a2fd21acc30f24c20d3e34c8d08827b0d64b2c411782620b6404c8262804f0d3c0058027123a0f6c47583f7022d009e013813d069e1cfc1fd84172c862e42013c00b069e0f6c210953d0e7e0fec58e85b3004d0fee1fd8b58827b2d84005834f08420fec1ed845b07ea04f4743898887f7002c3b5834f80160fec48e834f1a7e0d6e1f28d92869f0fec00580d91c7e16b4396834f0bae2054282965b01ce0d6a1b3c8df1aa10d3e1fd800b01b210a410b814f0e5a1b641cf8367062e002c905834e87f72ddc46f887c870f10442d9838709ee32421b3c3170bd50d3e5e48e510daa15bc41f8bcb0f5e24f41a78bbe86b704c44328136848f1bac123433d8796189219bc44b2afd0c162dc835a83371cb40cd408f8db2023a17ac3db10150b3e6f780f484ff23f407a425b88464a9a09ec54f0279083621093ca833b16cc07a418f8bd633d201ac2bd006905fe19f819c82970cfc0bf413382960cf2074c33f01d102260e987c880bb1814364400f8a0e5634a3a400b806a003c0058e2700ba047c1068e0510121d24467947507ca2d0202ec1330112017404f800f006a047c106818f08c6466caa48191086d083601a8cce80bb003c39f805c831f0f94655405d823e00d402e800f0016389c1068691031e175c32b85150bb243ec40386db07b6435418589f50ea221ec12d420d975a2c4c5d984152d89063e2da85b1168d022602e8bb5006b00d4044410389161fc2044c3652d8100d60c784190b6a003c1ed80351016053c3c4820c806b063c04480351be65b0201ac1330222040c08f818f0b6a106418f8a1d188200d4637418f801e002c713831f166905a609693dc820701740b4810301120bd2081c00f0016389c0814169801e002c02e811f07b6047429b809f0486202c0fc8169031e1174a02849525c1063e40285970271012614d91a50051002e005804919b1057e283958c80170124005815f059e003c1ed8423254e063c20b96431929063e3b28c9282bf0124007873f19bd002e024827f001657ec5a4415587de543a005c11f168216bc00589fd0a223a12005c11f120a003c088800b0e7e32aa005c4f3031e10742d7854b1d021a9caa3954902aa057c005881884ff0c14024c05504fe0124529427f84fe012402a800f066e108c08f963f149614144f885d711cd09fe02a811f00922884afd89c682671cfc007411da9de507c0fd40b58f5a07ea027c09f0f5a202a024c05d001e012439f804f07b616cc21192a70265013e2b78049001e0f6c027880b02e2059404f86910b66108c953811f023a0d9c05a83fb0f4e24f406791ed0b22163c13f89770d0a1a04b568c3287f7012400785b3009e15bc39f842307b64a9c08e8367016a104c3a888ed127d02d60ff8413001e0f6c405817102ca027c3488423254e1cfc08f86850fe220e41fd87a7127a033c8f685910b1e09fc4bb96ad18b630ec21c80b487f7003c39f8ddc86cf003c024873f08460f6c953805d0fe220e44238c051d022f1a027c05d001e012439f811f08460f6c953804f0b6604ce08e841302660d9c3408d2086cf0c34696413397ee302cb218bc8823b0c342f5404f8af6013c2d9811d02660f943408d1282670f946d8411d97d62fcc01b8bc2809f351c2f580371a9d0126024804f093a003c08883db0e7e16cc5c5811d1016053c3c48890823b104c50e8dbf006b1a143f8854b0d0200d46b74049809e047424e800f023e0f6c39f84610266202c75f814f0322) (q (ReplayFast.packedGroup 6 0x1d9c01a4057942a0026044800900ae017c05b89b280bf017c004843f005a009cb4c83650ede498202fc319016e00d4047856f14a6017c4d9408f918a00b40f889b28013022401a86c901d203c400480ef065a00b40478a58801300d4364833f005a023c00483110ade047c20b85b302be0f6c0b185110bb220243a4883b1152149c22e872482c700b41f28b8882bf00d4364802d011e052e19f820681df00b404780ef1481047e016808f0b663744260800f172903c6078802d011e29e457d8163137103c601685b50b622e22077c02d011e2dfcb378d990b6a057c3bb40e981d2017c02e40e9806a1b24016808f00120c442b783e51ba100d605b803480bb00b45814059a81610a413f80d302ea289c155874b03ee0a6c1c44037841e2dda01ac059005a022401b803500ba2ff45e78a8d2b5e0c5c5938e2717d1017602b80890bd629fc5e284a9065a2c547138bc080b300b401b80350fb21fa44038809108e20ec02e80e900b2301202ec02d04060174740834080bb00b41f28bfc806f00d401689e113a200dc4ec4035806a03a443980e9029603bc02e940b006e03c2081c02d04dd03c608f8091084a1a5c515405d812203bc0168a512d8a107420889cb1c4e0172077c11f057a052c074809101e23a0434c884b109e4c343c88191033e551c2b780ef10d60e1c2678a3d0eaa2722078c14b005a15bc52e4035801200d443988af0b660c442ec8807061617ac01683e51a3d00d601a85eb07ca284a01ac2070012295401680f1006a040c10f87df10c215bc740930d149a212c1f0819f1c4e03bc26789c4843f00dc103c02d14a20f945124103862e0172078c089005a26e401b89b080bb00b45208a39006e283a029c4290e96470a016c053005a047c048810300b903861b2853480bb014c016809101e21c7408f84532486038439f805d118a0d9429a832d101220ec403919b02fe3b8c19489cc82ff3c7c51540f180a600b408f809101e2040e1ec8689049103c638e8053005a047c22992430122038439f805d0b66040c0788be282071f6c2ec40f180ba1a7446240e1884a0f2c103833d06664d54a31825680ab0ca419689e6805b0154016836680ab00b45224053805a17ac18b802d0e7e014c013817f1a7d014e39f802d0d9216cc5f1802d0bd6394c190402d81120384016888700a500b602a802d01e1038602a832d005a26ca02ac103005b014c02a91af005a16d439f805d07ca0cb41b285d9086e10bc515402d8e7e0174016832d138d015639f835a80a702dc0298055065a0d7202ac32d0b66015401689c680ab219c13e40538e7e014c07088c500162aac02a89ac80a71cfc070873f005a175c2d9830f0a36014c2ec823d07ca0f4c4048b75257e4352029c3e517c216cc1ac83e50a22298c6b0402d816e087c1968053005a02244d9413387ca26c202fd20b0015014e029821f00be0984005821f11e210341df88bd112e117c188405f80a6087c206833f085237b404483650b661764404883b0e4a1b3c1b0835d06d60c5413f8a9301a64b8c2f0805f02650d861b285b30bb220443e5840d2b6a0ef41f28c7086bb0f944ec405386ba014c10f832d0646002c4d4857d140d0d76188821f0ade0cb4286421f816e002410f43218e7e28ea10fc73f043e0c44016857715cd00b622a85d5067e1c74005877b0059087e39f823d0e7e0c842e3833f001605d421485b31bda087c1ac87db01a60d742ec85e1101220ec02f813325c6105c8fd423d811208f21aec3e517c2394c683435987ca28e21a8c56f14790c8639f800909150c260738eea80130024029800a85eb00340b6833a849348bc12442b78a5e437213fc5c71819092e03681c88463281c12589f2845f4b7ca7782188447104c12583c106a1083e4728181102d082e09282308303055c0ad8b78827b4ef424c813580ee04c2081c73f15cd03c618b8ac081c3009c57340b7811e1cfc070408f804e03c4013809101120674070808f027a111405b8acf15aa179c7028acb100e0f44ae940b78112009c05b80e1027a040c211825b2a4e1ac409a410381c2023c044802707ca29bc08195cd155904f60138091011204f45678ad5006e17aa09ec089004e02dc0138089011e082c070813d0302083c1c883d4841f009c0448037041504f6047802701120674088803710fe1a64ab88681261a212c0cf84d707c104d607083af011e02240138135156a0c7c8fc41358112323c54a831f15510386013808915ce009c11180910112237c567408f804e0224543808f026a023c39f8027011209fc070819d0416176440388471d0202de1f28afa811f009c0448a87056e023c27a858f1c7e221c013808904fe06744c3822f0bb2083c05b813c811f009c04480e1056e002413785d526221154a2e820b011e242215bc0270122022415b8acd14d22b3c20796c4856f009c0448223047b0f94572422d87ca29ba111c02701120f94469420b87ca2afa0c0ca6f14ce00dc53c413d8112002457e856f15fd023e3af808f028204f4128875f0852169405f8516827b17544964135804e1ef408ac38306b903c6004818081c305fc3648a80804f002c02e842107b6116c21680270b6a03c4070809f05ea07e40a78191044a1e348cd8749100e082c15b85d881c303c402e800b08420f6c22d842d0bae0ff410680270b6a) (ReplayFast.packedGroup 6 0x860b183d32a461cf42e2800f00421464024869111ee08bc0509639258e4a6c09181059be206d2050c3d3089606b417d830123aa474ca8186e50e360e840fa81f902e20292024c02102c60f4c007844b085202ac0d9819c8043069c0b183d3001e112ca91873d0b8a153c10081af11ee008497c94e902e205941f6840b07e60124a31822f00ae039c91184e30142076c09181e9074e1b9c1968be319f2041442541db8896176c2d586c7074e06441968be304521e34082c83b0fce39442c58cbe81430f4ca31952324460124348844b1be202840f885df0b32076c0fb81050cd61c6c373955b109620ec72887270b7a2932082c3d30896041424382b909c20bdc0f483a283ef1bd436641db8e26076a0f8c5db0b561b1c1d38e43036b11944f84057889602ec17d83010cee25f2010c1630b8a003c1e981af11ee069c22595230e7a153c10096812a9e4abc117955305f6127c34a91d524c6474c1a4852b0dca1c842d585db00420cb402b841717c624fc2de870280af015c7288839108e55bc3418be08043003c22582fb0d22153c1008df1014210d4399884b107606d4109839b0042383c7288230836b07ec70e85e306960d148ae40a1814227aa0d7c0ab23221db4069801d0091069e0b181a7006b1cf401a832d1b4106b622582732686518a01ac0351481069e1e9800f089610a405591910eda034c00e81b3009206760da81f882c7003c20f813282c3002462c8c8b121a31d20afc009085e003c78f88390646466c42387b11412396c157877b14be277c22981a102975684ade83848267016408cc32d0111003e00781192af633c408c87430266046400783152af634fa099c1192af6003c510411fa8821c9208cc009001e02dc37980888207002437940b78012356202bc6850d063342007c00f00ae02dc132830681e3449c11980ef87d63d9205bc057001e0cfc05b400f8012003c69240ed8012375a074c00919b9003e18b800900ae03843a28e27001e03a402e8e5b109620ecb1240e98012362c3b28d82801f0f6c0d7800e81c3002439f8d9e818700246bf40b7a742173c21480ab2322482c3b680d30a3200740d6820b05361f9403b81f90e322302048c0091805015e02b832d142a0c5c02bc0910e863424048874300ae024420b873d17d2590c5f0405781221d0c02b80910e7a4edc6d040a38d0a1a0c65d40578122015c3a18a0e80af02443a18091082e015cb218a38812300240488be7179a389c39f8c090eca3042048c0090122343c713873f1a5634cc7288839108e396c4978d02812300240488e271b3d0246004809101da105c02c873f0146394441c919b2b4224bc6c596431aed028e0048de52c86373a048c009082e28fc50c8e270e7e296c52f86d50b72544c740408f80123492044c00914ad017e52c850f1b7101760048dde80b300246cf40578e7a2902016c0791c51009e1d98c8e801f46a42c786cb23d9002e1f582328013002c04880092ad6040a005c0b70016015c02c83f9001e030c650400b80ae01641fc800b001e11e4567400b8206003c004800b084200b4a9e8027239e573440481a6804f003c081800b08420024016953d0b66009c4e085e9162d00b60818009001610842d9800f004e00b4512854116cd01660078a2080af003c01389c106562cb2007c0b7001e015c02c84a9011206740138009059e11cc2ec832d10125af411e4059801e022409940578112009c116400f80ae16d40058009001e0164081400f80ae003c005800902061084ae6953d06b9003e02b85b50016009c0048207001e03bc02cc4210a81003e2da800f005a0c9c63b4057801600243b58059065a015a02cc027138d015e0138b76806b0c8c50540278112017402c8057004e024401a8111118a144402f8acb0b6610ec4c2405f806a04444628057004e14440ce85d9100e211c72d83e515b5016601a832d00b20176013819d006a0444167874e80b3009c01a8111059e067402b80910012016456683d111c2267c540405980120abc013819d00ae00d408882cf0bb2201c225823d07a258044cf83e51509015e02e8027806a015c196800900161dec02f851100b2009a02fc5b10fb2389c5f04027804e0024005877b005a176440388470ed62f6202cc00900161dec4978be280af00d42d980570016002401685d70a2223843a24057865a00b402b892f1b41015e013800b00121dac0168d991ad6141c5314035816e26cc10080090016009c3bd876b006a015c02c843500be274c08c85b313aa1bac2ff88d680bf009c02b80090402002c3bd876b006a0e1c02cca1f13ae0464a058a2680af0024005876b006a009c3bd8201005a28944f081190b6628d40d087ef0f1500d60a5800900161dec0138035086a0f1c02b85b300b22754004800b0ef6009c01a840d067e052c02b85b3085205d4157816110761c9c392867d0d9e123c16b4059801610a413f80d31bda05d42e38009055601f405186e703ee235c04b88b280af009c1e48027078e10d420680090ade28bc1e98889077a27ca01ac14b0012002c3bd802706a201644eb400981120022013c00b004e2312004c0091582017c08180b7011e015c1ed8511006a1b242eb851b01c243544038809108e4afc1b6408f801200d4364802d16ba286c3f785b50bb220243a4880f1a3d017e08180091582))))) (q (q (q (ReplayFast.packedGroup 6 0x246de433380122c1a193c0091b490c860048d2a862b0024672430f8012376a185c0091b810c260048da8860b00245f8430180122c92178c00917f50bbe0048bd4859f00245f342c180122bb215ec0091b2d0ae60048d8e855b002465442ab8012354a14dc00914450a3e0048ad284ff00246ad427d80123512137c0091ab909b60048ae284c300245874257801229da124c009196d08fe0048bba847b00246614231801223e2116c009154508ae0048c86844f0024625421f801230e210dc0091849084e0048ba88417002462c420780123192101c00916f907de0048b8683e300245b241db8012322a0e8c009190507060048b3a836b002463a41b3801226da0d7c0091a1d06b60048b00834f002452f419f801234ca0cec00919d105fe0048dc282f701ac7bc4173855e57648e1408b8e3e1c84045415faca60eec513415d87d650a20a5c5c51d9903be02c80cd8012057c01280ef019a2d946ad8bd51a7256b41a640cd81de00940af80cd001210445cb8b2505822dc208fc1a123361ec40a540cd8012057c01280ef2b5a0024088962d1efa033400481112c5a0af40588c02819b00247be80cd07620c8c65b40cd80120c8c5dd80b18b821044940913311361d843e287c70cfe1a0c3a4852702ba0d0c3dd80b1019a1da418b82ac81df00240128d59001200940778329167503be004802502be0f4c08f86fb02e6058c22780ef077a4afc5d482750f1a0c22077c3d3082203bc04841738012057c0128163171e0af418b800920ca04445e68d2f124605cc1de8c3882e7002420888972502067c3e287c7099e466c49a822682c7002448d415f823e00944438121801208fa08fc0250e89042e0048c111d022f32077c8970c92240a055c009171d017e0048c7c804b1cf4191802480af3464a838bf4804b02ac0128ddd19b6015c085831701de355c08f83b100be375202bc05702171d6ca838c0080af103c18b80ef00ae371c6be92a51e3d03be21a88ed19e62144ab740a1a9ce12649de964903e50096012832918fd0096055802505be541c1c09507109620ec78f8814804b02845da88cb062e044460f83bd004a333a050c0a106522e92050d40b0142042c077811f823e57ec6e2411f862e044401283bd18aa486c3c095b718f1042ea0580ef00ae0ca462a40ef862e044406383bd004a2052063c317186502861948c4480af0f4c22582ab275e015c1398013014102ae1948b34814302641154057855e20140d680ad00ae00a2042c44b09f901f6402813880bf16ec4424055927a134c9a7405380123cf2024c00f062256540779592806b00246db4027aa7650aa010c00f06221db4013800f062220d43a2800f06220084024877b055e1db421485d108a63e74042889d0ace4c543bf80350f4101263b684290e0206dc03e885301a60872010c00f0622008437c876d0e8a009e2e292e70156006c00e87d50a31008600783110f2e042c00783110eda10a43d0877f0ad2562c429918f00424c54038800f062214649738fe1004d00d61578429001e0c447ce9289255e1a6c28e8052804f002450c8317147d00860b881651175003e00780212ad600840b9800f07b2009cab691b50b1e00d42289524806b009c01083d9001e04840b9854f08e207d2013c009004255ec37980090042003c3bd83d9024255ec51f89df149e28cc20885bd0342009c52f811f0d9e39cc4fb832f076e4032013c009004255ec0078a3f024228cc527842704021d1c19789f7076e057a010c1630e86009c0108054804f34fc010c1630e8600840b185c5001e009c38a803511ee01240ba821b2b0615241f5954f009a017a024c16300421cf4050832d009102860b1873d004206ca01ac0212416028401a404980920ca439a40a1835e0cb4024817a806b058c2e28429231e053c90580210e7a05fc6d0402782c600842a78027006a182c0ce80a1034e031c0a7832d0369031e06392f8836b06d41d8830505e106d651785711451069e0d38839108e396c6af85711ac906760ba9583018f553c06340a182c600d4013873d04da0282063d2f903ea5a040e840a19b22369c5208cc51b32143c20b846f018e21b201ac1630b8a003c01388f700421cf405081b3006a10d40da8097033a1a540e082ff01de0bf20e0d319121e17f42f8865f0e7106d600781fb03f205c40b281b5086a153c0ce81d10d2a16a201ac163004e00d20dac11b1b0d06ce6d081af835e0702050c21b2b06090c1f5954f00bf4b1ca66402782c6008439e85c5001e0a1421480ab2416463c0a780a100be01bc0358027116e05fc0ce869505fd0676399832d009105fe196819c804f058c8c880bd2416003c14280210e7a36840138417034e20e44238e5b05de0a3c284886c80bf058c90580a1232202f4055800f050a008439e81f9036622dc0c885a90d2a017c399884b109a20ec3d995ef065a05fa02fc05f036906ce0fc8163015601cc00782af004253542d4842d0d2a06ca0dac40d065a29245288e1914b906ce0b1920b0e7a368439981af909620ec0d3d5fd0fcd02860b1873d0eda02ac04b81f900f6003c214882f0141067651a8709060a2972013ca2713d6009c4eb40a1855e0b5cadc85a88043003c0b181a70042560c1e9817503ea06442e2920b11ee112ca9195530d2a4c349ff4049909620ec728832913e5) (ReplayFast.packedGroup 6 0x118a245c74301210fa61f48e20888311049914479863e0e22238c74308e111ce34295c488e3017c95384210d220f248cb844b07da0e9417b894308e10a6614c8295054644ba238d0bb052a436214cd1590532448a1d6c21b045a0704ad58226841f112c1d64103820602da0c0c20f03022d7a237c1e521a511961dc83bf0691104e13e83270f3e0d021ded5fb04ae1e7c1a540fb86ce03ec19043658a62104a155c2bd05560ec41a2430f84fa080cafd8326822b045406583fa84230a3c1de822c822b23a4065c0cb048a045407440cb805a02ac10880cb01850846108830d011d08460938887061e58ac02e40cba37e210c3ac85c1083a119404791970bee02dc0d681570422032c1b24465a37e20e44238e8108c71cfc02e445f813e144c09d445d8d3255c498694f909e2212a22dc4351865115685b867b2c464042223c447098a130c255902c888f25ac26484b322e910fe1e1805e886b1a6463f4409a20a3ff4a0a90f48803426c0ef90da87bf1a0c6c943cd8b2250fa1e2c52126d90e1e41892dd15990dcea4a8373070318b421a43578e1e1cea1a7c96d03c607647f3433d9b961a6468c4325869e0f1468843198da6449a16fc40307bd0afe2c993c28577214c97342a78562034405d84eb0a3d0a6e38a854884d302b43554221844208f4132c31706d90936156819d07120c547578248848b023c189805e82c7058c02c4221861a0c8c0d741d1a3021ae48be41bb8376074439f888707f505c60b880ee83a306ec0e882df2a7a0fbc2108447057e0876104836d063e087a104c313061a086a0e8c745037706ec02b831303a107360e6803483ab0a9c2e785c5080205c4369898283a31d0c62f41cd8e8636340ddc31700ad021e889887680af1d0c012d50700ae348401280f501ba021ca838d230af2345206ec5cf1c35021ea838d09004a015c07a95072b3633f4a83808701ba3484a8387eb16b10376a8387ed0f8e186c6904087a5d2348202bc02501ea06ec02b873d010e0374a83959b2d2233f41dc8e2f16b106ee04380dd2b36541c3628cfd0f3e33c206ed5071a45021e01295070ae62b0202bd5071a11009639e95071a4e015ca91950719fa541c01287431a120374691808712962d6467883b11c290376a8387431a12548c1c08f2310950096a8381bb0b86037425787431cae379c0128d088377541c69040578442015a083c72b08ae041c5a481bb039a075471c80f5062e1d14a838c990ae6325a0e6c4270e56115c3a285c52c9e3d946c34107820e06ee0dd8bb5062e0f341948c132c3e20e478f8c1c8377336c1948c1728162e6a083c1070376073466d8317191a396c425883b1e3e324a0e6d5070652086a083c10703760734a8380e8839b3a0464a41bb865215fa083c3cd0412212c41d8e21062e0ca419689e3020e541c21f40b5825202d20d9d3db129a4c620d3c683199d06663868e94831f040c044416187fa24fa08dc5f11d71041e34286831925040608081e703ca3f8a080cfeb03c6418a07fc6850db503de3428b4681071a0c3428bb2805b020c132808901ee111c016959b04ca049c475858d0076017a07bc423088e00b42e98233037651747168e0900fe1b4ca214083805a38b41328319010601fc07b82448107099404183c90d22044428d92cd21f503ee1a8879f031d03de080808e81a7089c105879f03a1020e088802d088e174c11982651036041a03fc04300821bba016c26501ee0c4400781ad005a03dc18880fb04ca020c061402d81ee0c4400780fb00fe3d14016844704ca3d642ea805c80ff03dc188800f04ca034c03f81ac81a703ec13280c281073abc2b980ed1c7202da03fc0f7062206640b093cd088e00b4119858f23da4b2403a8a4304ca017c13480831fd100b607d8447084603fc9cf82af00fe036c06984090d521d2c08d802c82c303dc132808880ff087403f858f28b903fe4cf83d701f603dc188800f04ca1cfc07f81ad02c20cac0ed416182c20ab418f822682c33abc192824881ff06cc1c3829b1d5e069a07dc3d1133d03de1c880f702c24f3432880fb080203fa0b0c0f7019e03541ab8265024a03fca5793ef0b1e4f3c0a0855d039a01e44cf871907ae250c1e4869100c604ae1158161043503fe07a80f7019e03541ab826501fe03ec095824d25e61b4c4cf8409057617cc24387192b32156c1858573067903de2238423042e08742c794af046603dc00c81710bdd01fe10b821d248a01fa204c4470846080422a94af0466051c00c84090b2a4f3a22ac4470846163c2ce88b9279d10fe0e092d9043510ee06683dc886f081c191821a886b014424344318ffa232435a86bd231110be1318774885b07b42f6441f8126495220cc4db008e121220bcef505460a2414a82a121ca430c8598e991fe5104e25e91e70f990026004906487fb0024afb4269801209a21fdc00912b10fe6004894481eb002407a43f3801216221f2c00917b90f8600495ac87ab0024b1643cb8012585a1e4c00919a90f1e004937c876f00247a043a380123df21cdc00915150e260048ab2870f0024519436d8012326a1b5c00917990d9e0048ac686cb00246e443618012160a1aec0090b0d0d6e004858086b300246f043518012340a1a5c00916e10d260048d38868b00246bb4343801235c21a0c0091ad10cfe0048d8a867b)) (q (ReplayFast.packedGroup 6 0x4be4020802103da003caa78311014a5584269806887ab07bc0f68053079e173c11984512952449a1e7c5cf04660fd48938099025a1b4c1e6814c877f0fdc1f5840680a70f6c02943b99c1a1522029c16300a602241cf805907b20334018874480a70f6c029435d89420d721d1c4a108e90d6e250835a870f1284248434b8942123201ac4bf00690d163328034868712f401a432f897200d2193c4c500690c762bc8034860315c401a42f5896600d2178c4b100690b7e256803485a312ac01a42b5894e00d2155c4a5006909b6251803484a3132401a4223898600d210cc42d0819075620282de810f526c0434179884e05e20b2c16503a9033622b80cc8407171c17a4025804a04520fbc6270831015e02b8114838b035c2df41a38c6625420adc3c302af0efc1dc8c3c82a720c41c38a9681c3171497c80431065030e9de969d0891007600e895680631cf401840b7896e00d2018c0e10062046201ec0c305dd00c622e873f006202dc13e8203007a0b040ab895b0d060af201ec461007902de08a80910866117408884a9006200f405b86f9038a1cfc1548f9d02a61164194853d075e08b421b81b70c11054e21987c701560c8c16840b1816e0e8c22c80c3016209b44d0834a81630cc405840c38736268418040b18f8a07fc0d6403d8e7e117401881150222016405b83a307aa00f41a281f705e20aac0a980b0807b3c7c422831d018500c62548f9d0d36045422e873f007a00c40ad872d02c5056e0ad84f9034602dc10c8323049108663cf80ec83470c8c1c4419b88ca0d0a0adc413058100c67ce869b0ba21be41e793010346485c018403d8952117439f846103360b0413e8207041a056c1938f9d0d3600c415a80f90df207142e89301037a00f20adc6d51ca2056caff883f065e1ebc2f082230479066e254873f0336083e1948436838b071407e8273041d00f61288131026e3a4c9a28563017616444b0803d043109961fc826489830ca410944bb862e016225ac115031d117639e873f069d061e4b2845d030d12be86a897321b112a639f83fa893f1a0c62e41c78282071c38092d0893b48e4b38932d0a721b8c24185c92355125696092e6839f01b49f49335039104260fd81cf01e904064508109020105160a28149091d091eaac8246891f07cc12340b992ba13b405c8130802b005400e80a6890f02b44028136881b456c35a9154876310341d84471815a19c222ec023003a043a063c329018d11262ad84e9006906060c083291039111e2818034885b1af43599156881b1af445143f3878243ec35e910287831ae435d90f8876323bc87c439d808a01c49de839d084a02940539019054e00a21cec49b0be257521a7c74507420fea0c0c1d303010d1e0ab815919490846106821105810d0e13683b1051d0c2e1658f90860b139c223803484b312d401ac0350e8609646c642d183fa4afc05842b98ad60f747f84259865231a2123c34f01e9057e0af89ea844f0eec69a420d841a0f0c1e0827c841b081c1df8226839b499c0614127832a030a010d53f2af60082027c04f024e4c6c1c9807923e618ec22380350b960f340174127809e0e4c03c81ed24a2049c017858f0ba64bbc9069449133617c44a48880824f0e4c03c804f05a207b40a481c7024e013c29092510be247cc98d8259090e266a093c127015105fe5138a3d1386385450f404fa5aa4c6c1c9826703220ebc027820d09ce0ae40bf8305009e4c6c10684e7039a0ae41c9826703220ebc185824714921d0c1968d90848f073412383108617073451493a116d256bc6b6430585724c6c10684e7009e0e4c36842b9a6360834273804f072601e40c883af298e484c39e873f1e520c1415c8411112d05fe1858343048e05fa106c39303da204c16881cb2b4e0186a838114809f4c6c1c984a1073a111a019c32b00bd009e02f802706560222013c0272ad60912013c033004e0f6c21092a7041a528c02f8933201d00ce1ed91cb08920fdc21082d505ae02fc95383fd021a009c10681d300be09e4030842d201e1284027871302722154a4280b7068e1cbc804803307e5009e1ed91cb07ee1084953820d0126026404f8277004e04bc20682d7085b21e446c805e881b3a5caf382631faa10c2203d53b02b90fa62e0868108b9070628981c087431cf41c8c46706f30164194805e85530aa413e840f03e10aa62068415040507fe21c81ff0f760aa4af44229845203d2130c093085908a60c481ce81971d0c06541c188be027c05a813881970e44203847104521b9c13081c10436076c20e85c101961a143938601042509861e88229232e1c3450183a11a96465c1f483d104521c341bc84710dce123c1304379823a0de4858448fa32e08a41f483d10e1a280c1d08379216253bc96d426184c20e6a238c6fb045111a634282ac87d30fa42fb8445075e4e7c47582290dce465c37d8469091611c4109831f047d122e0ed831f033911c667c884b257e2d2418f81c088d307c417782ad08e209ba1f4c3af273e111447582290dce465c37d83ad019611a413083c103e20ab4137868507d1098612b838904c211c630091be88d30bbc10983c10735118e35d895a84530f4422588eb04521d0c055422988e24a9c1f7950f01ce112c1f683a7032211a49cf848b08c608a43c6883b237e1d0c07444638e86) (q (ReplayFast.packedGroup 6 0x982035c62d1101012619382d1016e4082016c04d027500960ff878080430644a6a838501ce1e3a005c02d004a04cc01085cf0b8a01240b292f9231e035406781250015014e08a8088804b009425a802501ea052c0b5817d00a61b1436983190856073c09c85130639014e012814b02d6187c21394e901ea00b4035805301b60a143a58105224e55cc19580f11fe2430414589e5062e27aa082c28500d600b41618079065603c482890c105c627941458ff081e3594c0af40db804a052c0be842729d200b40784053804a00b49d0806b029605f421394e901e2052c1af835506c605f40b58e39084e53a42e7874b0fca46541b985190e3213940bd807b224d0096016832b0049012e0ad8226804b0094016810500a6022402589eb01b603c4142831713c903c618392c71b0d036e0168053004a0414044808101b603c2025c0bd005a0a5c15082a5027e036c0258353207904fe150829707fe0f744d195db2161014e0828081004a00b406c806101aa4b7c0ab83ff07ba014c62f8061004a036409f415780c2070a082c02501ea041406c806102ae070e13281c282af036496f80d500c200b42e283ff045e0f747f8805302ae089a082c0f5005a0224035810508521b0c15c9653044d0416044806b005a03c2012c02d004a04cc8c8806b01e304140784133804a00b40994025822a54fc0168061004a04fc321422f8d5a04bc11a91270c96463a082c5c50eba08bc1198719020908ce11981058d220412119c3dd07261a446f8806313e103c62e285cf01e101ae035806d100250d497c406b8b9e449c119806b07d6510a0e1c02d00b1064e0e180b705a2458a01cc289052a4462004c00909ba3a4c2234009801201b401c809f0a2603d40c9865b27b6495492880cb21b20d3c1064193a20604b482c90e72dbe432a01cce93056900267498039056a196c037812d013e144c9ed92550196058c3a2833b001100e6097812d21ce0ad404f80f521e64164881863f0222432c8229099051a0b8c01c80af1056064c11d42b5a1ce440c15a90f2873b126c2f8839d29b5111e87382ab21e511061f5951687ab0f5401a82f521c10df61be8002887f00fc23b443d887a408c17a915e887b00d4155902a886f1774306442b8e8636742e28e3f131d05660ac8b74883316f42e08b74877b11bc83543b784b24eb41854349a2ca0bd4814433386160a4c239430b86160bc4128902e865f172c9ac802f1c6d0c2e81a82f522f50b7e38c844885830b04813834320690b0601a825122dd069e34281a685531a0c6b9428f851e40bc1559026851f00d417a916284db48cc12bc70d0ac506fe0df842b11710956a0f94dd0616536a11ec0f301820fe2110c5f309d908462238d9281ef2d2434380f6841f0bc47fa41f1886e3fe20accd9517c20564220418fa93603cc09d41278bba106412a41198e02214a01ec45d007a439413690f0807b0cbc16f90e0803f0164090800900620464066801f041d002602c811900b200240d68031069e0aa40558061041a130494087c70e92220c30c827e801300240d680ab075e00c401e818f022a10fc0d782cf061210f4480878d10764b648df823c807b0844004c009022a0edc0444009824e02ac01881f1059e002401e41f18b82048416081af04fa22b418441278156063c0188115024e0b040d78309059e591c3c6883b237e1e1411e4127883a002422c87c70f0a0882081c115024e0242076c0ed04ae0cccafd828e81db03b41de834903e2040c58280890f0204548cd926705dd0ef61de80ec88c3180ca6492ac88bb43bc87182b521f1115e3a181ac88a32c0c39e81ac8337066c1a083b504f9089e0a98227189e0ed461f4227a5ba089a21bc3431fe5106e38c8304880b0dec62a43d59fea0aac7f943cfa3ae253c16c4051885a01443b8434d8f521fe2196d35306b9095612a90e48537070424e4277a77a25a409c42619fe2077484841ed9e62253413b41c3a2ee0aac8b54117847a092418a823f069a2d2205dc41d08362d22029d4052a024b82007c3db00a607b40f781c3001e449c1e783d52535003e0e180bb001e014c0f683d307b20a6c0238117090a17d42f8873d093655843828260822f0f641e980bb001e014c0f681ef0e164ef42288116853707bc14d80bb03de1c543d58bfe8387027c0f6805303860c4404b87190e1e1f3c2699203017e0fca130c7cf022f0c4421d8be481771c64202843703de014c05d83cd07f102ee1968405086e011c11b87d1022e003c02981ef012604bc079848324720b646ff83f70be218c42d085251082098405d92552cba49e40668c1888a31c3c3e74437886e045c00781ed03de4eac38b854907b21c443e78311019a1eac6d14437822e10149de842c886749e4609442d882643c415590e488330d0c11190e284ab02dc87c411787a607b4029956126b201c41ec840504aa1efc24d94151e9a17c428c80bf013204b408b826305fe0b9493c8dff1825104e178834321c1103682a82ab20a5101e19489f0880b027c196c00f06560cb44dd832913850cb651d832d065227ba196c433075e2342195c32d0656317a0e1c5cb2ac2070c26983cc87f3011c24083f78b8658121c5d12b055644a212ac5cb079a095415d4261900a0e2a007c053001e07bc2e2918f07da4be409780cf079a0982007c05303de) (ReplayFast.packedGroup 6 0x74c010844511d61cfc1eb812b063e0932010c0330112058c348821d088a23ac21180cb003a26544bb8027007600e403f802104ba00640e982eb26b2060c11c92cb279d00e601d83c90032074c00e80530072018c3ca8e45030500ee069801880730f243fa8018804f0874019808902c611144ca897711d61c5434883c9003a014c39485c72d5e14848cf80fd017a150c2368021027213fc28a84cb2ac23914031821b0f8606d2010c07100da558200cc1ad007200ec01080270066022448e842901b238fc1cf876d042e04c42c7805903f200641588eb480b30efc1ab874480770084019808900721cb448e842901b216943b68fd50bf610ba01cc163004f008407a842307b64a9c39f80270d220f2408683fd22150086010803902ae02ac019808901961cfc013803b033e0c340ce403b804e00cc044873f0196014c01d810b26ee08fa01dc5c1006602249e5840b004e1cfc065803b06da1a140b0403b8d0203a201cc0210156014c0198089073611442e081570886032c1e883670d02472c1c44021804206b4055803900f200ec39f8027088a55ac95383ef01f60164105831f0491016624580531cb6212c427883b0f2246fc11f8059055a039cad0403b807201d401c874508a602ac0298033011203341f0803a80f300e40558053006602241d783db07b21d140668453007709f41a0820706120cc401d831f022d00ee02982cf08720abc08f8839098e0af201cc033011200e41ed83d901dd00e601c802707f500e61fd803b003a1cfc0f688d904aa403a010c01d006602240188745035a0f6c013802100724e3c01d88d9201e027cb2f8345228e0a248ac403b84360c3410f4039804200c43a2802707b60074ab5811d00be280c14c811b03650086018874507b6009c00e80530d0a08fc12483cb00721114ab592a708d20fbc198821b023a0ecc46c826726b206cc32f80210ad100e60188745004e0db40138208803b00ec01c86550066022405880790886032c1e892551f9223ac064801d0caa3f24b5480eb08ad0326386846a80f302c401c9501088a23cc4ca80390caa4c640648079121e00ec00e83ad08f203ae38c8100819300e47b795010162108423392c51bfa5782058c03b0e1a0fec01c80530e8a00c496a816301621f3c1cc81cb0bc2055a058c309065208aa03ac3a10e8900ee01d83d3007200cc0448133019201d407580cb01f202c404f880b03f2059c0b88018816302c4075c0c92d2e00e2064c03900760f4c06480330112195420f86551f9207e2064c03b07a600cc04480c91d7e02c601c803b07a609cc22580330112032c32a866d0e1a25d405840c9807603ac01980890196027c09880c902ad03ae01c803b035209cc01980890196195433680b184d2058a01dc0390caa00ec1ed81b280b3014c11f824903420c5201dc1630e3200cc04487450072243c32a803b055e1cb422983a11ede4c64a6a80112bb600c41f080530066022402f80cd059e0d0418481a110e23faa01dc039121e19544a69210807302c439f80b10076016474b8995088a00e4013804507ae03ac1d588cd0296115a075c03b00b23a5c05883d7006602244ca83f500721094389836f0e1a11148cb8027282a014c26e8095241a15a422b83e5021a100435a9094816300ec02c834f1d2d016601c815f00b2055c01c838300b31c64058803900b2009c0af803b273e472c389844101da03ac0ad40b18e7e016601c815f007600cc044874500b2027c1fd82af08a60bec09483ce80b31d140558053078e10741fd8453074202c402c415f8066022421480d90f45056e07a814b87fa100207dc22b063e0c52076c05300da48341b883b901d900e6104803902c600eca6e8719029603ec891805f0c464d84346831f0cea55e41b640fb841200cc04486bb01f642dc18f812d11f60db20a5c209007600cc044814b058a1aec07d836d050244dc09688fa8297082402f831f05020db489d84450c46052a01cc15b02c61cfc01c829500bd00e601d94dd006602240af809f02ca547c01c805e82cb00eca6e86af01f60a24a81911a82bf00eca6e815f276203ea0afc209015600eca6e805302be188c08d93610d1a19b433a84dd2af242dc1b5819f0d6a22320afc0ab007208b40f2895a82b7058c01d94dd07921a440ad83af04b6082401c821e82b7058c34883c900765374104871904b6448c89d8281043d055e00f87448297046c9b0877312f5009620e83b50662009430c405daa92017209fc0530066084c118821f07d2076a01dc03b00bd03ee34181b4807700cc0448e4100760ca4189831f029603ec3a283fb02c600c4396813e81f73904019808900760ca4189831f02961c4c12d88eb01f60db42218e39123a03d4a4a835106420eec15b872e82971c4c38680530156052c07d827b27260d441b5836d25b2009c3c6926706cd03eea1694eb06ee4e7c01383830a9203ea0a5c6290e8a0fec0b1834f0e5600c400f82dd2bb60c3c0a582431045052e029845103960f1c130413fac961b0208ac053022904ce019808910f606dc75f400d8b8e13f40b6800c824b194c1ba411585de0f8c5ff410580a60242016c0470059014e019805281e31ab416a40e781ce10540fe8331201a1bac72d838d1096099c174883b05f646fc1b640db9fce077c13040d583d255da067c08103ce)))) (q (q (ReplayFast.packedGroup 6 0xb6499e804d01a218c4110807f00ea14ec29f81d507e21bf203fc67d05b203440f5877f222e03341ef405b803200f4348830b08e60ca4051400b807a007406f800b01d203b4ac1829f02ea0ea43c3812b03f60c2c1d78083072a0aa400f8c8f01fd00f6049809f00f216640648499007a016c21680ed02ea047202dc09f012601e4064849902a602649ea8088807b01e405c803d01f2016c00c832480b703e40a9800f00b602d405b803d0d2a01fc08386950196317a083c155254d01fe01e8695001e016c05a82ff00fe0264131941f0be213f422581b280ff054c04f800f00b6024c03c80c9093202dc01e8695020e01fc08b813f04be10c208bc079017200f407c8c5f2ad6116a083c09f0f0e10c207cc0b7001e024c04f8079019212642c780cd022e10b205bce0d013e003c00c805b016a054c04980790192126405b8c5f01f2178c14a807f820e0b4403f4107a2960aac8a740f980f2003c02d80b5007a02dc00c86950172167c74c82ff064902de03c80c900b6054c049809f093202e400780990e2621e405b8192807b016c0a98079019202e401e8019013e01640498499001e026438993d510f2064c05b821122f20aac8b640b7819a02dc0688425126d02de23980ff0636041a01ec1530126027c03c80c9093202e404c80b723a6120c01e40b7816e088c1789178816f45f4168918480b7016c0a98137016e03e403c80c90b1e166400c885b019a190c684405b82a604dc05b80f90126027c03c80c90932063c02d842c819708641b48295226102de03c8599013e026404980b70182047a05bc093013e01e42cc8133016e054c09b810f1082032424c859f0b3a003c0ab80cb089639e419c81a912ea0bdc17680752ca2033438681bf08620864166813f0295055e049809f00f2166409980b702a604dc08788410192126405c859d001e055c0b3815b2486513417c88790761056e12a869106e2064c38983c082af01e406480cd0032027c03c821102a6024c06484990172003c04c815b02ae052c0d1836882b7016443c890f2bb6064c4b780a282af1c6c0a582cb04c60da20a9c09100f1054600c8c5e829731841808c62827f0a54151838a801b10dc0064135865e0032099c23d001904ae215800c824f049c00641219c6e003208fc3f7001904761fc800c82374fd4006411785360032070c0e1001904560e7800c8223151c006406980d20032085c1c10019041615d800c8207169c0064101892a003207ec3cd001903ee15f800c81bb037400640ef88be0032076c635001903ae709800c81d355ec00640e7a5ce003206fd53f0019036e97c800c81b34e8400640d3a5d20032064c5cb001902f62e1800c8173173400640b78b9e0032058c513001902be2ef800c8157177400640918bb60032047c5c5001901fe05b914880f3003c04f809900fe023c03c90d2811f003403f809f0102023c04880ab085a104c9d4840910f21abc22340ab8fa2383487986b921e10246006812f0132027c11b800f05e20aac04880f30fa2383491c84830b8642e46ff82d90c620a6c14a8151220d02460068111085a103420b903f0e864ea405790e905ce191444c8c3318be430c191890f04ea307a047c00d0d26063c044c08921de0aac871408985a202dc870405b801a4ea443c873d0326016c19e86bb21f901fea0a800d013e0264049807f0d26177c0c7812680ff08dc0978e93242a126c46e80bf073a0b946ff82d9086501e617882ab21a24f5486b407583ea003c0f9405f80be43bc11190f080bf0b4417890f880bb19cc05c4059a7520032029c2ff0e1a243c38c844b18863ea2025ce71001900ee91393d2806719049e9402584c2012c0a94021a122154c869401f8e7a003200ec4e504b1006e06780da80331d0c006c0330112008400d83790842091422280cb001a080406c801d0ddd0036055805301220de40198089048a032c222800d0036008400c95cd04de009419f401d88c213e2006c0330112008400e873f003e006c00c8053001a0b3c08a82030241003639f84bb007600cc0448021003a1cfc00f80d9085200c4227801900b222f41f1808f001a0d6202cc0330112008400e873f003e03642148031089e00640e981af0d8200360b9800c807700c439f801b003209f413f8411041a220a01cc659004f009c910401d8e7e014c00c81d30062072c1f2801b00420074019808903360fec157845307ba429c35e90a502d2037c02f401b869e0f5c00d402780e204d200dc391006602248cb8021132a01640ae80bf04f200ec1fa92a926d600e400d801903a6014c01381791c7e16442c7805d07ca06542b2835100ee0b9202ec01d212e1acc84d40598066022401080d9004f00e439f9197004d00e61eb8033011201648cb801903a6014c01c813107ce042201cc01b00da05e401c80aa80b300cc044802101b202ac0c8873f07220f5c01d92d90f1a017201dc05306d60c4c10940398042006402992d90f1a07340484027872204341fe839107ae02ac00c801d00660224081813f215a0a8c854401b87220fec1eb801b00421094019808905620e4406882db017e495445f936b004e007402f900f025a0ec2013c02100660a9c0444021843a00cc044816301961cfc08280210066022400c810301560f241e582252d661e32010c21d006602240b180cb0032) (q (ReplayFast.packedGroup 6 0x2c4000802700aa016c31486ab0e32069c147803d002a03d40708dff297e2d24a8e834721160aac844405b856a1abc35c802f055645c202ad25b01e60132028c01f23a500e600580b1007100ce0588000801b14940064027801602c4013401d81921484006401b80660aac1a4400b803a002c09780b107aa1c64a3b81f9003603d200ec00b025e02c400e400b81620144097800b025e02c4a4280511ff20bd48784051a67a17cc49c85f10f0e48e4a4d92210bca0324290800d04020fc420182d701c501066d385731b5500ee08a86d3049500d6721855d008611340dc837e8047037c3484001800202fc24d800110ae0152000c0bf00460424a79800108920104386849728ee0412000c0010a31008e00087190a320c14224803b222500760f88251006a4392005c251041d000600f867d0002014405595b900b60194034806b00461c64005801d076e48e43a085ef07260a4c02b8435220a09447fe4023a9e2014433e8017012201a402e800d00ca008c035852b000202ac02d81090a7601b2035c0510cfa005c03480010156016c035911300db21e400e406980a20004055805b00d1008e048802302925624006406580020144055805b00ca01a63e8805480cb000402880ab00b6024433e801729e20174006814500ca14ac24780690a76188c00e4069891e259c1ea406580020144055805b0cfa005c035856922261c3400e405b8cfa005c34880df017e126c24b922100ba01ac008807b0ab2091c0fc81f307b2016a028c0bf06ea014402ac8790859014601693ac80931c340254041809210f201dc0d30bca030a019c349006a40c2017c1d10d661abc8bd400f86861acc8b94005805e00cc002803b00820d0c3318069001e12bc33184df09260324057854f03a61af41b2906d03d2425404c90c702324f6a020c03b00660014034802f21c61adc873403b805e00ec8729415019200cc00280fd04ad00ee0648033000a03f401d8199019201a403c8041008b00641954041949643e42779102807700cc002802f019202bc01d9415024d00ee07e80c90ac61c342164033805e01b40388097010e10b2002c02f001e074c002809d008600cc01d9083210250541a190848077153c01d836521a100ee86b941521a500ce0078005008607d404e887b008a00bc2a781d300664d642b094150076010402888d9104a1e6c912853106c1014602090e50f6e0df48614041a0de0d0c834403b807641e41a1907a807742cc1b290b88067011485a804320d6032403c802f00660274020804310f600ec48790e10c42036c8629041050614c44128b3713e61e7406287d7087d00ee007809d00a100160648079014a134c26e800521e200bc87081d30a9e003c01781e900aa06dc0648079014a184c1b2835d0fee2084735907f27b618e4151803a80ab45248a883652105001601780c900f2029426e84d3001e074c0fa808d293a019402a800521a50156064807900aa0292032c06522c218748bf40658c2618448b340058a9e43140499161215645fc032837b0a5e0d7419687f3000a47d41d140938c820a4401d408d819201e405284d30ad21374007854f03a6023404f91512156024c02a914081270a0c032837b0126514c135864705c24c948be409f89a615a4017800f03a6015404f9149226a00fc14386410d7e1c1c8a9409f8c2a15a42a7829d0e0e00ec1ae86410fe644fc8a192352d69023626984dd001e153c0e9912b223e428404c911500ab01540eb4033819201e405e80d30a42168c2e4811b01aa0292017c0c900f200bc06985a3284d00bea4a80c900f2023485a802f019201e4046800f21a500be0fb80c900f2023487881f7019201e40468047001e153c0e98615053a0284946883703ea13641ae80fd0fee00bc4108033013d028614e80c900f202340f4812101fa1364a13887b00de424c20290c4813f450483f911524d648dc1ae403b80760d7204cc38f01270d341ae40878e1a15a203fcd930a1228ea035c0c9017a0f12034c0e701a601ac1c080fd00d211240f781e9023201fc043813511b1021e069806b070201a422480c900f20064049407f80d218bc03f40698d220064035870d020a07a403482d30276048c2038a3a80d31c3408281b7035601ac0f480fd0192039c97280d30b2a03ec0348099042a063409d87192c72044c04340998e1a04140db81ab00d607a407e80c90ac601ec38c8691003205dc21284710656021e07e8135280a27c2035c06b0e26021a049c32b13e1021e035862b00ff4dac1d8406b810e01fc00781f501a601ac064807901fa1ffc1b88093008a1c6c2b0839681270324049408780fe032407e808701271c34a0a8562810f034c073807f00d6049c03f800f03ea034c03584df0ac21c6c7ca830280ff07cc0fd81b1036e013c03f83d901a648f401696390c5a3d241d7806900324dac09182ff018e05fa03fc2df03f501d607780b30271016e050818d019205142b3404d86161ae4357917d05ea40da005c00b007a007491c804d021207e43a68967234e53cc8d585f10616016c23986f1256e06ca02dc03d03f204240a082d9088207144aa91cb019a06cc807849e809b002c01e801d24720c1402d80870122006403a83b7061620b423e804d26d602fc928868b02621e9433a83eb05fa06ec4b24075810e02f431b92390cfa) (ReplayFast.packedGroup 6 0x2c0028011060a112463580771e9218b40808029021e03d400c8241240a00841ee80ce8043112c3c9401d8102001c00d800102760014182844918d64b5431681008037004c00880f50e32033a009c081000e003e000813902760b0c00780d302123d2416f400f800203f409c813b00e60b0c00295991e92004c08440078036007400381dd001e1aec84c4007800e003c35d8ffa8037001c000801d027604e416187f50d76003e0008007027604e47fb801d03ba078c84a82c320d9001e0028001000e002426a83f2800f00041f980070d6a1aec885400b80ae0c5c00c86428013007400d8005000203f400581910242002426f81df0aa6003c0ec906d034a42dc4528c7a8013006c00580670322007400480050002077c2a9800f03b23fdc836834b09b651f43ee90e3216e47d4310803f074614bc38b90fe8017002c01080012129008600d80010e1e000c2a88021009e31ec38c88748043000407e870f0095002e000909521aa000400e800903ca3fdc836800501360044000800b01ba0364072400b800a026c04a801100024b440648103038e002a004c0010012020420d4009802203d40108001212a0204000813902760b0c004402183ba007600880f4803700048774015855e475c17f83eb01e1004600c8001007a00140778011027201d40128449060a31ac03b8029002a00741ec83d30e1e006c21d81ab0209006e000803d004a112400883d9285a001409c830500ee0f4c31d80ef002a3d240a884550d76018a00ac0050002009401e807502720c1403b80fd00220304009c715022100460858004801f0044130800f03a64b6c02180150036153c01087fb0025006e848802709ba134c86b90d300ce18fc00d402781fa0c44064856500e2153200ad09125b60044130800f03a615cc00a804309ba136426990d721a2434c29780670c7e43741c387e310421ed4a0d949d11b10046130800101fa00440648565282a009a008c26100220004009800e802304ac00092db21aa053c00840278002435435e90d680370e1c3f0922506b5004e84880210aaa50543a98012802b006c86a40138c9a000a008c01908c62ce41948b7a801f074c00280a904c1001e00993610002003c3868007011e040c06c80e70106000c00a85550059001e009800f003e001c04180610219001e00993610e1a009407a80070e3243640ef81e703ca42647fd90710282135404d803b0017002c025400f803e0064009802501ea4d8434a870d0e32009c017801108e603fc07b83c3001d0046019930d03be0042019c41100661c9c42287cb2b6a0f0c63f402f80021a5408180c9000600540cb930d01fe00b2013c0010d2a028c88680270206032486c801503be00b62a890990abe43ca013c0bb058e106449f4025800e1c640854013803e0434009802501be193c003866b0116000409d81390e32035c17c88050216490c1144013804a193c6fe8007003e000404d870d0e261c64013869f021a19bc15980fd00c2000400384d5007a1ab404a80ad01be006400f804b00263a5c0c495e10882178c1f694cd029a09d40c882950652062407a80370082421c341815880270184170800709aa00f404a80f50592037c335808b0032004ca5082531c861f3c001802d21ba430486c90910c2e09c2016c6ed005d009e32782d9005a3a5c01386a0804b001c05e8035004a136c01c4025800e00046fe8035008e138423d8019003e1c3438987190222042c012816f000201f4086402581ea044405e80df285a2e7c0c2844102860e9c0124047817a001c26680398e26150a01ac00101f90076000808f01ce0072019c5c10b7a2e22017cbe51b462dec32e8d66805b0b64a2695da804f0acc8d9401d8a524dca009c3710026537419a80ac8037006403f832918e214244f8401582560c42009c36f06e21094a6e4009a0da078486a4005800a00249de80070002017a008c411264d003e2079326800f001c7068004801b34341948c3680171484b3f4009800a001c079800101a500160038001005a04ec004800527aa0c12004c0bd2935001e0008089000204942168127000b000405780c904ed000600480bd001602c40008007091204f4a7e80050192148498085c90755001e00080071c1a1f44058800d005e0bc48ec400d800e02c4000804700a2120a003c0b1085a02c40068059000d0036000803d025a0024058806f0e26029c4bf8548800f002400080070e3200f407a8091025a0bfc00f870d0e26152401a84010f9e23b2003c0910a42168c1364001801602c4098800d000e003c000801a801f002400580b1004e04f474d85fb11160072003c00d0162001c2f886270c5a009c0264007801a002405889670906004c0088007049e5624b4487130099001e05889670012002c2418011000e042400e85e50e3200340588001009900360058131016200e402c9257001e48e4006936b05b248e4199400d91260024058847d23a63f5440280b9040a0032007c0390162016412c40098162002402c800f016221e4004400f8012003c00486630162005423f801b010200cc20486af21e500ce22386af055643a200dc28f0d5e006a007c00b282a51a40984009801e00cc004803923b1003e058801508fe10b2004c0b1002a11fc00080b1001e1ae400482c0801f1ae4058800e802b007c8e985f10016))) (q (ReplayFast.packedGroup 3 0xb9419c83a50886154400640278022001c0028015003603d426a800900420074012c6b50801008605f9328802b004c003800102723fdc00a80770d6a3ff444f8304803b000400f8719021a0ec200ac00b000204e4488813a801f0004064810301a6001c0058011002a007409c800f030e123a00ec005000203f400e84d50091007600a801b800e02fc9948001076100560038015006256e200ac005000e006c00780bf012a0004348809b090e06f49ed81470022032408180d301ca0abc07e82fd002a0faca9b8827009613541d8401b8002001c07388531eea1c341d84013803600740098001010204ec09c80b3000e) (q (ReplayFast.packedGroup 2 0x135400480f50e1a006c09489210046006405f87190e261a440758015066e072c012401b85fe014c042890e802b243c17994a10316060435a90728027003400980011fee1ad47fe400d803e56e40034003800e001400a801b0e1a000c00880f5012a493426a8021003a003c00580271c8600ac0e581c9077a) (ReplayFast.packedGroup 1 0x450006000420340038002006451d4001800200341d880050026026c04a800d0006003c003867d002e002c008800109b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37144 : (runProg 6 (evenMask 217) (s37144,get4 s37144 0) p37144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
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
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h39 h44 h47 h56 h62 h80 h84 h102 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s37144 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,Z6793,(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4803,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1495 93),(R (R Z5286 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2514 113),Z5986,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z141,(R Z4087 u102 102),Z7238,Z141⟩,⟨(R u24 Z990 24),Z4924,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1760 u102 102),(R Z5397 u84 84),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 (R u56 Z2745 56) 62),Z6154,(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨Z340,Z4314,(R (R Z7466 u16 16) u80 80),Z340⟩,⟨(R Z1198 u88 88),(R (R Z5031 u39 39) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2041,Z5526,Z2041,Z2041⟩,⟨(R u124 Z3035 124),(R (R Z6320 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z504,(R Z4619 u102 102),Z7787,Z504⟩,⟨Z1376,(R Z5148 u102 102),Z1376,Z1376⟩,⟨(R (R u44 Z2263 44) u60 60),(R (R Z5686 u39 39) u103 103),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨Z3451,Z6546,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3799,Z6839,(R u65 Z27 65)⟩,⟨Z724,(R (R Z4830 u39 39) u103 103),Z724,Z724⟩,⟨(R u93 Z1528 93),(R Z5320 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2532 49),Z6022,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z188 u84 84),Z4136,Z7311,(R Z188 u84 84)⟩,⟨(R u24 Z1006 24),(R Z4946 u84 84),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1818,(R Z5434 u102 102),Z1818,Z1818⟩,⟨(R Z2835 u120 120),Z6198,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z366,(R (R Z4392 u39 39) u103 103),Z7516,Z366⟩,⟨(R u24 Z1215 24),Z5066,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u109 Z2110 109),(R (R Z5559 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6364,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z531,Z4708,Z531,Z531⟩,⟨Z1406,(R Z5198 u84 84),Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R (R Z5731 u39 39) u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3498,Z6586,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3877,(R (R Z6937 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4858,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1569 29),(R Z5342 u84 84),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2579 49),Z6068,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z256,Z4207,(R (R Z7412 u16 16) u80 80),Z256⟩,⟨Z1105,(R (R Z4971 u39 39) u103 103),Z1105,Z1105⟩,⟨Z1834,Z5458,Z1834,Z1834⟩,⟨(R u113 Z2921 113),Z6242,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4488,Z7599,(R u65 Z434 65)⟩,⟨Z1316,Z5089,Z1316,Z1316⟩,⟨Z2182,Z5601,Z2182,Z2182⟩,⟨(R u128 Z3300 128),Z6414,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z556,Z4755,Z556,Z556⟩,⟨Z1427,Z5224,Z1427,Z1427⟩,⟨(R u62 (R u45 Z2339 45) 62),Z5774,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3596,Z6656,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4013 u102 102),(R (R Z7173 u16 16) u80 80),(R u1 Z100 1)⟩,⟨(R Z932 u84 84),Z4904,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5366 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2617 113),(R (R Z6112 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4265 u84 84),(R (R Z7444 u16 16) u80 80),(R Z297 u102 102)⟩,⟨Z1148,Z4996,Z1148,Z1148⟩,⟨(R Z1866 u108 108),Z5488,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u124 Z2988 124),Z6284,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z478,(R (R Z4559 u39 39) u103 103),Z7735,Z478⟩,⟨Z1348,(R (R Z5119 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2235,(R Z5654 u102 102),Z2235,Z2235⟩,⟨Z3353,Z6498,Z3353,Z3353⟩⟩,⟨⟨Z579,Z4783,Z579,Z579⟩,⟨(R u29 Z1471 29),(R Z5259 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u49 Z2490 49),Z5838,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3647,(R (R Z6733 u16 16) u80 80),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3759,Z6802,(R u1 Z9 1)⟩,⟨Z671,Z4808,Z671,Z671⟩,⟨(R u93 Z1499 93),Z5293,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2518 113),Z5994,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z163,Z4096,Z7252,Z163⟩,⟨(R u24 Z994 24),Z4930,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1765,(R Z5407 u84 84),Z1765,Z1765⟩,⟨(R u62 Z2754 62),Z6170,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R Z349 u103 103),Z4331,(R (R Z7477 u16 16) u80 80),(R Z349 u103 103)⟩,⟨(R u24 Z1203 24),Z5041,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u56 Z2046 56),(R (R Z5534 u39 39) u103 103),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u124 Z3080 124),(R (R Z6332 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z508,(R (R Z4627 u39 39) u103 103),Z7833,Z508⟩,⟨Z1384,(R Z5164 u102 102),Z1384,Z1384⟩,⟨(R (R u44 Z2268 44) u60 60),Z5697,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨Z3458,Z6554,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3850,Z6844,(R u65 Z34 65)⟩,⟨(R Z750 u47 47),Z4839,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u93 Z1534 93),(R Z5327 u84 84),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2552 113),Z6036,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4156 u102 102),Z7349,(R Z192 u84 84)⟩,⟨Z1042,Z4954,Z1042,Z1042⟩,⟨Z1822,Z5438,Z1822,Z1822⟩,⟨(R Z2839 u103 103),Z6210,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z380,Z4428,Z7525,Z380⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5073 u84 84),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨(R u109 Z2122 109),Z5566,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u62 (R Z3183 u61 61) 62),Z6382,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z541,Z4736,Z541,Z541⟩,⟨Z1410,(R Z5203 u84 84),Z1410,Z1410⟩,⟨(R u109 Z2326 109),Z5738,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3506,Z6594,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3881,Z6984,(R u65 Z66 65)⟩,⟨Z883,Z4867,Z883,Z883⟩,⟨(R u93 Z1583 93),(R Z5346 u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2589 49),Z6082,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z265,(R (R Z4223 u39 39) u103 103),(R (R Z7417 u16 16) u80 80),Z265⟩,⟨Z1114,Z4978,Z1114,Z1114⟩,⟨(R u44 Z1838 44),Z5466,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2934 113),Z6254,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4512,Z7688,(R u65 Z447 65)⟩,⟨Z1323,(R (R Z5094 u39 39) u103 103),Z1323,Z1323⟩,⟨(R Z2186 u108 108),(R (R Z5609 u39 39) u103 103),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3318,Z6426,Z3318,Z3318⟩⟩,⟨⟨Z560,Z4761,Z560,Z560⟩,⟨Z1440,Z5228,Z1440,Z1440⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R (R Z5791 u39 39) u102 102) u103 103),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3618,Z6666,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4020 u39 39) u103 103),(R (R Z7192 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z941,Z4908,Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5374 u39 39) u84 84) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2662 124),Z6120,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z302,(R (R Z4277 u84 84) u102 102),(R (R Z7449 u16 16) u80 80),Z302⟩,⟨Z1160,Z5005,Z1160,Z1160⟩,⟨(R Z1870 u108 108),Z5502,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3012,(R (R Z6296 u16 16) u80 80),Z3012,Z3012⟩⟩,⟨⟨Z489,Z4572,Z7742,Z489⟩,⟨Z1353,Z5128,Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z5658,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3372,Z6510,Z3372,Z3372⟩⟩,⟨⟨Z593,(R Z4787 u84 84),Z593,Z593⟩,⟨(R (R u29 Z1483 29) u61 61),Z5267,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2497 49),Z5956,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3672,Z6766,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3764,Z6810,(R u65 Z19 65)⟩,⟨Z696,Z4816,Z696,Z696⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5306,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2524 49),Z6006,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z167,Z4117,(R (R Z7296 u16 16) u80 80),Z167⟩,⟨Z998,(R Z4938 u84 84),Z998,Z998⟩,⟨Z1789,Z5421,Z1789,Z1789⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z6178,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z353,(R (R Z4340 u39 39) u103 103),(R (R Z7486 u16 16) u80 80),Z353⟩,⟨(R u24 Z1207 24),(R Z5057 u84 84),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u56 Z2050 56),Z5541,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R u124 Z3087 124),(R (R Z6340 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z512,(R (R Z4647 u39 39) u103 103),Z512,Z512⟩,⟨Z1389,(R (R Z5171 u39 39) u103 103),Z1389,Z1389⟩,⟨(R u109 Z2314 109),Z5716,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3465,Z6562,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3857,Z6852,(R u1 Z38 1)⟩,⟨(R Z772 u80 80),Z4843,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1555 29),(R (R Z5331 u84 84) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2556 113),Z6046,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4168,(R (R Z7400 u16 16) u80 80),(R u1 Z200 1)⟩,⟨(R u93 Z1076 93),Z4960,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u44 Z1826 44),(R (R Z5446 u39 39) u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 Z2846 56),Z6220,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4439 u39 39) u103 103),Z7553,(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1255 29),(R Z5078 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u44 Z2151 44),Z5576,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6390,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z545,(R Z4742 u102 102),Z545,Z545⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨(R u45 Z2331 45),(R Z5760 u102 102),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3572,Z6610,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3886,(R (R Z7071 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z906,(R Z4875 u102 102),Z906,Z906⟩,⟨(R u93 Z1593 93),(R Z5353 u84 84),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2603 113),Z6090,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z276,Z4251,(R (R Z7434 u16 16) u80 80),Z276⟩,⟨Z1139,(R (R Z4983 u39 39) u103 103),Z1139,Z1139⟩,⟨Z1850,(R Z5474 u102 102),Z1850,Z1850⟩,⟨(R u62 Z2952 62),Z6262,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z460,(R (R Z4523 u39 39) u103 103),Z7699,Z460⟩,⟨Z1333,Z5102,Z1333,Z1333⟩,⟨(R u44 Z2197 44),(R (R (R Z5617 u39 39) u102 102) u103 103),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3323,Z6434,Z3323,Z3323⟩⟩,⟨⟨Z564,Z4770,Z564,Z564⟩,⟨(R u124 Z1446 124),(R Z5238 u102 102),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2420 109),(R Z5801 u102 102),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3633,Z6690,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R (R Z7197 u16 16) u80 80),(R u65 Z118 65)⟩,⟨Z962,(R (R Z4913 u39 39) u103 103),Z962,Z962⟩,⟨Z1734,(R (R (R (R Z5382 u39 39) u84 84) u102 102) u103 103),Z1734,Z1734⟩,⟨(R u113 Z2708 113),Z6132,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z317,(R (R (R Z4284 u39 39) u84 84) u103 103),(R (R Z7455 u16 16) u80 80),Z317⟩,⟨Z1190,Z5014,Z1190,Z1190⟩,⟨Z1937,(R (R Z5513 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u124 Z3026 124),(R (R Z6308 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z496,(R (R (R Z4591 u39 39) u102 102) u103 103),Z7755,Z496⟩,⟨Z1357,Z5133,Z1357,Z1357⟩,⟨(R u44 Z2244 44),Z5667,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3384,Z6520,Z3384,Z3384⟩⟩,⟨⟨(R Z612 u80 80),(R (R (R Z4791 u39 39) u84 84) u103 103),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1487 93),Z5272,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2506 113),Z5966,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3725,(R (R Z6782 u16 16) u80 80),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,Z6829,(R u65 Z23 65)⟩,⟨(R Z719 u80 80),Z4821,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1508 29),(R Z5316 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2528 49),Z6014,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z178,(R Z4126 u84 84),(R (R Z7302 u16 16) u80 80),Z178⟩,⟨(R u24 Z1002 24),(R Z4942 u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1813 u103 103),Z5425,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2796 56),Z6190,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R u24 Z359 24),Z4382,Z7496,(R u24 Z359 24)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5061,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z5551 u39 39) u102 102) u103 103),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6352,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨Z522,Z4671,Z522,Z522⟩,⟨Z1400,Z5182,Z1400,Z1400⟩,⟨(R u109 Z2318 109),(R Z5724 u102 102),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3491,Z6578,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3873,(R (R Z6886 u16 16) u80 80),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4850 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1565 29),(R Z5335 u84 84),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2575,Z6058,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z233 65),Z4195,(R (R Z7405 u16 16) u80 80),(R u65 Z233 65)⟩,⟨(R u93 Z1088 93),Z4967,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1830,Z5453,Z1830,Z1830⟩,⟨(R u56 (R u24 Z2853 24) 56),(R (R Z6234 u16 16) u80 80),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4468,Z7582,(R (R Z404 u80 80) u88 88)⟩,⟨(R u93 Z1292 93),(R Z5082 u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z5593,Z2170,Z2170⟩,⟨(R u128 Z3246 128),Z6406,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z550,Z4750,Z550,Z550⟩,⟨Z1419,Z5216,Z1419,Z1419⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z5767 u39 39) u103 103),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3585,Z6618,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3988 u84 84),(R (R Z7077 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z927,(R (R Z4882 u39 39) u103 103),Z927,Z927⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5358 u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),Z6102,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z287,(R Z4260 u84 84),(R (R Z7439 u16 16) u80 80),Z287⟩,⟨(R Z1144 u88 88),Z4992,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1857,(R (R Z5481 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u124 Z2975 124),Z6276,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z472,Z4551,Z7718,Z472⟩,⟨Z1343,(R (R Z5107 u39 39) u103 103),Z1343,Z1343⟩,⟨Z2229,(R (R Z5627 u39 39) u103 103),Z2229,Z2229⟩,⟨Z3337,Z6442,Z3337,Z3337⟩⟩,⟨⟨(R u44 Z569 44),(R Z4775 u102 102),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u124 Z1455 124),Z5247,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z5822 u39 39) u103 103),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3641,Z6702,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4065,Z7205,(R u65 Z128 65)⟩,⟨(R Z984 u84 84),Z4920,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1752,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1752,Z1752⟩,⟨(R u113 Z2720 113),Z6140,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z329,(R Z4293 u84 84),(R (R Z7462 u16 16) u80 80),Z329⟩,⟨Z1194,(R Z5024 u102 102),Z1194,Z1194⟩,⟨Z1947,Z5522,Z1947,Z1947⟩,⟨(R u124 Z3031 124),(R (R Z6313 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z500,(R Z4599 u102 102),Z7772,Z500⟩,⟨Z1362,Z5141,Z1362,Z1362⟩,⟨(R u44 Z2251 44),(R Z5679 u102 102),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3417,Z6534,Z3417,Z3417⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z4798 u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1491 93),(R Z5279 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2510 113),Z5974,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3732,(R (R Z6787 u16 16) u80 80),Z3732,Z3732⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,Z6795,(R u1 Z4 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R Z4804 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1496 93),(R (R Z5287 u39 39) u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2515 113),Z5988,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z158,(R Z4088 u102 102),Z7239,Z158⟩,⟨Z991,Z4926,Z991,Z991⟩,⟨(R Z1761 u102 102),(R Z5398 u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u56 Z2748 56) 62),Z6156,(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z343,Z4316,(R (R Z7474 u16 16) u80 80),Z343⟩,⟨(R Z1199 u88 88),(R (R Z5035 u39 39) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2042 56),Z5527,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3044,(R (R Z6326 u16 16) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z505,(R Z4620 u102 102),Z7803,Z505⟩,⟨Z1380,(R (R Z5149 u39 39) u103 103),Z1380,Z1380⟩,⟨(R (R u44 Z2265 44) u60 60),Z5688,(R (R u44 Z2265 44) u60 60),(R (R u44 Z2265 44) u60 60)⟩,⟨Z3452,Z6548,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,Z6840,(R u65 Z28 65)⟩,⟨(R (R Z746 u16 16) u47 47),Z4833,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1529 93),(R Z5321 u84 84),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2549 113),Z6024,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z189,Z4140,Z7318,Z189⟩,⟨(R u24 Z1007 24),(R Z4947 u84 84),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1819,(R (R Z5435 u39 39) u103 103),Z1819,Z1819⟩,⟨(R (R Z2836 u103 103) u120 120),Z6200,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z369 24),Z4401,Z7517,(R u24 Z369 24)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5067,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨(R u109 Z2115 109),(R (R Z5560 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z6366,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z536,Z4733,Z536,Z536⟩,⟨Z1407,(R (R Z5199 u84 84) u102 102),Z1407,Z1407⟩,⟨(R u109 Z2323 109),Z5732,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3500,Z6588,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3878,(R (R Z6938 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4859 u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5343 u84 84) u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2586 49),Z6070,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z261,Z4211,(R (R Z7413 u16 16) u80 80),Z261⟩,⟨(R u24 Z1107 24),Z4972,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u44 Z1835 44),Z5459,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u113 Z2927 113),Z6244,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4492,Z7602,(R u65 Z440 65)⟩,⟨Z1317,Z5090,Z1317,Z1317⟩,⟨(R Z2183 u108 108),Z5602,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6416,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z557,Z4757,Z557,Z557⟩,⟨Z1430,Z5225,Z1430,Z1430⟩,⟨(R u109 Z2356 109),Z5782,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3613,Z6658,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4015 u102 102),Z7177,(R u1 Z101 1)⟩,⟨(R Z933 u84 84),(R Z4905 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5367 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2628,Z6114,Z2628,Z2628⟩⟩,⟨⟨(R Z298 u102 102),(R Z4272 u84 84),(R (R Z7445 u16 16) u80 80),(R Z298 u102 102)⟩,⟨(R u24 Z1154 24),Z4997,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1867,Z5493,Z1867,Z1867⟩,⟨Z2992,Z6286,Z2992,Z2992⟩⟩,⟨⟨Z483,(R (R Z4560 u39 39) u103 103),Z7736,Z483⟩,⟨Z1349,Z5120,Z1349,Z1349⟩,⟨(R Z2236 u108 108),(R (R Z5655 u39 39) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3355,Z6500,Z3355,Z3355⟩⟩,⟨⟨(R u44 Z580 44),(R Z4784 u84 84),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u29 Z1473 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2492 49),Z5842,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3649,Z6748,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3761,Z6803,(R u1 Z11 1)⟩,⟨(R Z693 u16 16),Z4812,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1500,Z5297,Z1500,Z1500⟩,⟨(R u113 Z2521 113),Z5996,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z164,Z4099,Z7260,Z164⟩,⟨(R u24 Z995 24),Z4932,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1786 u39 39),(R Z5411 u84 84),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z6172,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4334 u102 102),(R (R Z7479 u16 16) u80 80),(R Z350 u103 103)⟩,⟨(R u24 Z1204 24),Z5042,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u56 Z2047 56),Z5535,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u124 Z3082 124),(R (R Z6334 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z509,(R (R Z4628 u39 39) u103 103),Z509,Z509⟩,⟨Z1385,(R (R Z5165 u39 39) u103 103),Z1385,Z1385⟩,⟨(R u45 Z2299 45),Z5701,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3460,Z6556,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z6848,Z35⟩,⟨Z767,(R Z4840 u102 102),Z767,Z767⟩,⟨(R Z1552 u126 126),(R Z5328 u84 84),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2553 113),Z6038,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4159 u39 39) u103 103),Z7364,(R Z193 u84 84)⟩,⟨(R u29 Z1044 29),Z4955,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1823 44),Z5442,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u56 Z2841 56),Z6212,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z383,Z4431,Z7533,Z383⟩,⟨(R u56 (R u24 Z1220 24) 56),(R Z5074 u84 84),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2133,Z5567,Z2133,Z2133⟩,⟨Z3211,Z6384,Z3211,Z3211⟩⟩,⟨⟨Z542,Z4739,Z542,Z542⟩,⟨Z1411,Z5208,Z1411,Z1411⟩,⟨(R u109 Z2328 109),Z5742,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3517,Z6596,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3882,Z7011,(R u65 Z67 65)⟩,⟨Z894,(R (R (R Z4868 u39 39) u102 102) u103 103),Z894,Z894⟩,⟨(R u93 Z1590 93),(R Z5347 u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2590 49),Z6084,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z267,(R (R Z4224 u39 39) u103 103),(R (R Z7418 u16 16) u80 80),Z267⟩,⟨Z1120,Z4979,Z1120,Z1120⟩,⟨Z1845,Z5467,Z1845,Z1845⟩,⟨(R u113 Z2939 113),Z6256,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4515,Z7689,(R u65 Z452 65)⟩,⟨Z1327,Z5095,Z1327,Z1327⟩,⟨Z2187,Z5610,Z2187,Z2187⟩,⟨Z3319,Z6428,Z3319,Z3319⟩⟩,⟨⟨Z561,Z4767,Z561,Z561⟩,⟨Z1442,Z5229,Z1442,Z1442⟩,⟨(R u109 Z2409 109),(R (R (R Z5795 u39 39) u102 102) u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3619,Z6668,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4021,(R (R Z7193 u16 16) u80 80),(R u65 Z115 65)⟩,⟨Z957,Z4909,Z957,Z957⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5375 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u124 Z2668 124),Z6126,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z305,(R (R Z4278 u84 84) u102 102),(R (R Z7450 u16 16) u80 80),Z305⟩,⟨Z1167,Z5006,Z1167,Z1167⟩,⟨(R u109 Z1917 109),Z5509,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z3018,(R (R Z6298 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨Z491,Z4587,Z7743,Z491⟩,⟨Z1354,(R Z5129 u102 102),Z1354,Z1354⟩,⟨(R Z2240 u108 108),Z5662,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3373,Z6512,Z3373,Z3373⟩⟩,⟨⟨Z594,(R Z4788 u84 84),Z594,Z594⟩,⟨(R u93 Z1484 93),(R Z5268 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2498 49),Z5958,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3675,Z6768,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3765,Z6812,(R u65 Z20 65)⟩,⟨Z714,(R Z4817 u102 102),Z714,Z714⟩,⟨(R u29 Z1505 29),(R Z5313 u84 84),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2525 49),Z6008,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z172,Z4119,(R (R Z7298 u16 16) u80 80),Z172⟩,⟨Z999,(R Z4939 u84 84),Z999,Z999⟩,⟨Z1799,(R Z5422 u102 102),Z1799,Z1799⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z6180,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z354,Z4341,Z7490,Z354⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5058,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2074,(R Z5542 u102 102),Z2074,Z2074⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z6342 u16 16) u80 80),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z513,(R (R Z4648 u39 39) u103 103),Z513,Z513⟩,⟨Z1394,Z5172,Z1394,Z1394⟩,⟨(R u109 Z2315 109),(R (R (R Z5717 u39 39) u102 102) u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3467,Z6564,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z6857,(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z4844,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1556 29),(R (R (R Z5332 u39 39) u84 84) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2557 113),Z6048,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4172,(R (R Z7401 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z4961,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u44 Z1827 44),Z5447,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6224,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4447,Z7578,(R Z401 u80 80)⟩,⟨(R u93 Z1281 93),(R (R Z5079 u84 84) u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u44 Z2152 44),Z5580,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6392,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4743 u39 39) u103 103),Z546,Z546⟩,⟨Z1415,(R Z5213 u102 102),Z1415,Z1415⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R Z5761 u39 39) u103 103),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3575,Z6612,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3942 u39 39) u103 103),(R (R Z7072 u16 16) u80 80),(R u65 Z71 65)⟩,⟨Z907,(R (R Z4876 u39 39) u103 103),Z907,Z907⟩,⟨(R u93 Z1594 93),(R (R Z5354 u84 84) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2604 113),Z6092,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,(R Z4254 u84 84),(R (R Z7435 u16 16) u80 80),Z281⟩,⟨Z1140,Z4986,Z1140,Z1140⟩,⟨Z1851,(R Z5475 u102 102),Z1851,Z1851⟩,⟨(R u62 Z2963 62),Z6264,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z465,(R (R Z4524 u39 39) u103 103),Z7702,Z465⟩,⟨Z1335,Z5103,Z1335,Z1335⟩,⟨(R u44 Z2198 44),(R Z5620 u102 102),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3324,Z6436,Z3324,Z3324⟩⟩,⟨⟨Z565,Z4771,Z565,Z565⟩,⟨(R u124 Z1449 124),Z5241,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2421 109),(R Z5806 u102 102),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3635,Z6692,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4048,(R (R Z7198 u16 16) u80 80),(R u65 Z125 65)⟩,⟨Z979,Z4914,Z979,Z979⟩,⟨Z1735,(R (R Z5383 u84 84) u102 102),Z1735,Z1735⟩,⟨(R u113 Z2713 113),Z6134,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z321,(R Z4288 u84 84),(R (R Z7456 u16 16) u80 80),Z321⟩,⟨Z1191,(R (R (R Z5021 u39 39) u102 102) u103 103),Z1191,Z1191⟩,⟨Z1940,Z5515,Z1940,Z1940⟩,⟨(R u124 Z3028 124),(R (R Z6309 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z497,(R (R (R Z4592 u39 39) u102 102) u103 103),Z7759,Z497⟩,⟨Z1358,Z5137,Z1358,Z1358⟩,⟨(R u44 Z2246 44),(R (R (R Z5672 u39 39) u102 102) u103 103),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3385,Z6524,Z3385,Z3385⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4792 u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z5276,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2507 113),Z5968,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3726,(R (R Z6783 u16 16) u80 80),Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3793,Z6833,(R u65 Z24 65)⟩,⟨(R Z720 u80 80),Z4825,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R Z5317 u84 84),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2529 49),Z6016,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z180,(R Z4128 u84 84),(R (R Z7303 u16 16) u80 80),Z180⟩,⟨Z1003,(R (R Z4943 u84 84) u102 102),Z1003,Z1003⟩,⟨(R Z1814 u103 103),Z5426,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2828,Z6192,Z2828,Z2828⟩⟩,⟨⟨Z360,Z4383,Z7497,Z360⟩,⟨(R u24 Z1212 24),Z5063,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R Z5552 u102 102),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6358,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z524,Z4672,Z524,Z524⟩,⟨Z1401,(R Z5193 u84 84),Z1401,Z1401⟩,⟨(R u109 Z2319 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3493,Z6580,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3874,(R (R Z6932 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4851 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1566 29),(R Z5339 u84 84),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2576 49),Z6062,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z244,Z4199,(R (R Z7406 u16 16) u80 80),Z244⟩,⟨Z1091,Z4968,Z1091,Z1091⟩,⟨Z1831,(R Z5455 u102 102),Z1831,Z1831⟩,⟨(R u56 (R u24 Z2856 24) 56),(R (R Z6236 u16 16) u80 80),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4472,Z7583,(R (R Z405 u80 80) u88 88)⟩,⟨(R u93 Z1293 93),(R Z5083 u84 84),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z5598,Z2171,Z2171⟩,⟨Z3263,Z6408,Z3263,Z3263⟩⟩,⟨⟨Z551,(R Z4752 u84 84),Z551,Z551⟩,⟨Z1421,Z5217,Z1421,Z1421⟩,⟨(R u45 Z2336 45),Z5768,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3589,Z6620,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3991,(R (R Z7078 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z929,Z4884,Z929,Z929⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5362 u84 84),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2614 113),Z6106,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z290,(R Z4261 u84 84),(R (R Z7440 u16 16) u80 80),Z290⟩,⟨(R Z1145 u88 88),(R Z4993 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1860,(R (R Z5482 u39 39) u103 103),Z1860,Z1860⟩,⟨(R u124 Z2976 124),Z6278,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z475,Z4552,Z7719,Z475⟩,⟨Z1344,Z5108,Z1344,Z1344⟩,⟨Z2230,Z5638,Z2230,Z2230⟩,⟨Z3339,Z6444,Z3339,Z3339⟩⟩,⟨⟨Z573,(R (R Z4776 u39 39) u103 103),Z573,Z573⟩,⟨(R u124 Z1458 124),(R Z5249 u102 102),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u128 Z2469 128),(R (R Z5823 u39 39) u103 103),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3642,Z6704,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4075,Z7209,(R u65 Z129 65)⟩,⟨(R Z985 u84 84),(R Z4921 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1753,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1753,Z1753⟩,⟨Z2731,Z6146,Z2731,Z2731⟩⟩,⟨⟨Z331,(R Z4296 u84 84),(R (R Z7463 u16 16) u80 80),Z331⟩,⟨(R Z1195 u88 88),(R Z5028 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1949,(R Z5523 u102 102),Z1949,Z1949⟩,⟨(R u124 Z3032 124),(R (R Z6314 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z501,(R Z4600 u102 102),Z7782,Z501⟩,⟨Z1368,Z5142,Z1368,Z1368⟩,⟨(R u44 Z2253 44),(R (R Z5680 u39 39) u103 103),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3422,Z6536,Z3422,Z3422⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4799,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),(R Z5280 u102 102),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2511 113),Z5976,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3733,(R (R Z6788 u16 16) u80 80),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,Z6800,(R u1 Z5 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4805 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1497 93),(R (R Z5291 u39 39) u103 103),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2516 113),Z5990,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z160,(R (R Z4091 u39 39) u103 103),Z7242,Z160⟩,⟨Z992,(R Z4928 u102 102),Z992,Z992⟩,⟨Z1762,(R Z5402 u84 84),Z1762,Z1762⟩,⟨(R u62 (R u56 Z2749 56) 62),Z6162,(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z347,Z4317,(R (R Z7475 u16 16) u80 80),Z347⟩,⟨Z1200,Z5036,Z1200,Z1200⟩,⟨(R u56 Z2044 56),Z5531,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3051,(R (R Z6328 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z506,(R (R Z4623 u39 39) u103 103),Z7804,Z506⟩,⟨Z1381,(R (R (R Z5157 u39 39) u102 102) u103 103),Z1381,Z1381⟩,⟨(R (R u44 Z2266 44) u60 60),Z5692,(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨Z3455,Z6550,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,Z6842,(R u65 Z30 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z4837,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u93 Z1531 93),(R Z5322 u84 84),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2550 113),Z6030,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4144,Z7345,(R Z190 u84 84)⟩,⟨(R u24 Z1008 24),(R Z4951 u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u44 Z1820 44),Z5436,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6202,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z372 24),Z4420,Z7518,(R u24 Z372 24)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5068,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨(R u109 Z2116 109),(R (R Z5561 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z6368,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z538,Z4734,Z538,Z538⟩,⟨Z1408,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1408,Z1408⟩,⟨(R u109 Z2324 109),Z5733,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3501,Z6590,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3879,(R (R Z6941 u16 16) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4860 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1581 93),(R (R (R Z5344 u39 39) u84 84) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2587 49),Z6078,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z262,Z4215,(R (R Z7414 u16 16) u80 80),Z262⟩,⟨(R u24 Z1108 24),Z4973,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u44 Z1836 44),Z5463,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u113 Z2928 113),Z6250,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4496,Z7606,(R u65 Z441 65)⟩,⟨Z1321,Z5091,Z1321,Z1321⟩,⟨(R Z2184 u108 108),Z5603,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),Z6418,(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨Z558,(R Z4759 u102 102),Z558,Z558⟩,⟨(R Z1437 u60 60),(R Z5226 u102 102),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2359 109),(R (R (R Z5789 u39 39) u102 102) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3614,Z6660,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4016 u102 102),(R (R Z7188 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z934,Z4906,Z934,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5368 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2647 56),Z6116,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4275 u84 84),(R (R Z7447 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R u24 Z1155 24),(R Z5003 u102 102),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R Z1868 u108 108),Z5494,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2997 u126 126),Z6288,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z486,Z4564,Z7737,Z486⟩,⟨Z1350,Z5122,Z1350,Z1350⟩,⟨(R Z2237 u108 108),Z5656,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3357,Z6502,Z3357,Z3357⟩⟩,⟨⟨(R u44 Z581 44),(R Z4785 u84 84),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u29 Z1475 29),Z5262,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2493 49),Z5846,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3651,(R (R Z6749 u16 16) u80 80),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,Z6807,(R u1 Z16 1)⟩,⟨(R Z694 u16 16),Z4814,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1501 29),Z5298,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2522,Z5998,Z2522,Z2522⟩⟩,⟨⟨Z165,Z4100,Z7284,Z165⟩,⟨(R u24 Z996 24),Z4936,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1787 u39 39),Z5419,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R Z6174 u16 16) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4336 u102 102),(R (R Z7481 u16 16) u80 80),(R Z351 u103 103)⟩,⟨(R u56 (R u24 Z1205 24) 56),Z5046,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2048,Z5536,Z2048,Z2048⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R Z6336 u16 16) u80 80),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z510,(R (R Z4631 u39 39) u103 103),Z510,Z510⟩,⟨Z1386,(R (R Z5166 u39 39) u103 103),Z1386,Z1386⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R Z5709 u39 39) u103 103),(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3462,Z6558,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3855,Z6850,(R u1 Z36 1)⟩,⟨Z768,(R (R Z4841 u39 39) u103 103),Z768,Z768⟩,⟨Z1553,(R Z5329 u84 84),Z1553,Z1553⟩,⟨(R u113 Z2554 113),Z6040,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z194,(R (R Z4160 u39 39) u103 103),Z7384,Z194⟩,⟨Z1065,(R Z4957 u102 102),Z1065,Z1065⟩,⟨Z1824,Z5443,Z1824,Z1824⟩,⟨(R u56 Z2843 56),Z6216,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z386,(R Z4435 u102 102),Z7537,Z386⟩,⟨(R u56 (R u24 Z1221 24) 56),(R Z5075 u84 84),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2136,Z5571,Z2136,Z2136⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6386,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z543,Z4740,Z543,Z543⟩,⟨Z1412,Z5209,Z1412,Z1412⟩,⟨Z2329,(R (R (R Z5753 u39 39) u102 102) u103 103),Z2329,Z2329⟩,⟨Z3531,Z6606,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3883,(R (R Z7068 u16 16) u80 80),(R u65 Z68 65)⟩,⟨Z904,(R Z4869 u102 102),Z904,Z904⟩,⟨(R u93 Z1591 93),(R Z5351 u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2591 49),Z6086,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z270,Z4231,(R (R Z7419 u16 16) u80 80),Z270⟩,⟨Z1128,Z4980,Z1128,Z1128⟩,⟨Z1847,Z5472,Z1847,Z1847⟩,⟨Z2942,Z6258,Z2942,Z2942⟩⟩,⟨⟨Z455,(R Z4519 u102 102),Z7692,Z455⟩,⟨Z1329,Z5096,Z1329,Z1329⟩,⟨(R Z2188 u108 108),Z5611,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3320,Z6430,Z3320,Z3320⟩⟩,⟨⟨Z562,(R Z4768 u84 84),Z562,Z562⟩,⟨(R u124 Z1443 124),Z5230,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2411 109),(R Z5796 u102 102),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3620,Z6676,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4024,(R (R Z7194 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z959,Z4910,Z959,Z959⟩,⟨Z1712,(R Z5376 u84 84),Z1712,Z1712⟩,⟨(R (R Z2677 u84 84) u120 120),Z6128,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z308,(R (R Z4280 u84 84) u102 102),(R (R Z7451 u16 16) u80 80),Z308⟩,⟨Z1186,Z5007,Z1186,Z1186⟩,⟨(R (R Z1920 u102 102) u103 103),Z5510,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R Z3020 u60 60),(R (R Z6300 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z492,Z4588,Z7744,Z492⟩,⟨Z1355,(R (R Z5130 u39 39) u103 103),Z1355,Z1355⟩,⟨Z2241,(R Z5663 u102 102),Z2241,Z2241⟩,⟨Z3375,Z6516,Z3375,Z3375⟩⟩,⟨⟨Z599,(R Z4789 u84 84),Z599,Z599⟩,⟨(R u93 Z1485 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2502 49),Z5962,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3677,(R (R Z6779 u16 16) u80 80),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3767,Z6813,(R u65 Z21 65)⟩,⟨Z715,(R (R Z4818 u39 39) u103 103),Z715,Z715⟩,⟨(R u29 Z1506 29),(R Z5314 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2526 49),Z6010,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z174,Z4120,(R (R Z7299 u16 16) u80 80),Z174⟩,⟨(R u24 Z1000 24),(R Z4940 u84 84),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1800,(R (R Z5423 u39 39) u103 103),Z1800,Z1800⟩,⟨Z2787,Z6182,Z2787,Z2787⟩⟩,⟨⟨(R u24 Z356 24),Z4347,Z7492,(R u24 Z356 24)⟩,⟨(R u24 Z1209 24),Z5059,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z5543 u39 39) u103 103),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨(R u128 (R u124 Z3091 124) 128),(R (R Z6344 u16 16) u80 80),(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z518,Z4652,Z518,Z518⟩,⟨Z1395,Z5177,Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R Z5718 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3488,Z6570,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3866,Z6869,(R u1 Z40 1)⟩,⟨(R Z774 u80 80),Z4848,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5333 u84 84),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2558 113),Z6050,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4188,(R (R Z7402 u16 16) u80 80),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4965,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1828,Z5448,Z1828,Z1828⟩,⟨(R u56 (R u24 Z2850 24) 56),Z6226,(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4452,Z7579,(R Z402 u88 88)⟩,⟨(R u93 Z1286 93),(R (R (R Z5080 u39 39) u84 84) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2156,Z5587,Z2156,Z2156⟩,⟨(R (R Z3237 u47 47) u61 61),Z6394,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨Z547,Z4744,Z547,Z547⟩,⟨Z1416,(R (R Z5214 u39 39) u103 103),Z1416,Z1416⟩,⟨(R u45 Z2333 45),(R (R Z5762 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3581,Z6614,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z88,Z3980,(R (R Z7073 u16 16) u80 80),Z88⟩,⟨Z908,(R (R Z4877 u39 39) u103 103),Z908,Z908⟩,⟨(R u93 Z1595 93),(R (R (R Z5355 u39 39) u84 84) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2605 113),Z6094,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z284,(R Z4256 u84 84),(R (R Z7436 u16 16) u80 80),Z284⟩,⟨(R Z1142 u88 88),Z4990,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1854,(R Z5476 u102 102),Z1854,Z1854⟩,⟨(R u62 Z2965 62),Z6270,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z466,Z4527,Z7706,Z466⟩,⟨Z1336,Z5104,Z1336,Z1336⟩,⟨(R u44 Z2199 44),(R (R Z5625 u39 39) u103 103),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3325,Z6438,Z3325,Z3325⟩⟩,⟨⟨Z567,Z4772,Z567,Z567⟩,⟨Z1451,Z5242,Z1451,Z1451⟩,⟨(R u109 Z2424 109),(R (R Z5817 u39 39) u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3637,Z6694,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4055,(R (R Z7199 u16 16) u80 80),(R u65 Z126 65)⟩,⟨Z980,Z4915,Z980,Z980⟩,⟨Z1736,(R (R Z5385 u84 84) u102 102),Z1736,Z1736⟩,⟨(R u113 Z2714 113),Z6136,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4291 u84 84),(R (R Z7457 u16 16) u80 80),(R Z323 u39 39)⟩,⟨Z1192,(R Z5022 u102 102),Z1192,Z1192⟩,⟨Z1943,Z5516,Z1943,Z1943⟩,⟨(R u124 Z3029 124),(R (R Z6310 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z498,(R Z4595 u102 102),Z7770,Z498⟩,⟨Z1359,(R Z5139 u102 102),Z1359,Z1359⟩,⟨(R u44 Z2247 44),(R Z5674 u102 102),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3395,Z6526,Z3395,Z3395⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z4793 u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R (R (R Z5277 u39 39) u102 102) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2508 113),(R (R Z5970 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3729,(R (R Z6784 u16 16) u80 80),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3794,Z6834,(R u65 Z25 65)⟩,⟨(R Z721 u80 80),Z4826,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5318 u84 84) u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2530 49),Z6018,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z182,Z4132,(R (R Z7305 u16 16) u80 80),Z182⟩,⟨Z1004,(R (R (R Z4944 u39 39) u84 84) u103 103),Z1004,Z1004⟩,⟨Z1815,Z5430,Z1815,Z1815⟩,⟨Z2831,Z6194,Z2831,Z2831⟩⟩,⟨⟨(R u24 Z363 24),(R Z4386 u102 102),Z7498,(R u24 Z363 24)⟩,⟨(R u24 Z1213 24),(R Z5064 u102 102),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5553 u102 102),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6360,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z525,Z4691,Z525,Z525⟩,⟨Z1403,(R Z5194 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2320 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3495,Z6582,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3875,(R (R Z6935 u16 16) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4852,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1567 29),(R Z5340 u84 84),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2577 49),Z6064,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z247,Z4200,(R (R Z7408 u16 16) u80 80),Z247⟩,⟨Z1095,Z4969,Z1095,Z1095⟩,⟨(R u44 Z1832 44),(R (R Z5456 u39 39) u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6238,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z406,Z4475,Z7584,Z406⟩,⟨Z1304,(R Z5087 u84 84),Z1304,Z1304⟩,⟨Z2179,(R Z5599 u102 102),Z2179,Z2179⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6410,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z554,Z4753,Z554,Z554⟩,⟨Z1424,Z5221,Z1424,Z1424⟩,⟨(R u62 (R u45 Z2337 45) 62),Z5769,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3591,Z6624,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3992,(R (R Z7080 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z930 u84 84),Z4888,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5364 u84 84) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2615 113),Z6108,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4263 u84 84),(R (R Z7441 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1146,(R (R Z4994 u39 39) u103 103),Z1146,Z1146⟩,⟨Z1863,(R (R Z5483 u39 39) u103 103),Z1863,Z1863⟩,⟨(R u124 Z2986 124),Z6280,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z476,(R Z4553 u102 102),Z7724,Z476⟩,⟨Z1345,Z5114,Z1345,Z1345⟩,⟨Z2232,Z5646,Z2232,Z2232⟩,⟨Z3351,Z6494,Z3351,Z3351⟩⟩,⟨⟨(R u44 Z574 44),Z4777,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R Z1460 u84 84),Z5253,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u128 Z2475 128),(R (R Z5827 u39 39) u103 103),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3644,(R (R Z6716 u16 16) u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4079,Z7210,(R u65 Z130 65)⟩,⟨(R Z986 u84 84),Z4922,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1758,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1758,Z1758⟩,⟨Z2734,Z6148,Z2734,Z2734⟩⟩,⟨⟨Z332,(R Z4312 u84 84),(R (R Z7464 u16 16) u80 80),Z332⟩,⟨(R Z1196 u88 88),(R (R Z5029 u39 39) u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1950,(R (R Z5524 u39 39) u103 103),Z1950,Z1950⟩,⟨(R u124 Z3033 124),(R (R Z6316 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z502,(R Z4602 u102 102),Z7783,Z502⟩,⟨Z1369,Z5143,Z1369,Z1369⟩,⟨(R u44 Z2255 44),(R (R Z5681 u39 39) u103 103),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3427,Z6538,Z3427,Z3427⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4800,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R Z5284 u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2512 113),Z5978,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3735,(R (R Z6789 u16 16) u80 80),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,Z6801,(R u1 Z8 1)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4806,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1498 93),Z5292,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2517 113),Z5992,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z162,(R (R Z4092 u39 39) u103 103),Z7243,Z162⟩,⟨Z993,(R (R Z4929 u39 39) u103 103),Z993,Z993⟩,⟨(R Z1763 u102 102),(R Z5403 u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2750 56),Z6164,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z348 u103 103),Z4325,(R (R Z7476 u16 16) u80 80),(R Z348 u103 103)⟩,⟨(R u24 Z1202 24),Z5037,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2045,(R Z5533 u102 102),Z2045,Z2045⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z6330 u16 16) u80 80),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z507,(R (R Z4624 u39 39) u103 103),Z7808,Z507⟩,⟨Z1383,(R Z5160 u102 102),Z1383,Z1383⟩,⟨(R (R u44 Z2267 44) u60 60),Z5693,(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨Z3456,Z6552,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,Z6843,(R u65 Z32 65)⟩,⟨(R (R Z748 u16 16) u47 47),Z4838,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u93 Z1532 93),(R Z5326 u84 84),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2551 113),Z6034,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4152,Z7347,(R Z191 u84 84)⟩,⟨Z1009,Z4952,Z1009,Z1009⟩,⟨Z1821,Z5437,Z1821,Z1821⟩,⟨(R (R Z2838 u103 103) u120 120),Z6204,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4427,Z7522,(R Z375 u16 16)⟩,⟨(R u24 Z1218 24),Z5072,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u109 Z2121 109),(R (R Z5565 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z6378,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z539,(R Z4735 u84 84),Z539,Z539⟩,⟨Z1409,(R Z5201 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2325 109),Z5737,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3505,Z6592,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,(R (R Z6944 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4861,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1582 93),(R Z5345 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2588 49),Z6080,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z263,(R Z4219 u102 102),(R (R Z7415 u16 16) u80 80),Z263⟩,⟨(R u24 Z1111 24),Z4974,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1837,(R Z5464 u102 102),Z1837,Z1837⟩,⟨(R u113 Z2933 113),Z6252,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4511,Z7618,(R u65 Z446 65)⟩,⟨Z1322,(R Z5093 u102 102),Z1322,Z1322⟩,⟨(R Z2185 u108 108),(R Z5608 u102 102),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3317,Z6420,Z3317,Z3317⟩⟩,⟨⟨Z559,(R (R Z4760 u39 39) u103 103),Z559,Z559⟩,⟨(R Z1439 u60 60),(R (R Z5227 u39 39) u103 103),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u109 Z2362 109),(R (R (R Z5790 u39 39) u102 102) u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3615,Z6664,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4019 u39 39) u103 103),(R (R Z7191 u16 16) u80 80),(R u1 Z103 1)⟩,⟨Z936,Z4907,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5373 u84 84) u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2652 u60 60),Z6118,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z300,(R Z4276 u84 84),(R (R Z7448 u16 16) u80 80),Z300⟩,⟨(R u24 Z1158 24),(R (R Z5004 u39 39) u103 103),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R Z1869 u108 108),Z5498,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2999,(R (R Z6294 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z488,Z4568,Z7738,Z488⟩,⟨Z1352,Z5126,Z1352,Z1352⟩,⟨(R Z2238 u108 108),Z5657,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3359,Z6504,Z3359,Z3359⟩⟩,⟨⟨(R u44 Z585 44),(R Z4786 u84 84),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1478 29),Z5263,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u49 Z2494 49),Z5954,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3671,(R (R Z6764 u16 16) u80 80),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3763,Z6808,(R u1 Z18 1)⟩,⟨(R Z695 u16 16),Z4815,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1503 29),Z5302,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2523 49),Z6000,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z166,Z4104,(R (R Z7293 u16 16) u80 80),Z166⟩,⟨Z997,(R Z4937 u84 84),Z997,Z997⟩,⟨(R Z1788 u39 39),Z5420,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6176 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4338 u39 39) u103 103),(R (R Z7484 u16 16) u80 80),(R Z352 u103 103)⟩,⟨(R u24 Z1206 24),Z5050,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u56 Z2049 56),Z5537,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R u128 (R u124 Z3085 124) 128),(R (R Z6338 u16 16) u80 80),(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨Z511,(R (R Z4632 u39 39) u103 103),Z511,Z511⟩,⟨Z1388,(R (R Z5167 u39 39) u103 103),Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z5712,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3463,Z6560,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3856,Z6851,(R u1 Z37 1)⟩,⟨(R Z771 u80 80),Z4842,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5330 u84 84),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2555 113),(R (R Z6042 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4164,(R (R Z7398 u16 16) u80 80),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),(R (R Z4958 u39 39) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1825,(R Z5445 u102 102),Z1825,Z1825⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6218,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z392,(R Z4436 u102 102),Z7552,Z392⟩,⟨Z1254,(R Z5077 u84 84),Z1254,Z1254⟩,⟨(R u44 Z2150 44),Z5572,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6388,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z544,Z4741,Z544,Z544⟩,⟨Z1413,Z5210,Z1413,Z1413⟩,⟨(R u45 Z2330 45),(R Z5754 u102 102),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3566,Z6608,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3885,(R (R Z7069 u16 16) u80 80),(R u65 Z69 65)⟩,⟨Z905,(R Z4871 u102 102),Z905,Z905⟩,⟨(R u93 Z1592 93),(R Z5352 u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2602 113),Z6088,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z275,Z4236,(R (R Z7421 u16 16) u80 80),Z275⟩,⟨Z1138,(R Z4982 u102 102),Z1138,Z1138⟩,⟨Z1848,(R (R (R Z5473 u39 39) u102 102) u103 103),Z1848,Z1848⟩,⟨Z2946,Z6260,Z2946,Z2946⟩⟩,⟨⟨Z459,(R Z4520 u102 102),Z7697,Z459⟩,⟨Z1330,Z5101,Z1330,Z1330⟩,⟨Z2189,Z5616,Z2189,Z2189⟩,⟨Z3321,Z6432,Z3321,Z3321⟩⟩,⟨⟨Z563,Z4769,Z563,Z563⟩,⟨Z1445,Z5234,Z1445,Z1445⟩,⟨(R u109 Z2412 109),(R Z5797 u102 102),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3632,Z6680,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4028,(R (R Z7196 u16 16) u80 80),(R u65 Z117 65)⟩,⟨Z960,(R Z4912 u102 102),Z960,Z960⟩,⟨Z1723,(R Z5381 u84 84),Z1723,Z1723⟩,⟨Z2681,Z6130,Z2681,Z2681⟩⟩,⟨⟨Z314,(R (R (R Z4282 u39 39) u84 84) u103 103),(R (R Z7453 u16 16) u80 80),Z314⟩,⟨Z1187,Z5011,Z1187,Z1187⟩,⟨Z1936,(R Z5512 u102 102),Z1936,Z1936⟩,⟨(R Z3023 u60 60),(R (R Z6306 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z495,(R (R (R Z4590 u39 39) u102 102) u103 103),Z7754,Z495⟩,⟨Z1356,Z5131,Z1356,Z1356⟩,⟨(R u44 Z2243 44),(R (R Z5664 u39 39) u103 103),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3382,Z6518,Z3382,Z3382⟩⟩,⟨⟨Z605,(R (R Z4790 u84 84) u102 102),Z605,Z605⟩,⟨(R u93 Z1486 93),Z5270,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2505 49),Z5964,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3710,(R (R Z6780 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,Z6815,(R u65 Z22 65)⟩,⟨(R Z718 u80 80),Z4819,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5315 u84 84),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2527 49),Z6012,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z176,Z4124,(R (R Z7301 u16 16) u80 80),Z176⟩,⟨(R u24 Z1001 24),(R Z4941 u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R Z1812 u103 103),Z5424,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2789 56),Z6184,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z357,Z4381,Z7495,Z357⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5060,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R Z2078 u102 102) u103 103),Z5550,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u124 Z3093 124),Z6350,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z519,Z4656,Z519,Z519⟩,⟨Z1396,Z5178,Z1396,Z1396⟩,⟨(R u109 Z2317 109),(R Z5720 u102 102),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3489,Z6572,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3868,Z6870,(R u1 Z41 1)⟩,⟨Z776,Z4849,Z776,Z776⟩,⟨(R u29 Z1564 29),(R Z5334 u84 84),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2574,Z6052,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z232 65),(R Z4191 u84 84),(R (R Z7403 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z4966,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1829 44),Z5449,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u56 Z2852 56),Z6228,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4467,Z7580,(R (R Z403 u80 80) u88 88)⟩,⟨(R u93 Z1287 93),(R Z5081 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2161,(R (R Z5590 u39 39) u103 103),Z2161,Z2161⟩,⟨(R u128 Z3242 128),Z6396,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z548,Z4746,Z548,Z548⟩,⟨Z1418,Z5215,Z1418,Z1418⟩,⟨(R u45 Z2334 45),(R (R Z5763 u39 39) u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3582,Z6616,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3983,(R (R Z7074 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z926,(R (R Z4878 u39 39) u103 103),Z926,Z926⟩,⟨Z1606,(R Z5357 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2612 113),Z6096,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z285,(R Z4258 u84 84),(R (R Z7438 u16 16) u80 80),Z285⟩,⟨(R Z1143 u88 88),Z4991,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1856,(R Z5480 u102 102),Z1856,Z1856⟩,⟨(R Z2970 u60 60),Z6272,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z471,Z4531,Z7708,Z471⟩,⟨Z1341,(R Z5106 u102 102),Z1341,Z1341⟩,⟨Z2209,(R (R Z5626 u39 39) u103 103),Z2209,Z2209⟩,⟨Z3328,Z6440,Z3328,Z3328⟩⟩,⟨⟨Z568,Z4773,Z568,Z568⟩,⟨(R u124 Z1452 124),Z5246,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2435,(R (R Z5818 u39 39) u103 103),Z2435,Z2435⟩,⟨Z3639,Z6696,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R (R Z7200 u16 16) u80 80),(R u65 Z127 65)⟩,⟨(R Z983 u84 84),Z4916,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1737,(R (R Z5389 u84 84) u102 102),Z1737,Z1737⟩,⟨(R u113 Z2719 113),Z6138,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z328,(R Z4292 u84 84),(R (R Z7459 u16 16) u80 80),Z328⟩,⟨Z1193,(R Z5023 u102 102),Z1193,Z1193⟩,⟨Z1945,Z5521,Z1945,Z1945⟩,⟨(R u124 Z3030 124),(R (R Z6312 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z499,(R Z4596 u102 102),Z7771,Z499⟩,⟨Z1360,(R (R Z5140 u39 39) u103 103),Z1360,Z1360⟩,⟨(R u44 Z2249 44),(R Z5675 u102 102),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3413,Z6528,Z3413,Z3413⟩⟩,⟨⟨(R Z615 u108 108),(R Z4794 u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u93 Z1490 93),(R Z5278 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2509 113),(R (R Z5972 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3730,(R (R Z6785 u16 16) u80 80),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3797,Z6835,(R u65 Z26 65)⟩,⟨Z722,Z4827,Z722,Z722⟩,⟨(R u93 Z1527 93),(R (R (R Z5319 u39 39) u84 84) u103 103),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2531 49),Z6020,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z185,Z4134,Z7309,Z185⟩,⟨Z1005,(R Z4945 u84 84),Z1005,Z1005⟩,⟨(R Z1817 u103 103),Z5433,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6196,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u24 Z365 24),(R (R Z4390 u39 39) u103 103),Z7513,(R u24 Z365 24)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R (R Z5065 u39 39) u103 103),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5558 u102 102),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6362,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z530,Z4692,Z530,Z530⟩,⟨Z1404,(R Z5197 u84 84),Z1404,Z1404⟩,⟨(R u109 Z2321 109),(R (R Z5727 u39 39) u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3496,Z6584,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3876,(R (R Z6936 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4854,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1568 29),(R Z5341 u84 84),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2578 49),Z6066,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z255,Z4203,(R (R Z7409 u16 16) u80 80),Z255⟩,⟨(R u24 Z1099 24),(R Z4970 u102 102),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u44 Z1833 44),Z5457,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u49 Z2895 49),Z6240,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4484 u39 39) u103 103),Z7588,(R u1 Z408 1)⟩,⟨Z1307,Z5088,Z1307,Z1307⟩,⟨Z2180,(R (R Z5600 u39 39) u103 103),Z2180,Z2180⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6412,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z555,Z4754,Z555,Z555⟩,⟨Z1425,Z5223,Z1425,Z1425⟩,⟨(R u45 Z2338 45),Z5773,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3595,Z6654,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3996,Z7082,(R u1 Z99 1)⟩,⟨(R Z931 u84 84),Z4897,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5365 u39 39) u84 84) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2616 113),(R (R Z6110 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4264 u84 84),(R (R Z7442 u16 16) u80 80),(R Z296 u102 102)⟩,⟨(R Z1147 u88 88),Z4995,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1865 u108 108),(R (R Z5487 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u124 Z2987 124),Z6282,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z477,(R Z4556 u102 102),Z7733,Z477⟩,⟨Z1347,Z5116,Z1347,Z1347⟩,⟨Z2233,Z5653,Z2233,Z2233⟩,⟨Z3352,Z6496,Z3352,Z3352⟩⟩,⟨⟨(R u44 Z575 44),Z4779,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u29 Z1468 29),Z5257,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z5831 u39 39) u103 103),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3645,Z6723,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z139,(R Z4085 u102 102),Z7218,Z139⟩,⟨Z988,Z4923,Z988,Z988⟩,⟨(R Z1759 u102 102),(R (R (R Z5396 u39 39) u84 84) u103 103),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 (R u56 Z2736 56) 62),Z6150,(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨Z334,Z4313,(R (R Z7465 u16 16) u80 80),Z334⟩,⟨(R Z1197 u88 88),(R (R Z5030 u39 39) u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2030,Z5525,Z2030,Z2030⟩,⟨(R u124 Z3034 124),(R (R Z6318 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z503,(R Z4604 u102 102),Z7784,Z503⟩,⟨Z1370,Z5147,Z1370,Z1370⟩,⟨(R u44 Z2260 44),(R (R Z5682 u39 39) u103 103),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3430,Z6540,Z3430,Z3430⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4802,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R (R Z5285 u39 39) u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2513 113),Z5980,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3737,(R (R Z6791 u16 16) u80 80),Z3737,Z3737⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37144 ok37144)
