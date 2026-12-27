import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s38474 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3408193) (lf 936826796409225230) (lf 548869)) (node (lf 88253503491431971867082756) (lf 15033983072) (lf 9076689904751377694788) (lf 88253503491431971867082756)) (node (lf 46734412128261) (lf 123156577386536) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925351) (lf 13288824902) (lf 1925351) (lf 1925351))) (node (node (lf 10268778631) (lf 3285391) (lf 82471962411030) (lf 10268778631)) (node (lf 128105521160329) (lf 7526983234382605828120) (lf 128105521160329) (lf 128105521160329)) (node (lf 112713566560397) (lf 7896071250339426730030) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726059) (lf 135250333057072) (lf 15906726059) (lf 15906726059))) (node (node (lf 3422740499) (lf 878296495806578716) (lf 118760544075846) (lf 3422740499)) (node (lf 16308936883) (lf 7895918118056491204636) (lf 16308936883) (lf 16308936883)) (node (lf 134704470319301) (lf 698134917183275016) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975162455) (lf 138005219115126) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 48929945346057) (lf 878307491996762156) (lf 91268055433254) (lf 48929945346057)) (node (lf 1466523) (lf 9371702681051725103134) (lf 1466523) (lf 1466523)) (node (lf 14564384921) (lf 882790748645785614) (lf 14564384921) (lf 14564384921)) (node (lf 3547567) (lf 7674737322161552801800) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3457359) (lf 130851816718356) (lf 1597587)) (node (lf 8412490009117514285188) (lf 1008911876090257472) (lf 9076734941847163109446) (lf 8412490009117514285188)) (node (lf 126457193447558) (lf 9371954888128416448552) (lf 126457193447558) (lf 126457193447558)) (node (lf 7315693637) (lf 2056320) (lf 7315693637) (lf 7315693637))) (node (node (lf 42333143932939) (lf 3416479) (lf 118758262374436) (lf 42333143932939)) (node (lf 59926672416811) (lf 7084324427007554584600) (lf 59926672416811) (lf 59926672416811)) (node (lf 5436399631) (lf 7527136372163099492404) (lf 5436399631) (lf 5436399631)) (node (lf 15906480301) (lf 972885282054144068) (lf 15906480301) (lf 15906480301))) (node (node (lf 46732801187861) (lf 1008892084880957468) (lf 129757942218856) (lf 46732801187861)) (node (lf 101716973740197) (lf 7084324429206577840156) (lf 101716973740197) (lf 101716973740197)) (node (lf 1761367) (lf 1130512367248523272) (lf 1761367) (lf 1761367)) (node (lf 16577667257) (lf 675614719486377992) (lf 16577667257) (lf 16577667257))) (node (node (lf 119307280490633) (lf 11677319203) (lf 1098969577134391334) (lf 119307280490633)) (node (lf 499741) (lf 98966650126366) (lf 499741) (lf 499741)) (node (lf 1728715) (lf 747682760227078164) (lf 1728715) (lf 1728715)) (node (lf 3424537) (lf 1098953084459974664) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3277145) (lf 7674728321559367811092) (lf 13221568645)) (node (lf 1035923583015338118) (lf 1144026468625399884) (lf 1071975467160813656) (lf 1035923583015338118)) (node (lf 7047159877) (lf 105564659515436) (lf 7047159877) (lf 7047159877)) (node (lf 1892455) (lf 828753601303609382) (lf 1892455) (lf 1892455))) (node (node (lf 13758603405) (lf 711652308504789016) (lf 135251071254566) (lf 13758603405)) (node (lf 1062952877763625100) (lf 7527082313574408159256) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1712333) (lf 117660629778496) (lf 1712333) (lf 1712333)) (node (lf 16040927441) (lf 1062958374113345606) (lf 16040927441) (lf 16040927441))) (node (node (lf 117110136348821) (lf 1008895937332641822) (lf 7969741127546529169444) (lf 117110136348821)) (node (lf 1515577) (lf 7896017197248293535772) (lf 1515577) (lf 1515577)) (node (lf 135804250415303) (lf 698140415009931276) (lf 135804250415303) (lf 135804250415303)) (node (lf 208915800162364) (lf 6789140484234552836104) (lf 208915800162364) (lf 208915800162364))) (node (node (lf 1286173) (lf 12080930868) (lf 972886377069330480) (lf 1286173)) (node (lf 12953575583) (lf 9371810767442782191646) (lf 12953575583) (lf 12953575583)) (node (lf 17114587351) (lf 738675561106538518) (lf 17114587351) (lf 17114587351)) (node (lf 3260709) (lf 1107962482066325516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617434119) (lf 3162467) (lf 134150485868566) (lf 2617434119)) (node (lf 57728185999397) (lf 6346382606463792283672) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 9371900847131911159852) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 1130538757541249062) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 918841536568459288) (lf 118759604551736) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 7822338305145354944536) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48933972369477) (lf 9371864829330008408128) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 1130534362313244752) (lf 2007157) (lf 2007157))) (node (node (lf 87421443301511) (lf 963877533915988008) (lf 882795695508586532) (lf 87421443301511)) (node (lf 864792845361676440) (lf 8265060165114212745244) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 53332287348821) (lf 1098963530625744908) (lf 53332287348821) (lf 53332287348821)) (node (lf 8658083937) (lf 1062924286098276360) (lf 8658083937) (lf 8658083937))) (node (node (lf 105014031999119) (lf 1008913530995081268) (lf 135248521117744) (lf 105014031999119)) (node (lf 106115624304824) (lf 7895981175048344272936) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958062288) (lf 1130534358420930582) (lf 123709958062288) (lf 123709958062288)) (node (lf 3178801) (lf 101164599672846) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 6124994653782087483412) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 918839888039215168) (lf 9076734940747651481668) (lf 88255274414894044026257412)) (node (lf 1026937276964839618) (lf 7896071247040891846696) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1990891) (lf 14496235547) (lf 1990891) (lf 1990891))) (node (node (lf 11342520453) (lf 3277173) (lf 8707745990788493377558) (lf 11342520453)) (node (lf 1044936279962468488) (lf 6346436649659320827928) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306155323533) (lf 8265060175009817395246) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 891813891691561016) (lf 1941613) (lf 1941613))) (node (node (lf 14161191059) (lf 810737553593761820) (lf 135253218738246) (lf 14161191059)) (node (lf 31339638579221) (lf 6420223628153316507676) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771141) (lf 698140414741495816) (lf 134704738771141) (lf 134704738771141)) (node (lf 16577880279) (lf 639585922467348488) (lf 16577880279) (lf 16577880279))) (node (node (lf 48932092846101) (lf 954857689941966892) (lf 8560118003799113007142) (lf 48932092846101)) (node (lf 2056347) (lf 7084324430306089467934) (lf 2056347) (lf 2056347)) (node (lf 1008925627905638552) (lf 936833944174329870) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3293449) (lf 891787501600555016) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 738671705970737172) (lf 1409359877)) (node (lf 10846892702916925472774) (lf 1144021520621748288) (lf 1044943973791891526) (lf 10846892702916925472774)) (node (lf 5973270597) (lf 7527055302971760164908) (lf 5973270597) (lf 5973270597)) (node (lf 6778560549) (lf 882795697320525860) (lf 6778560549) (lf 6778560549))) (node (node (lf 42334217805837) (lf 3539325) (lf 134151425392676) (lf 42334217805837)) (node (lf 59926672416781) (lf 8264916047727113371672) (lf 59926672416781) (lf 59926672416781)) (node (lf 1504262754050588742) (lf 9371810779537410097204) (lf 1504262754050588742) (lf 1504262754050588742)) (node (lf 8523735143) (lf 1062957274601717828) (lf 8523735143) (lf 8523735143))) (node (node (lf 117108257235091) (lf 774708756708950046) (lf 130857722298476) (lf 117108257235091)) (node (lf 103916265447573) (lf 9371720694350722990108) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 1130522262853320712) (lf 65426915254295) (lf 65426915254295)) (node (lf 15638143161) (lf 101164197019656) (lf 15638143161) (lf 15638143161))) (node (node (lf 972861642219094152) (lf 864786790463569966) (lf 972878680487821360) (lf 972861642219094152)) (node (lf 12685058221) (lf 8264952079822667284510) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 1130511268542185492) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 9395634188) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 972858891963138068) (lf 11074183301)) (node (lf 22542605918217) (lf 1008922877850550356) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973352457) (lf 123156845821996) (lf 5973352457) (lf 5973352457)) (node (lf 7047274535) (lf 891803996086911014) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835717) (lf 783709901133471768) (lf 13288128560) (lf 112711552835717)) (node (lf 61026184060967) (lf 9371756720948718764056) (lf 61026184060967) (lf 61026184060967)) (node (lf 7718215763) (lf 117661435084876) (lf 7718215763) (lf 7718215763)) (node (lf 15973843152) (lf 1130537660177088582) (lf 15973843152) (lf 15973843152))) (node (node (lf 7822230220957885309074) (lf 1144021518340046878) (lf 828752495148138532) (lf 7822230220957885309074)) (node (lf 35737953443865) (lf 112160655638556) (lf 35737953443865) (lf 35737953443865)) (node (lf 118211661586583) (lf 85221546786828) (lf 118211661586583) (lf 118211661586583)) (node (lf 70927023792239) (lf 747672308155727880) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 1279055281468424204) (lf 878307492533633076) (lf 108860241657904) (lf 1279055281468424204)) (node (lf 17114325151) (lf 9371864810638310735902) (lf 17114325151) (lf 17114325151)) (node (lf 70925010280529) (lf 137998776008726) (lf 70925010280529) (lf 70925010280529)) (node (lf 3211559) (lf 7969876222341210996748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208302727) (lf 3309923) (lf 738672805482364950) (lf 11208302727)) (node (lf 57727649128457) (lf 7084252369413516525592) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928820162629) (lf 98967723868206) (lf 59928820162629) (lf 59928820162629)) (node (lf 15503777959) (lf 107762541953072) (lf 15503777959) (lf 15503777959))) (node (node (lf 14026924173) (lf 963877532842246168) (lf 135252279214136) (lf 14026924173)) (node (lf 35737416622125) (lf 8265096191712208519192) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 8265105220901695832128) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 1130531064315183192) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532423) (lf 1144021519011135528) (lf 8560262117887677497380) (lf 118208171532423)) (node (lf 516123) (lf 8265105201110486532124) (lf 516123) (lf 516123)) (node (lf 53332287348761) (lf 698140415144149006) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162371) (lf 74775381016584) (lf 3162371) (lf 3162371))) (node (node (lf 999903581552459918) (lf 12885450816) (lf 8560172056890246201400) (lf 999903581552459918)) (node (lf 1597507) (lf 7084333443002902364200) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 11007123492) (lf 827427) (lf 827427)) (node (lf 3326257) (lf 127552879132686) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1138823) (lf 3457353) (lf 9932505108) (lf 1138823)) (node (lf 99517145063557) (lf 954868679756505152) (lf 8781623064364780814404) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 7896125290236420390952) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 16846225512) (lf 1990819) (lf 1990819))) (node (node (lf 1006739467) (lf 3252619) (lf 936831194455736342) (lf 1006739467)) (node (lf 11745468587) (lf 7527028270378879615000) (lf 11745468587) (lf 11745468587)) (node (lf 8707854109071898132676) (lf 8265105211006091182126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 1071957876786708536) (lf 7315693613) (lf 7315693613))) (node (node (lf 1220629) (lf 878307490923020316) (lf 129756331606096) (lf 1220629)) (node (lf 31339638464533) (lf 7527028272577902870556) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 747682759421771784) (lf 121510330671253) (lf 121510330671253)) (node (lf 140204310421719) (lf 7674512142180183867400) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10330573028832560988168) (lf 963877534184423468) (lf 882796795020214310) (lf 10330573028832560988168)) (node (lf 4362575917) (lf 8264916051025648255006) (lf 4362575917) (lf 4362575917)) (node (lf 1810643) (lf 1130531059349127182) (lf 1810643) (lf 1810643)) (node (lf 3326221) (lf 9002947931467330224136) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3473749) (lf 882786895388868628) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 963882476215304227) (lf 8560262142076933308496) (lf 10847144907794593103878)) (node (lf 7047094343) (lf 9371729710346070769708) (lf 7047094343) (lf 7047094343)) (node (lf 15638241445) (lf 1044925283906158628) (lf 15638241445) (lf 15638241445))) (node (node (lf 11610988683) (lf 3473791) (lf 101166210285606) (lf 11610988683)) (node (lf 130303739125925) (lf 7084333434206809341976) (lf 130303739125925) (lf 130303739125925)) (node (lf 1504262753647902734) (lf 9371864822732938641460) (lf 1504262753647902734) (lf 1504262753647902734)) (node (lf 17114718439) (lf 1107993270875504708) (lf 17114718439) (lf 17114718439))) (node (node (lf 86321931657349) (lf 10940039198) (lf 134156391448686) (lf 86321931657349)) (node (lf 134702591025301) (lf 7822203199355556839452) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419557713788998) (lf 1071941932593037320) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1108019664322756792) (lf 118756383326216) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 972878684850651272) (lf 918829986596020270) (lf 891820483057057840) (lf 972878684850651272)) (node (lf 1564735) (lf 116558836432926) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 1130517865612050452) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 129751768203276) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3318163) (lf 101165136543766) (lf 1105927)) (node (lf 57727649128487) (lf 1008923970718318659) (lf 57727649128487) (lf 57727649128487)) (node (lf 12101460473105837752328) (lf 7896071249239915102252) (lf 12101460473105837752328) (lf 12101460473105837752328)) (node (lf 7986798663) (lf 1130522264866586662) (lf 7986798663) (lf 7986798663))) (node (node (lf 2080497675) (lf 878300893584719896) (lf 15838576688) (lf 2080497675)) (node (lf 91277957943849737030778894) (lf 117657945423896) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430150867) (lf 123159530176596) (lf 14430150867) (lf 14430150867)) (node (lf 7986913395) (lf 108862054072390) (lf 7986913395) (lf 7986913395))) (node (node (lf 1237015) (lf 878297596123529256) (lf 1098968476816900132) (lf 1237015)) (node (lf 106115288703129) (lf 139648446742556) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804116066455) (lf 891797947766325260) (lf 135804116066455) (lf 135804116066455)) (node (lf 1720444884563640382) (lf 7969741112153366380552) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 990895282651873428) (lf 954862082686615587) (lf 114357799878704) (lf 990895282651873428)) (node (lf 11806208975238779568176) (lf 8265105202209998159902) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 193522637217872) (lf 891797948437413910) (lf 193522637217872) (lf 193522637217872)) (node (lf 3326247) (lf 936825696897597452) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13355835527) (lf 3228009) (lf 6789149499130388987926) (lf 13355835527)) (node (lf 92919941079177) (lf 8264843990133075312664) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249124497688531386436) (lf 105564793733166) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15638257833) (lf 114359611818032) (lf 15638257833) (lf 15638257833))) (node (node (lf 114358739894408) (lf 1144003925751349272) (lf 118760409858116) (lf 114358739894408)) (node (lf 1369121227842879528) (lf 6198817663272125448220) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 64327403610133) (lf 9371900864724097204300) (lf 64327403610133) (lf 64327403610133)) (node (lf 134706483601589) (lf 1062977065811017832) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 963853893275631750) (lf 878297596391964716) (lf 1098968477622763556) (lf 963853893275631750)) (node (lf 1548459) (lf 6420223629252828135454) (lf 1548459) (lf 1548459)) (node (lf 5973385241) (lf 16845488142) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 8560117987306438590472) (lf 3260675) (lf 3260675))) (node (node (lf 352291) (lf 13691805772) (lf 8560181064089500958776) (lf 352291)) (node (lf 680003) (lf 98967321215016) (lf 680003) (lf 680003)) (node (lf 942147) (lf 1269808) (lf 942147) (lf 942147)) (node (lf 3178809) (lf 738668407435853838) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 114359142055956) (lf 1204363)) (node (lf 125905692565637) (lf 963875879145463872) (lf 1071964472044535876) (lf 125905692565637)) (node (lf 5839052807) (lf 8265096200508301541416) (lf 5839052807) (lf 5839052807)) (node (lf 7852597349) (lf 16846323828) (lf 7852597349) (lf 7852597349))) (node (node (lf 11476787339) (lf 3187075) (lf 101166076067876) (lf 11476787339)) (node (lf 15772016811) (lf 9371702677753190219800) (lf 15772016811) (lf 15772016811)) (node (lf 8707854107422429315212) (lf 116560312827956) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726061) (lf 891820488761327684) (lf 15906726061) (lf 15906726061))) (node (node (lf 29139004497941) (lf 954870333855924252) (lf 127557845188696) (lf 29139004497941)) (node (lf 93089501971846011145191444) (lf 9371702679952213475356) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 9003002018649834406036) (lf 828747552714588168) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16577896665) (lf 7231799291609604079624) (lf 16577896665) (lf 16577896665))) (node (node (lf 119307280507029) (lf 1144008874291871788) (lf 8560262118987189125158) (lf 119307280507029)) (node (lf 4094074909) (lf 7084333437505344225310) (lf 4094074909) (lf 4094074909)) (node (lf 1827027) (lf 1130538755930636302) (lf 1827027) (lf 1827027)) (node (lf 3277079) (lf 972852294893371400) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 7305739396888977145876) (lf 4630814725)) (node (lf 783718705347707014) (lf 1008918473160097859) (lf 1071971069114302544) (lf 783718705347707014)) (node (lf 7047012361) (lf 7822230229749414133804) (lf 7047012361) (lf 7047012361)) (node (lf 16443547845) (lf 1107975678689460260) (lf 16443547845) (lf 16443547845))) (node (node (lf 10537246853) (lf 734172511369134104) (lf 118758396592166) (lf 10537246853)) (node (lf 1062952877763674276) (lf 8264925054926368129048) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 794705) (lf 9371909858729212428340) (lf 794705) (lf 794705)) (node (lf 140203773452463) (lf 972886381565771846) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117108257235077) (lf 878307491057238046) (lf 16375611508) (lf 117108257235077)) (node (lf 9002857885867424759956) (lf 98966515908636) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 1130538755527983112) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056435) (lf 135249057988616) (lf 2056435) (lf 2056435))) (node (node (lf 1286299) (lf 1008901980485607470) (lf 1098986069003108400) (lf 1286299)) (node (lf 4228243487) (lf 7527136360068471586846) (lf 4228243487) (lf 4228243487)) (node (lf 1008927826794610844) (lf 1130537656821645332) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3522847) (lf 747674507178983436) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4764803079) (lf 3473761) (lf 118757322850326) (lf 4764803079)) (node (lf 31339370061861) (lf 1144031966183538774) (lf 31339370061861) (lf 31339370061861)) (node (lf 630859) (lf 7896125292435443646508) (lf 630859) (lf 630859)) (node (lf 16577798375) (lf 1071947981182058534) (lf 16577798375) (lf 16577798375))) (node (node (lf 11745222795) (lf 864780748853870616) (lf 1048624) (lf 11745222795)) (node (lf 131404458745999) (lf 7822284261949826400280) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 139653010145376) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 1044949473161969744) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836371475) (lf 878307491728326696) (lf 828752499980042276) (lf 47830836371475)) (node (lf 12416622745) (lf 8265006121918684200988) (lf 12416622745) (lf 12416622745)) (node (lf 9076770979996205891734) (lf 1130522263121756172) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678910) (lf 891787497708060680) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1288046537603203086) (lf 963869282075697204) (lf 118755846455344) (lf 1288046537603203086)) (node (lf 11806492703664705568816) (lf 94569274638376) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1013431976714764496) (lf 1130522263792844822) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506477) (lf 81373390077966) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7305658333200028598407) (lf 3244397) (lf 936831191234248726) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 6420178589958019465240) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124497688531337228) (lf 123156980039726) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1908905) (lf 127553751547952) (lf 1908905) (lf 1908905))) (node (node (lf 13959790728) (lf 711654507528044572) (lf 134153572876356) (lf 13959790728)) (node (lf 1466419) (lf 86871887822876) (lf 1466419) (lf 1466419)) (node (lf 12544308436063486623764) (lf 8265105231896812109908) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 134705544077493) (lf 1130537662727225452) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 13745439023113) (lf 11544059948) (lf 972868784883105830) (lf 13745439023113)) (node (lf 1564843) (lf 7527028273677414498334) (lf 1564843) (lf 1564843)) (node (lf 14564384981) (lf 85221681004558) (lf 14564384981) (lf 14564384981)) (node (lf 3416479) (lf 7969876220142187741192) (lf 3416479) (lf 3416479))) (node (node (lf 1400995) (lf 14362001475) (lf 8781623057767711047736) (lf 1400995)) (node (lf 1728707) (lf 9371756729744811786280) (lf 1728707) (lf 1728707)) (node (lf 1925349) (lf 13153894427) (lf 1925349) (lf 1925349)) (node (lf 3391803) (lf 828740400520232974) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286739) (lf 3506497) (lf 8781623034677966864398) (lf 286739)) (node (lf 88255274414894044227608610) (lf 17046986878) (lf 891820486949388356) (lf 88255274414894044227608610)) (node (lf 97926681115943859833552900) (lf 139649252048936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990887) (lf 16845946950) (lf 1990887) (lf 1990887))) (node (node (lf 11342520455) (lf 3482023) (lf 7305793441184017317910) (lf 11342520455)) (node (lf 828755251310133384) (lf 7822131139562495524888) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 121510062301381) (lf 8265006131814288850990) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943819) (lf 10402922544) (lf 16040943819) (lf 16040943819))) (node (node (lf 5570224147) (lf 783715955829489692) (lf 127556637229126) (lf 5570224147)) (node (lf 16308920467) (lf 8264852999531353325596) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 698136016694919176) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798732086116386390102) (lf 630578717843881992) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 48932092846103) (lf 918828887084204067) (lf 7231952430489609371686) (lf 48932092846103)) (node (lf 2056371) (lf 6420241643651337650206) (lf 2056371) (lf 2056371)) (node (lf 15101272277) (lf 1130511268139532302) (lf 15101272277) (lf 15101272277)) (node (lf 3178761) (lf 7969885227341442498568) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 134150351650836) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 1008913531800387648) (lf 936857582734803014) (lf 8412526037914533249156)) (node (lf 1035945575395639430) (lf 6641611587432091074604) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693605) (lf 747687708499165220) (lf 7315693605) (lf 7315693605))) (node (node (lf 42334217674763) (lf 3441021) (lf 127554355527716) (lf 42334217674763)) (node (lf 59926403964941) (lf 7527046284777389129752) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449747471) (lf 7822284277342989189172) (lf 7449747471) (lf 7449747471)) (node (lf 1067481769849749676) (lf 1130522266879852612) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 83418980840614172431630340) (lf 1144003926019784732) (lf 130857453863016) (lf 83418980840614172431630340)) (node (lf 101716973740181) (lf 7527046286976412385308) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 936833943771676680) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443580633) (lf 90169080578056) (lf 16443580633) (lf 16443580633))) (node (node (lf 119309428007061) (lf 11678277678) (lf 882806686598234160) (lf 119309428007061)) (node (lf 12953559221) (lf 7084360459103108497438) (lf 12953559221) (lf 12953559221)) (node (lf 2056403) (lf 1130494775867523092) (lf 2056403) (lf 2056403)) (node (lf 3375389) (lf 81373255860236) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 9076680871163843870740) (lf 10000375941)) (node (lf 1384489) (lf 963886874261880899) (lf 1098997064925085784) (lf 1384489)) (node (lf 5973254153) (lf 112161729380396) (lf 5973254153) (lf 5973254153)) (node (lf 7449944167) (lf 1130504672680280102) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758734477) (lf 756694357796782104) (lf 11141120038) (lf 13758734477)) (node (lf 1433647) (lf 7822230218754297856024) (lf 1433647) (lf 1433647)) (node (lf 1843409) (lf 123158187999296) (lf 1843409) (lf 1843409)) (node (lf 15906709713) (lf 1071965573368102982) (lf 15906709713) (lf 15906709713))) (node (node (lf 117110136283269) (lf 1008893184392585246) (lf 8560036937906308562980) (lf 117110136283269)) (node (lf 35737953542185) (lf 8264952078723155656732) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441649815) (lf 10403020812) (lf 119311441649815) (lf 119311441649815)) (node (lf 208915800096828) (lf 7969732104954111623176) (lf 208915800096828) (lf 208915800096828))) (node (node (lf 10478020865789331144716) (lf 864790088797028387) (lf 1044943972181000240) (lf 10478020865789331144716)) (node (lf 17114341567) (lf 7822338308443889827870) (lf 17114341567) (lf 17114341567)) (node (lf 14967038111) (lf 747682760361295894) (lf 14967038111) (lf 14967038111)) (node (lf 3309861) (lf 8707691942095406694412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4765048839) (lf 3195235) (lf 135249997512726) (lf 4765048839)) (node (lf 57727112224777) (lf 6420169582758764707864) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053954476615417994) (lf 8265105209906579554348) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040911015) (lf 137999850405926) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 954852741401444376) (lf 127555697705016) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 7896125281440327368728) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610195) (lf 7896161332227578953792) (lf 64327403610195) (lf 64327403610195)) (node (lf 7852679253) (lf 1098992668690514000) (lf 7852679253) (lf 7852679253))) (node (node (lf 118208171548823) (lf 1008898686447255592) (lf 7969885242734605287460) (lf 118208171548823)) (node (lf 516157) (lf 9371864809538799108124) (lf 516157) (lf 516157)) (node (lf 5973401685) (lf 1107970729880502284) (lf 5973401685) (lf 5973401685)) (node (lf 8658083905) (lf 1071931485487235080) (lf 8658083905) (lf 8658083905))) (node (node (lf 855771350710796430) (lf 1144013272338382900) (lf 7305793459875714990136) (lf 855771350710796430)) (node (lf 12953567420) (lf 8264916056523206393896) (lf 12953567420) (lf 12953567420)) (node (lf 123709823844560) (lf 1130537656955863062) (lf 123709823844560) (lf 123709823844560)) (node (lf 3211569) (lf 107761669537806) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 675621311187435540) (lf 1204357)) (node (lf 99517413531813) (lf 918839882200670272) (lf 936856483223175236) (lf 99517413531813)) (node (lf 954875284410613892) (lf 8265006128515753967656) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1925315) (lf 14496784472) (lf 1925315) (lf 1925315))) (node (node (lf 92919001325701) (lf 3342709) (lf 7674737329858134196246) (lf 92919001325701)) (node (lf 1044936279962452104) (lf 6420223625954293252120) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 130306960629957) (lf 9371864819434403758126) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742797) (lf 1130512370469748792) (lf 7315742797) (lf 7315742797))) (node (node (lf 12013723795) (lf 10940022812) (lf 13288603718) (lf 12013723795)) (node (lf 64325255864371) (lf 6641584557038233780252) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307415701) (lf 10402988040) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114783975) (lf 81372987424776) (lf 17114783975) (lf 17114783975))) (node (node (lf 48932092846089) (lf 954857684640227372) (lf 828753599491670054) (lf 48932092846089)) (node (lf 9224227824150015983770) (lf 7527046288075924013086) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 680011) (lf 972862741193359374) (lf 680011) (lf 680011)) (node (lf 3195149) (lf 7969930263337716285448) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3375445) (lf 9076536755975767752724) (lf 2483101701)) (node (lf 10847144907794660253730) (lf 954875282128011340) (lf 1062958372301406278) (lf 10847144907794660253730)) (node (lf 7047012421) (lf 7822203208151649861676) (lf 7047012421) (lf 7047012421)) (node (lf 15906709733) (lf 891802896575283236) (lf 15906709733) (lf 15906709733))) (node (node (lf 9887652997285959254020) (lf 3359103) (lf 135250937036836) (lf 9887652997285959254020)) (node (lf 59926403915789) (lf 9371720692151699734552) (lf 59926403915789) (lf 59926403915789)) (node (lf 1504246260973486094) (lf 7822338320538517733428) (lf 1504246260973486094) (lf 1504246260973486094)) (node (lf 8523735087) (lf 1130533261996294212) (lf 8523735087) (lf 8523735087))) (node (node (lf 99516339626131) (lf 774706001822973982) (lf 134156257230956) (lf 99516339626131)) (node (lf 134702859493557) (lf 95667980976156) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426781003847) (lf 1044920334828765192) (lf 65426781003847) (lf 65426781003847)) (node (lf 135256306680024) (lf 107761266884616) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 972878684850667668) (lf 878307492130979886) (lf 1044936275599491120) (lf 972878684850667668)) (node (lf 12685058205) (lf 9371756724247253647390) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956932425629850) (lf 891797948303196180) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3490077) (lf 107761535320076) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 9076843000750429503508) (lf 13221666949)) (node (lf 57727112241189) (lf 1144030864524427348) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047094281) (lf 139649520484396) (lf 7047094281) (lf 7047094281)) (node (lf 7986864231) (lf 1130512369261789222) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552966797) (lf 783715955561054232) (lf 13959299120) (lf 112711552966797)) (node (lf 61026184060943) (lf 105563317338136) (lf 61026184060943) (lf 61026184060943)) (node (lf 7718232147) (lf 123158993305676) (lf 7718232147) (lf 7718232147)) (node (lf 15973810384) (lf 1107994370387132486) (lf 15973810384) (lf 15973810384))) (node (node (lf 7822230218758660702340) (lf 774711505823563816) (lf 891802890870849572) (lf 7822230218758660702340)) (node (lf 1405154423310975000) (lf 116558702215196) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804116164759) (lf 828747552983023628) (lf 135804116164759) (lf 135804116164759)) (node (lf 1720445434923499630) (lf 6789149491433807593480) (lf 1720445434923499630) (lf 1720445434923499630))) (node (node (lf 103914386137229) (lf 918833285130780707) (lf 972891874627551280) (lf 103914386137229)) (node (lf 1144019871287591070) (lf 7896161313535881281566) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585337444088873040) (lf 1130504671606538262) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3227943) (lf 7969885229540465754124) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355786375) (lf 3342691) (lf 6789140491931134230550) (lf 13355786375)) (node (lf 57728185999369) (lf 7526974227183351070744) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535388872717) (lf 7084360467899201519662) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908841) (lf 138001863180336) (lf 1908841) (lf 1908841))) (node (node (lf 14026924169) (lf 1008895936929988632) (lf 12349079608) (lf 14026924169)) (node (lf 35737416622121) (lf 9371900836136794882072) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327135158293) (lf 9371909865326282195008) (lf 64327135158293) (lf 64327135158293)) (node (lf 13724904574675183108148) (lf 1130533263338471512) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 711652314142883974) (lf 783720896249823267) (lf 8781623046772594769956) (lf 711652314142883974)) (node (lf 11584834534455200006170) (lf 9371909845535072895004) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5973401625) (lf 1130485979371716622) (lf 5973401625) (lf 5973401625)) (node (lf 3187075) (lf 7231952413996934955016) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140077751713934) (lf 13087801408) (lf 9076680890955053170744) (lf 8191210140077751713934)) (node (lf 565315) (lf 7527055300772736909352) (lf 565315) (lf 565315)) (node (lf 876647) (lf 11141341222) (lf 876647) (lf 876647)) (node (lf 3195187) (lf 130851414065166) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3375437) (lf 101165002326036) (lf 1204359)) (node (lf 125906229469349) (lf 954870336271843392) (lf 972885280242204740) (lf 125906229469349)) (node (lf 1630279) (lf 8265060171711282511912) (lf 1630279) (lf 1630279)) (node (lf 1597603) (lf 15838961772) (lf 1597603) (lf 1597603))) (node (node (lf 5033271307) (lf 3277175) (lf 972859991474765846) (lf 5033271307)) (node (lf 11611234443) (lf 7822176175558769311768) (lf 11611234443) (lf 11611234443)) (node (lf 8117504253868195217548) (lf 9371954891426951331886) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315497005) (lf 1130534360702631992) (lf 7315497005) (lf 7315497005))) (node (node (lf 15944596496403) (lf 918820090991370268) (lf 130855843250256) (lf 15944596496403)) (node (lf 64325255864357) (lf 7822176177757792567324) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470204565) (lf 1130494775062216712) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323415) (lf 666607520231620616) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10330573028832560971784) (lf 1008900885470511148) (lf 891803994274971686) (lf 10330573028832560971784)) (node (lf 4362575901) (lf 9371720695450234617886) (lf 4362575901) (lf 4362575901)) (node (lf 1810635) (lf 1062934733740933134) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 9076734907762302648328) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3539285) (lf 972858889278455828) (lf 4630618117)) (node (lf 96218610196615) (lf 963882476215304259) (lf 8781623070961850581072) (lf 96218610196615)) (node (lf 5436399625) (lf 98967589650476) (lf 5436399625) (lf 5436399625)) (node (lf 16443613413) (lf 1062939682415673380) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758472331) (lf 3506559) (lf 107763280150566) (lf 13758472331)) (node (lf 130304812884133) (lf 7527055291976643887128) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 8265096207105371308084) (lf 1712209) (lf 1712209)) (node (lf 16040911023) (lf 107762542444612) (lf 16040911023) (lf 16040911023))) (node (node (lf 99516339658901) (lf 10603749406) (lf 135255903092846) (lf 99516339658901)) (node (lf 134702322458773) (lf 7895990175650529263644) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617969311018801217558) (lf 1130534357481406472) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 135255501242552) (lf 127552476479496) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1269787) (lf 918841538044854318) (lf 936856480001851440) (lf 1269787)) (node (lf 4362592303) (lf 117658348077086) (lf 4362592303) (lf 4362592303)) (node (lf 14832804045) (lf 972862741596012564) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 135249326424076) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1006706695) (lf 3375457) (lf 107762206408726) (lf 1006706695)) (node (lf 31338833174537) (lf 1008923977362178134) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101532535097922191368) (lf 8265006130714777223212) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 7986798631) (lf 1044926383417786406) (lf 7986798631) (lf 7986798631))) (node (node (lf 2080497671) (lf 10939990040) (lf 15972810800) (lf 2080497671)) (node (lf 131403384971431) (lf 123155503644696) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309199059) (lf 139652204838996) (lf 16309199059) (lf 16309199059)) (node (lf 7852679251) (lf 138001997889606) (lf 7852679251) (lf 7852679251))) (node (node (lf 17044108140563) (lf 810740302842593320) (lf 1107975676205858852) (lf 17044108140563)) (node (lf 12953526453) (lf 7527136358968959959068) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002144061571270) (lf 1130512367516958732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204310388959) (lf 747672313524437000) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 990895282651873420) (lf 954862087988478004) (lf 1044953867785797680) (lf 990895282651873420)) (node (lf 96718788228421268288241712) (lf 9371954882630858309662) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1585337444088873040) (lf 1130512368188047382) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3457321) (lf 8560262104693537964044) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 7969741119849947774998) (lf 11208417415)) (node (lf 128104447402149) (lf 9371648634557661675544) (lf 128104447402149) (lf 128104447402149)) (node (lf 12248998395249496195084) (lf 112161863598126) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15638257833) (lf 138002668585008) (lf 15638257833) (lf 15638257833))) (node (node (lf 114358739894408) (lf 1143997876692082712) (lf 127556503011396) (lf 114358739894408)) (node (lf 1369129474381430828) (lf 6346391615862070296604) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 64327135043605) (lf 8265105227498765598796) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 1071984265065775208) (lf 16443547861) (lf 16443547861))) (node (node (lf 963857191877664902) (lf 810742501865848876) (lf 828753594659766310) (lf 963857191877664902)) (node (lf 1548443) (lf 6641584558137745408030) (lf 1548443) (lf 1548443)) (node (lf 6510288921) (lf 738675560569667598) (lf 6510288921) (lf 6510288921)) (node (lf 3293443) (lf 828737106817253384) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 14228414548) (lf 7969930289725995352120) (lf 417827)) (node (lf 1614019) (lf 7527082322370501181480) (lf 1614019) (lf 1614019)) (node (lf 942115) (lf 2056240) (lf 942115) (lf 942115)) (node (lf 3211577) (lf 7969732108252646506510) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 118757188632596) (lf 1335435)) (node (lf 125906229436549) (lf 963877535526600768) (lf 1098986069808808004) (lf 125906229436549)) (node (lf 127008023044231) (lf 9371900844932887904296) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047258181) (lf 16510050422) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624270987) (lf 3219847) (lf 107763145932836) (lf 13624270987)) (node (lf 8633859947400709554314) (lf 6420241640352802766872) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8707854109071898083468) (lf 117659824472116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 130307900154029) (lf 1130512371275055172) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 46731190542357) (lf 963859940924637212) (lf 130856380121176) (lf 46731190542357)) (node (lf 93091568025198314593337364) (lf 6420241642551826022428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9002984002601856041108) (lf 882790748243132424) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577896633) (lf 7674521149379438624776) (lf 16577896633) (lf 16577896633))) (node (node (lf 101715094462601) (lf 1144008871808360492) (lf 8781623047872106397734) (lf 101715094462601)) (node (lf 499765) (lf 7527055295275178770462) (lf 499765) (lf 499765)) (node (lf 1827019) (lf 1130485979774369812) (lf 1827019) (lf 1827019)) (node (lf 3326231) (lf 1044909888931430408) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3473751) (lf 7674674278363839266836) (lf 9463472261)) (node (lf 1035923583082487970) (lf 1008918479804039244) (lf 1098992666878574672) (lf 1035923583082487970)) (node (lf 5973352517) (lf 7896017206044386557996) (lf 5973352517) (lf 5973352517)) (node (lf 16443547813) (lf 90170356400164) (lf 16443547813) (lf 16443547813))) (node (node (lf 11610988677) (lf 702645109250031640) (lf 127554489745446) (lf 11610988677)) (node (lf 1062944631225090188) (lf 9371729699350954491928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223437) (lf 9371954894725486215220) (lf 6510223437) (lf 6510223437)) (node (lf 1144045712696983726) (lf 1130522267014070342) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136316053) (lf 918821190502998046) (lf 16509829238) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 7084360458003596869660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441748119) (lf 85221279006728) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056427) (lf 9127854088) (lf 2056427) (lf 2056427))) (node (node (lf 1302683) (lf 1144009971319816227) (lf 1107993268392067120) (lf 1302683)) (node (lf 8523341871) (lf 7822284265248361283614) (lf 8523341871) (lf 8523341871)) (node (lf 15101321431) (lf 1130538756333289492) (lf 15101321431) (lf 15101321431)) (node (lf 3178789) (lf 828739301008605196) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543626759) (lf 3490145) (lf 127553416003606) (lf 1543626759)) (node (lf 26940786647049) (lf 1144037461594194016) (lf 26940786647049) (lf 26940786647049)) (node (lf 876619) (lf 8265060173910305767468) (lf 876619) (lf 876619)) (node (lf 15638257863) (lf 1130534359494672422) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671480967) (lf 878307490654584856) (lf 107764488110136) (lf 10671480967)) (node (lf 855780147877691534) (lf 7896071238244798824472) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 7822338327135587500096) (lf 16309182611) (lf 16309182611)) (node (lf 16577880275) (lf 1130531063778312272) (lf 16577880275) (lf 16577880275))) (node (node (lf 10256777027746147745798) (lf 918826693899681832) (lf 7305793448880598712356) (lf 10256777027746147745798)) (node (lf 12953526441) (lf 9371810766343270563868) (lf 12953526441) (lf 12953526441)) (node (lf 9076798002144061472918) (lf 1044920335097200652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148555360443547838) (lf 936823494652854280) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1288063580369010710) (lf 1008905279020367907) (lf 1099005860212703280) (lf 1288063580369010710)) (node (lf 11806492703664571351088) (lf 7084324435803647606824) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1013431976714764496) (lf 1044920335768289302) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457327) (lf 90169483231246) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1122313) (lf 3260781) (lf 972859988790083606) (lf 1122313)) (node (lf 101716168319113) (lf 6641539518842936737816) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912724082885) (lf 139649654702126) (lf 114912724082885) (lf 114912724082885)) (node (lf 1925227) (lf 129752774836272) (lf 1925227) (lf 1925227))) (node (node (lf 1204243) (lf 878288799225069596) (lf 135253084520516) (lf 1204243)) (node (lf 7717953587) (lf 7084261378811794538524) (lf 7717953587) (lf 7717953587)) (node (lf 12544308434414017740820) (lf 9371909876321398472788) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1103514964915290292) (lf 1130538762373087342) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 31337759301653) (lf 864785690750451747) (lf 1044926379994775590) (lf 31337759301653)) (node (lf 1564827) (lf 7822176178857304195102) (lf 1564827) (lf 1564827)) (node (lf 119311441764505) (lf 137998239137806) (lf 119311441764505) (lf 119311441764505)) (node (lf 3449251) (lf 8560172030501967134728) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 15033172003) (lf 7674737355146901635140) (lf 1466531)) (node (lf 1613893) (lf 105564391079976) (lf 1613893) (lf 1613893)) (node (lf 1990885) (lf 13154607172) (lf 1990885) (lf 1990885)) (node (lf 3506491) (lf 972855590743572494) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 972855593428254734) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 17046683715) (lf 7969930296323065118788) (lf 88255274378863047984037892)) (node (lf 125908377247941) (lf 7527136365566029725736) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 13959913552) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3178869) (lf 7674728322658879438870) (lf 92919001325703)) (node (lf 1044936279962468516) (lf 7895918115857467949080) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130306155323589) (lf 9371810776238875213870) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943787) (lf 882806692436803640) (lf 16040943787) (lf 16040943787))) (node (node (lf 10134659219) (lf 878297595318222876) (lf 129755660517446) (lf 10134659219)) (node (lf 1089970077883973778) (lf 9371657643955939688476) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 121510599237829) (lf 1130481580922486792) (lf 121510599237829) (lf 121510599237829)) (node (lf 1684411689229664342) (lf 630578723212591112) (lf 1684411689229664342) (lf 1684411689229664342))) (node (node (lf 31337759285257) (lf 918828892922937388) (lf 7674674288259443916838) (lf 31337759285257)) (node (lf 1400987) (lf 6641602572536254922782) (lf 1400987) (lf 1400987)) (node (lf 14564368537) (lf 891797947900542990) (lf 14564368537) (lf 14564368537)) (node (lf 3211529) (lf 8560181037701221892104) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3162451) (lf 135249863294996) (lf 1089541)) (node (lf 8412526040113556504708) (lf 1144019869408149568) (lf 8560262136579375169606) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 95669054717996) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852564549) (lf 90170355744804) (lf 7852564549) (lf 7852564549))) (node (node (lf 42333143932933) (lf 3473789) (lf 129753378816036) (lf 42333143932933)) (node (lf 26941055082509) (lf 7822194189957278826520) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449698319) (lf 7896071253637961613364) (lf 7449698319) (lf 7449698319)) (node (lf 1957999) (lf 1044942876092203076) (lf 1957999) (lf 1957999))) (node (node (lf 86321931657363) (lf 1144000075715338268) (lf 135255500439656) (lf 86321931657363)) (node (lf 99517816152213) (lf 7895981168451274506268) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 1130517864806744072) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443580601) (lf 91268592222216) (lf 16443580601) (lf 16443580601))) (node (node (lf 119309428007049) (lf 864786790262095907) (lf 891813885987192880) (lf 119309428007049)) (node (lf 12953559213) (lf 7527082316872943042590) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 1130504671472320532) (lf 1728667) (lf 1728667)) (node (lf 3391773) (lf 675616913140924428) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 882786899415564308) (lf 11074117765)) (node (lf 26940786663461) (lf 963886881576763476) (lf 1099008060041363564) (lf 26940786663461)) (node (lf 7046995977) (lf 116559775957036) (lf 7046995977) (lf 7046995977)) (node (lf 7986815079) (lf 882796796832153638) (lf 7986815079) (lf 7986815079))) (node (node (lf 95118293049477) (lf 774708756306296856) (lf 12348489776) (lf 95118293049477)) (node (lf 26941189349415) (lf 7896017195049270280216) (lf 26941189349415) (lf 26941189349415)) (node (lf 1728595) (lf 139650862661696) (lf 1728595) (lf 1728595)) (node (lf 15973843176) (lf 1130534361642156102) (lf 15973843176) (lf 15973843176))) (node (node (lf 6641530511650192507012) (lf 1144003926154002462) (lf 9002758795676143108132) (lf 6641530511650192507012)) (node (lf 35737953542169) (lf 9371756723147742019612) (lf 35737953542169) (lf 35737953542169)) (node (lf 135804250415255) (lf 738675560435449868) (lf 135804250415255) (lf 135804250415255)) (node (lf 208914994790460) (lf 9002749773083725561864) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1279038238836817932) (lf 864790095440904244) (lf 1062958370958917680) (lf 1279038238836817932)) (node (lf 12819226783) (lf 7896125284738862252062) (lf 12819226783) (lf 12819226783)) (node (lf 17114587295) (lf 1130494776001740822) (lf 17114587295) (lf 17114587295)) (node (lf 3326245) (lf 828739305840508940) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9597689991) (lf 3228003) (lf 10067378198) (lf 9597689991)) (node (lf 31339370061833) (lf 6641530511643681980440) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679437) (lf 9371909854331165917228) (lf 1679437) (lf 1679437)) (node (lf 16577781959) (lf 101165472088112) (lf 16577781959) (lf 16577781959))) (node (node (lf 783713206178758790) (lf 954846689523949592) (lf 129754720993336) (lf 783713206178758790)) (node (lf 8781505959233624260750) (lf 9371864807339775852568) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 8265096213702441074752) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852679221) (lf 1130537660848177232) (lf 7852679221) (lf 7852679221))) (node (node (lf 118207768879239) (lf 1008913530189774888) (lf 8560181053094384680996) (lf 118207768879239)) (node (lf 499739) (lf 8265096193911231774748) (lf 499739) (lf 499739)) (node (lf 48934106603545) (lf 85221547442188) (lf 48934106603545) (lf 48934106603545)) (node (lf 70927023611969) (lf 1098953083654111240) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999886538786652302) (lf 12885426211) (lf 7674728341350577111096) (lf 999886538786652302)) (node (lf 12953567416) (lf 9371720700947792756776) (lf 12953567416) (lf 12953567416)) (node (lf 843877) (lf 1130538756467507222) (lf 843877) (lf 843877)) (node (lf 3244337) (lf 108861181181966) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 90169885884436) (lf 1335429)) (node (lf 95119098552453) (lf 918841539252813888) (lf 8560262135479863541828) (lf 95119098552453)) (node (lf 1026932878448541828) (lf 9371810772940340330536) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1925283) (lf 16846094424) (lf 1925283) (lf 1925283))) (node (node (lf 11342651529) (lf 3162487) (lf 8560181045397803286550) (lf 11342651529)) (node (lf 3154485291) (lf 92369177608216) (lf 3154485291) (lf 3154485291)) (node (lf 121509793800333) (lf 7896161322331974303790) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315742765) (lf 1130517868027969592) (lf 7315742765) (lf 7315742765))) (node (node (lf 14161207443) (lf 10469531676) (lf 118761215164496) (lf 14161207443)) (node (lf 64324987412517) (lf 92369446043676) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 16845438984) (lf 134704738771093) (lf 134704738771093)) (node (lf 17114783959) (lf 7231790284410349322248) (lf 17114783959) (lf 17114783959))) (node (node (lf 10330428896601853558792) (lf 954870334929666092) (lf 7969876236634862157862) (lf 10330428896601853558792)) (node (lf 1548349) (lf 7822194193255813709854) (lf 1548349) (lf 1548349)) (node (lf 190221015138330) (lf 1130522263255973902) (lf 190221015138330) (lf 190221015138330)) (node (lf 3244301) (lf 8560226073697495678984) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3391829) (lf 9076545763175022510100) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 954875276826345539) (lf 1071965571556163654) (lf 88859811084653856798556166)) (node (lf 4765294601) (lf 7895990184446622285868) (lf 4765294601) (lf 4765294601)) (node (lf 16443580645) (lf 1130512369127571492) (lf 16443580645) (lf 16443580645))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 11006902308) (lf 9887797121270128132100)) (node (lf 90673421238059478307651596) (lf 6641611576436974796824) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1504262754050588686) (lf 7896125296833490157620) (lf 1504262754050588686) (lf 1504262754050588686)) (node (lf 17114718443) (lf 1071964473856475204) (lf 17114718443) (lf 17114718443))) (node (node (lf 117108525670547) (lf 878296495940796446) (lf 135255768875116) (lf 117108525670547)) (node (lf 101716973625493) (lf 7084333436405832597532) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 1062934733338279944) (lf 65426781003799) (lf 65426781003799)) (node (lf 135256306679992) (lf 108860778528776) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 7969822186296669536392) (lf 918829986595848227) (lf 1098979471933243440) (lf 7969822186296669536392)) (node (lf 12684992669) (lf 105563719991326) (lf 12684992669) (lf 12684992669)) (node (lf 15101305045) (lf 1130512368053829652) (lf 15101305045) (lf 15101305045)) (node (lf 3522845) (lf 108861046964236) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 1098959681529741332) (lf 13221798021)) (node (lf 31339370061863) (lf 1144030862041055299) (lf 31339370061863) (lf 31339370061863)) (node (lf 7047159817) (lf 7527136367765052981292) (lf 7047159817) (lf 7047159817)) (node (lf 7449927751) (lf 936839992360697894) (lf 7449927751) (lf 7449927751))) (node (node (lf 7527046286980775231620) (lf 810737553325326360) (lf 14496235568) (lf 7527046286980775231620)) (node (lf 61026049777679) (lf 112160387203096) (lf 61026049777679) (lf 61026049777679)) (node (lf 5839151123) (lf 139651667968076) (lf 5839151123) (lf 5839151123)) (node (lf 15839592656) (lf 1130538759688732742) (lf 15839592656) (lf 15839592656))) (node (node (lf 7822230220957683957892) (lf 878296496611885096) (lf 972867685371478052) (lf 7822230220957683957892)) (node (lf 11511056563710483300376) (lf 117658213859356) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 135804653068487) (lf 882790748511567884) (lf 135804653068487) (lf 135804653068487)) (node (lf 1720445434923499582) (lf 7231871349203642138632) (lf 1720445434923499582) (lf 1720445434923499582))) (node (node (lf 846763051944411276) (lf 918833290969448500) (lf 1044949469739221040) (lf 846763051944411276)) (node (lf 1581121) (lf 8265096195010743402526) (lf 1581121) (lf 1581121)) (node (lf 193520556769360) (lf 882790749182656534) (lf 193520556769360) (lf 193520556769360)) (node (lf 3260711) (lf 891789700623810572) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10134610055) (lf 3178857) (lf 7969732112650693017622) (lf 10134610055)) (node (lf 89464347826474012186542088) (lf 7822122132363240767512) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 59928820162573) (lf 7527082325669036064814) (lf 59928820162573) (lf 59928820162573)) (node (lf 1621353597059760168) (lf 108862053597232) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 14026907785) (lf 1008913529116033048) (lf 108864805060676) (lf 14026907785)) (node (lf 35737416605737) (lf 9371909843336049639448) (lf 35737416605737) (lf 35737416605737)) (node (lf 64327403610181) (lf 9371954901322555981888) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662549) (lf 1130534362850115672) (lf 16443662549) (lf 16443662549))) (node (node (lf 7895918115861830975622) (lf 783720904101576748) (lf 972867688056160292) (lf 7895918115861830975622)) (node (lf 1564861) (lf 9371954881531346681884) (lf 1564861) (lf 1564861)) (node (lf 6510288981) (lf 9529679886) (lf 6510288981) (lf 6510288981)) (node (lf 3195139) (lf 7305739390291907379208) (lf 3195139) (lf 3195139))) (node (node (lf 303139) (lf 13690830883) (lf 882806690624864312) (lf 303139)) (node (lf 581699) (lf 7895990182247599030312) (lf 581699) (lf 581699)) (node (lf 942183) (lf 16845684774) (lf 942183) (lf 942183)) (node (lf 3277107) (lf 135249460641806) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1335431) (lf 3391821) (lf 107762072190996) (lf 1335431)) (node (lf 99517413499013) (lf 963875879145439267) (lf 1044942874280263748) (lf 99517413499013)) (node (lf 712775) (lf 9371864816135868874792) (lf 712775) (lf 712775)) (node (lf 8929278100447367282850) (lf 15973179502) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 9597722763) (lf 3342711) (lf 91270471270436) (lf 9597722763)) (node (lf 15772000427) (lf 7895963151853741735960) (lf 15772000427) (lf 15772000427)) (node (lf 8707800064226900869260) (lf 105565196386356) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429720636300764741676) (lf 1130537659237564472) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 29139004465171) (lf 918841536836894748) (lf 135253889826896) (lf 29139004465171)) (node (lf 64325255864341) (lf 7895963154052764991516) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002018649834406084) (lf 85221278351368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1144050111280365782) (lf 82472499068936) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 84122774184073) (lf 1008900880973979692) (lf 7969930279830390702118) (lf 84122774184073)) (node (lf 532541) (lf 6641611579735509680158) (lf 532541) (lf 532541)) (node (lf 2056413) (lf 1071941932995690510) (lf 2056413) (lf 2056413)) (node (lf 3277077) (lf 936823497874341896) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 81372450783252) (lf 2483200005)) (node (lf 127005338443943) (lf 963882483530252364) (lf 9002983999846767853648) (lf 127005338443943)) (node (lf 7047159879) (lf 7084360466799689891884) (lf 7047159879) (lf 7047159879)) (node (lf 15906676933) (lf 1071946881670430756) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049483) (lf 3539327) (lf 108862791794726) (lf 95118293049483)) (node (lf 130303739076749) (lf 7822203197156533583896) (lf 130303739076749) (lf 130303739076749)) (node (lf 663629) (lf 9371900851529957670964) (lf 663629) (lf 663629)) (node (lf 17114718383) (lf 936857584546742342) (lf 17114718383) (lf 17114718383))) (node (node (lf 117108525703317) (lf 864780749256523806) (lf 15972958318) (lf 117108525703317)) (node (lf 6936804533563976614036) (lf 8264925057125391384604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104419557713788950) (lf 1130537656016338952) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 134155989614776) (lf 130851011411976) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 237595) (lf 963865983540813870) (lf 972885277557686320) (lf 237595)) (node (lf 4362592287) (lf 123155906297886) (lf 4362592287) (lf 4362592287)) (node (lf 14832803997) (lf 1044920335634071572) (lf 14832803997) (lf 14832803997)) (node (lf 3473695) (lf 9396289548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1543577607) (lf 3408225) (lf 108861718052886) (lf 1543577607)) (node (lf 57728185999399) (lf 1144031964036055126) (lf 57728185999399) (lf 57728185999399)) (node (lf 12101532535098593280008) (lf 9371810775139363586092) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 6912794663) (lf 1130531060959739942) (lf 6912794663) (lf 6912794663))) (node (node (lf 3154370575) (lf 10201096216) (lf 16375513136) (lf 3154370575)) (node (lf 131403384971407) (lf 139648178307096) (lf 131403384971407) (lf 131403384971407)) (node (lf 14295916691) (lf 123159664394326) (lf 14295916691) (lf 14295916691)) (node (lf 7852679219) (lf 972891879123910736) (lf 7852679219) (lf 7852679219))) (node (node (lf 17044108140551) (lf 11275624488) (lf 90168543805476) (lf 17044108140551)) (node (lf 101716973658265) (lf 7822284264148849655836) (lf 101716973658265) (lf 101716973658265)) (node (lf 8191327264458147414166) (lf 936833944040112140) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310388927) (lf 828737101985349640) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8117414155484147122316) (lf 954862082686738484) (lf 1062968266563715120) (lf 8117414155484147122316)) (node (lf 11806492703664705601592) (lf 6420241649148895789096) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123710025179345) (lf 936833944711200790) (lf 123710025179345) (lf 123710025179345)) (node (lf 3326251) (lf 8707836057283482812428) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 828744798566744086) (lf 13355901063)) (node (lf 101716168335497) (lf 6198817661073102192664) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249124497688531386380) (lf 116559910174766) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1908965) (lf 118757658394672) (lf 1908965) (lf 1908965))) (node (node (lf 13959807116) (lf 1144021517937393688) (lf 129755526299716) (lf 13959807116)) (node (lf 1369129474381430824) (lf 6420178592157042720796) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 12544308436063486623812) (lf 9371909871923351961676) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443547829) (lf 1099005862830047336) (lf 16443547829) (lf 16443547829))) (node (node (lf 963857191810515078) (lf 810742495423397932) (lf 882796790993518630) (lf 963857191810515078)) (node (lf 2056381) (lf 92369580261406) (lf 2056381) (lf 2056381)) (node (lf 12691792317210438565912) (lf 747682759824424974) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3326211) (lf 7305793433487435923464) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 14227767363) (lf 8560226100085774745656) (lf 1351843)) (node (lf 1630403) (lf 7822230227550390878248) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 12349300792) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277113) (lf 747675606690611214) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1597579) (lf 3359055) (lf 127553281785876) (lf 1597579)) (node (lf 6641602578041397330052) (lf 1008911876090232867) (lf 7969930297422576746566) (lf 6641602578041397330052)) (node (lf 126458200121538) (lf 8265105207707556298792) (lf 126458200121538) (lf 126458200121538)) (node (lf 7047258149) (lf 16846340214) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 108862657576996) (lf 7453250302387237781643)) (node (lf 1417261) (lf 6641602569237720039448) (lf 1417261) (lf 1417261)) (node (lf 7449747531) (lf 123157382692916) (lf 7449747531) (lf 7449747531)) (node (lf 15906676941) (lf 936856485035114564) (lf 15906676941) (lf 15906676941))) (node (node (lf 46732801155093) (lf 963856087936163868) (lf 135254426697816) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 6641602571436743295004) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 9003002017000365523092) (lf 1130511267736879112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577798361) (lf 7969669054559328321544) (lf 16577798361) (lf 16577798361))) (node (node (lf 119307280507017) (lf 1144021519279570988) (lf 972868787567788070) (lf 119307280507017)) (node (lf 4094009373) (lf 8264925058224903012382) (lf 4094009373) (lf 4094009373)) (node (lf 2056415) (lf 9932333076) (lf 2056415) (lf 2056415)) (node (lf 3375385) (lf 1062924287440945160) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 9002839851673342902292) (lf 10000343173)) (node (lf 8486285992611741450374) (lf 1144026466477916236) (lf 8707908156658962727000) (lf 8486285992611741450374)) (node (lf 7047094341) (lf 8264952087519248678956) (lf 7047094341) (lf 7047094341)) (node (lf 15369543845) (lf 91269867372582) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758472325) (lf 711652306357305368) (lf 130853024677926) (lf 13758472325)) (node (lf 1062952877763674252) (lf 98966247473176) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15101206733) (lf 112163071557696) (lf 15101206733) (lf 15101206733)) (node (lf 16040960233) (lf 1044943975603830854) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516339626117) (lf 954849988058832926) (lf 747687701318516772) (lf 99516339626117)) (node (lf 9002857884217955877012) (lf 7527082315773431414812) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610110881991) (lf 698136016963354636) (lf 122610110881991) (lf 122610110881991)) (node (lf 8658002029) (lf 6125057697579801018376) (lf 8658002029) (lf 8658002029))) (node (node (lf 1269907) (lf 1144009973803499566) (lf 107760730013744) (lf 1269907)) (node (lf 8523341855) (lf 7896071241543333707806) (lf 8523341855) (lf 8523341855)) (node (lf 17114603743) (lf 10403102742) (lf 17114603743) (lf 17114603743)) (node (lf 3195173) (lf 972854491231944716) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617368583) (lf 3514795) (lf 129752439291926) (lf 2617368583)) (node (lf 57727649128485) (lf 5829873772398985314328) (lf 57727649128485) (lf 57727649128485)) (node (lf 614411) (lf 9371864818334892130348) (lf 614411) (lf 614411)) (node (lf 15638257831) (lf 1098969578946330662) (lf 15638257831) (lf 15638257831))) (node (node (lf 11745222791) (lf 918823944382414872) (lf 108863999754296) (lf 11745222791)) (node (lf 1071961176664260774) (lf 8265006119719660945432) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929188018558074372242) (lf 7896125303430559924288) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 1062963871671484496) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 918841537642201128) (lf 7969876235535350530084) (lf 87421443301523)) (node (lf 12953526425) (lf 7822338307344378200092) (lf 12953526425) (lf 12953526425)) (node (lf 9076798001593970114710) (lf 1062934733606715404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555359906676926) (lf 972852292208689160) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1288063580369010702) (lf 1008905283517022260) (lf 127551939608624) (lf 1288063580369010702)) (node (lf 106115624304824) (lf 7527046293573482151976) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095064) (lf 1130531059885998102) (lf 123709958095064) (lf 123709958095064)) (node (lf 3506479) (lf 91268994875406) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2751668233) (lf 3309933) (lf 1062931982679670806) (lf 2751668233)) (node (lf 128105521160357) (lf 86871619387416) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912724082829) (lf 7527136368864564609070) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449976939) (lf 130852286480432) (lf 7449976939) (lf 7449976939))) (node (node (lf 1543675923) (lf 774708756574732316) (lf 13154385988) (lf 1543675923)) (node (lf 11289920812058490978322) (lf 7526983236581629083676) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 119311307530437) (lf 9371954912317672259668) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023543) (lf 1130538762775740532) (lf 2023543) (lf 2023543))) (node (node (lf 48929945346069) (lf 864785697394393132) (lf 1062940778772693030) (lf 48929945346069)) (node (lf 2056383) (lf 7895963155152276619294) (lf 2056383) (lf 2056383)) (node (lf 15101272279) (lf 828747553117241358) (lf 15101272279) (lf 15101272279)) (node (lf 3482023) (lf 9076680864566774104072) (lf 3482023) (lf 3482023))) (node (node (lf 1351717) (lf 15033720928) (lf 7969885260326791331908) (lf 1351717)) (node (lf 5704884293) (lf 112161460944936) (lf 5704884293) (lf 5704884293)) (node (lf 1876163) (lf 16845930564) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 882783600880680974) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 82473304375316) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 17047249022) (lf 8560226106682844512324) (lf 88255274414891845003001860)) (node (lf 117111747289221) (lf 7822284270745919422504) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 16846028880) (lf 1892515) (lf 1892515))) (node (node (lf 10268778629) (lf 3195253) (lf 8560172038198548529174) (lf 10268778629)) (node (lf 1044928033423917192) (lf 9371657641756916432920) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912724033677) (lf 7822338317239982850094) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224444023324234301610) (lf 1130511270958104632) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12013707411) (lf 810733698323603484) (lf 130855172161606) (lf 12013707411)) (node (lf 1482805) (lf 6346436651858344083484) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 698139315229851656) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114783987) (lf 639585917098639368) (lf 17114783987) (lf 17114783987))) (node (node (lf 48929945329673) (lf 918841537910636588) (lf 7969822193439333613606) (lf 48929945329673)) (node (lf 2056363) (lf 94568603549726) (lf 2056363) (lf 2056363)) (node (lf 15101272217) (lf 1130512367651176462) (lf 15101272217) (lf 15101272217)) (node (lf 3260681) (lf 9076689871766028861448) (lf 3260681) (lf 3260681)))) (node (node (node (lf 872488965) (lf 3293523) (lf 9933160468) (lf 872488965)) (node (lf 1368103) (lf 1144019866924638272) (lf 972886379753832518) (lf 1368103)) (node (lf 5436399685) (lf 7084333445201925619756) (lf 5436399685) (lf 5436399685)) (node (lf 7852564517) (lf 828752501791981604) (lf 7852564517) (lf 7852564517))) (node (node (lf 42334217674757) (lf 3506557) (lf 130852890460196) (lf 42334217674757)) (node (lf 59926672416805) (lf 7895981166252251250712) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449665551) (lf 8265006135112823734324) (lf 7449665551) (lf 7449665551)) (node (lf 8523735147) (lf 1130531062973005892) (lf 8523735147) (lf 8523735147))) (node (node (lf 99516071190675) (lf 756694358199435294) (lf 15570305128) (lf 99516071190675)) (node (lf 103916265447589) (lf 8264916049926136627228) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 972862740790706184) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443449529) (lf 9127198728) (lf 16443449529) (lf 16443449529))) (node (node (lf 828746454143238280) (lf 864786796906020910) (lf 936849882931986480) (lf 828746454143238280)) (node (lf 12953559197) (lf 7822230222052832739358) (lf 12953559197) (lf 12953559197)) (node (lf 2056395) (lf 882790749048438804) (lf 2056395) (lf 2056395)) (node (lf 3440925) (lf 90169349013516) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 7674737328758622568468) (lf 13221601413)) (node (lf 31338833174565) (lf 1008922871206674499) (lf 31338833174565) (lf 31338833174565)) (node (lf 7047159889) (lf 117659287601196) (lf 7047159889) (lf 7047159889)) (node (lf 7047274567) (lf 1130511269750145062) (lf 7047274567) (lf 7047274567))) (node (node (lf 112710479093893) (lf 878296495538143256) (lf 13153894448) (lf 112710479093893)) (node (lf 26941189316623) (lf 8264952076524132401176) (lf 26941189316623) (lf 26941189316623)) (node (lf 5839167571) (lf 116561923440716) (lf 5839167571) (lf 5839167571)) (node (lf 130857723298000) (lf 1098987171132375110) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 7822122132367603810436) (lf 1144001175226966046) (lf 747687706687225892) (lf 7822122132367603810436)) (node (lf 31339638497305) (lf 105563585773596) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804116164807) (lf 747682759690207244) (lf 135804116164807) (lf 135804116164807)) (node (lf 2089087) (lf 738665114269679624) (lf 2089087) (lf 2089087))) (node (node (lf 1279055281468424212) (lf 864790088998453300) (lf 1098987168514752560) (lf 1279055281468424212)) (node (lf 17114325167) (lf 8265060166213724373022) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 85222217875478) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7305793435686459179020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10134560903) (lf 3260771) (lf 6125057705276382412822) (lf 10134560903)) (node (lf 57728186064937) (lf 85772107743256) (lf 57728186064937) (lf 57728186064937)) (node (lf 59928551710733) (lf 9371954890327439704108) (lf 59928551710733) (lf 59928551710733)) (node (lf 16577781927) (lf 138001057775664) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722761) (lf 963853888912908312) (lf 130854232637496) (lf 9597722761)) (node (lf 26941189365801) (lf 7896161310237346398232) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135158341) (lf 9371900858127027437632) (lf 64327135158341) (lf 64327135158341)) (node (lf 7852564565) (lf 1044953871208480856) (lf 7852564565) (lf 7852564565))) (node (node (lf 118208171532435) (lf 1144006675268616232) (lf 891802894763343908) (lf 118208171532435)) (node (lf 516147) (lf 9371900838335818137628) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 698139315632504846) (lf 6510288983) (lf 6510288983)) (node (lf 8657838145) (lf 1107960283043069960) (lf 8657838145) (lf 8657838145))) (node (node (lf 999903581552459926) (lf 12886237248) (lf 7969876246530466807864) (lf 999903581552459926)) (node (lf 12953551032) (lf 95668786282536) (lf 12953551032) (lf 12953551032)) (node (lf 827459) (lf 11006148635) (lf 827459) (lf 827459)) (node (lf 3309873) (lf 114358739402766) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 91269397528596) (lf 1597573)) (node (lf 125905692598437) (lf 954868685058244672) (lf 8707836088069808390212) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 7822338313941447966760) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1990851) (lf 15570526312) (lf 1990851) (lf 1990851))) (node (node (lf 756688309476966532) (lf 3211639) (lf 8560226081394077073430) (lf 756688309476966532)) (node (lf 90068884478223274941366282) (lf 7084306412609045069848) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886822541) (lf 8265096203806836424750) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 1130522266074546232) (lf 7315693645) (lf 7315693645))) (node (node (lf 7748434236364146507923) (lf 864780749122306076) (lf 127557308317776) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 7084306414808068325404) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 738675560167014408) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 7305577260705321746440) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330573028832560988180) (lf 963864884029186092) (lf 8560172046994641551398) (lf 10330573028832560988180)) (node (lf 4362575925) (lf 7895981169550786134046) (lf 4362575925) (lf 4362575925)) (node (lf 1827037) (lf 1044920335231418382) (lf 1827037) (lf 1827037)) (node (lf 3293453) (lf 8707800026287440527368) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1409392645) (lf 3424597) (lf 828743699055116308) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 954875284275494988) (lf 1098987169320435782) (lf 10847144904496058220550)) (node (lf 5973352519) (lf 8264925065921484406828) (lf 5973352519) (lf 5973352519)) (node (lf 15638241477) (lf 972867689868099620) (lf 15638241477) (lf 15638241477))) (node (node (lf 10537246859) (lf 3408255) (lf 11140464678) (lf 10537246859)) (node (lf 90673421238057828838834188) (lf 95667712540696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1504262754050555918) (lf 8265060178308352278580) (lf 1504262754050555918) (lf 1504262754050555918)) (node (lf 16040943791) (lf 1130537660042870852) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136283283) (lf 810734798842003486) (lf 15838740588) (lf 117110136283283)) (node (lf 134702591025317) (lf 7527055294175667142684) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 1130533257969762312) (lf 65426780905495) (lf 65426780905495)) (node (lf 135256306548920) (lf 114358336749576) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 972878684850667656) (lf 918829992434565166) (lf 101163660148784) (lf 972878684850667656)) (node (lf 864795044384964764) (lf 112160789856286) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101305037) (lf 936833944576983060) (lf 15101305037) (lf 15101305037)) (node (lf 3359007) (lf 114358605185036) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7231862348606289805445) (lf 3539291) (lf 10066722838) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 1144030866671910996) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101532535098593296452) (lf 7822284272944942678060) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 7449927719) (lf 1130517866820010022) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171471) (lf 810731500307120152) (lf 15570108464) (lf 1171471)) (node (lf 91277957943850287122169870) (lf 116558433779736) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102158438002440724053245970) (lf 117661971955796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 108860241657883) (lf 1990771) (lf 1990771))) (node (node (lf 7822230220957885309060) (lf 783718705078321192) (lf 1044925280483147812) (lf 7822230220957885309060)) (node (lf 106115288703145) (lf 123155772080156) (lf 106115288703145) (lf 106115288703145)) (node (lf 122609976533143) (lf 1130511268005314572) (lf 122609976533143) (lf 122609976533143)) (node (lf 1720445434923434046) (lf 7674593206973476683784) (lf 1720445434923434046) (lf 1720445434923434046))) (node (node (lf 990878240020267148) (lf 918833285130903604) (lf 1107999865461932080) (lf 990878240020267148)) (node (lf 70922862534705) (lf 9371900839435329765406) (lf 70922862534705) (lf 70922862534705)) (node (lf 193522637217880) (lf 1130511268676403222) (lf 193522637217880) (lf 193522637217880)) (node (lf 3309863) (lf 7969930265536739541004) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208351879) (lf 3211625) (lf 8560027923010472411158) (lf 11208351879)) (node (lf 101716168335525) (lf 7895909108658213191704) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551661581) (lf 8264952088618760306734) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908967) (lf 138001997414448) (lf 1908967) (lf 1908967))) (node (node (lf 9530605704) (lf 1143997876691820568) (lf 114362363281476) (lf 9530605704)) (node (lf 11215908654132681343016) (lf 9371954879332323426328) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 48933972254741) (lf 8265096220299510841420) (lf 48933972254741) (lf 48933972254741)) (node (lf 16443662517) (lf 1130538760896692312) (lf 16443662517) (lf 16443662517))) (node (node (lf 963857191877664914) (lf 783720897659125804) (lf 1044925282094219300) (lf 963857191877664914)) (node (lf 1548467) (lf 6346436652957855711262) (lf 1548467) (lf 1548467)) (node (lf 53332287332377) (lf 10403037198) (lf 53332287332377) (lf 53332287332377)) (node (lf 3219847) (lf 7674674271766769500168) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 13690830915) (lf 7674737348549831868472) (lf 319523)) (node (lf 614467) (lf 8264925063722461151272) (lf 614467) (lf 614467)) (node (lf 843843) (lf 393243) (lf 843843) (lf 843843)) (node (lf 3424565) (lf 9530507278) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1597575) (lf 3440973) (lf 108861583835156) (lf 1597575)) (node (lf 125906229502117) (lf 963875884313002048) (lf 1062957272789778500) (lf 125906229502117)) (node (lf 6912925767) (lf 7896161319033439420456) (lf 6912925767) (lf 6912925767)) (node (lf 7315726437) (lf 16846274670) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3449251) (lf 11006246948) (lf 13624254603)) (node (lf 11745452171) (lf 8264898033328603856920) (lf 11745452171) (lf 11745452171)) (node (lf 8707854109071898132620) (lf 112162266251316) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726093) (lf 1130538758749208632) (lf 15906726093) (lf 15906726093))) (node (node (lf 46731190509587) (lf 954852741669879836) (lf 13959692368) (lf 46731190509587)) (node (lf 64324987297813) (lf 8264898035527627112476) (lf 64324987297813) (lf 64324987297813)) (node (lf 8117540287063797563540) (lf 137997836484616) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577896681) (lf 675614714117668872) (lf 16577896681) (lf 16577896681))) (node (node (lf 101715094462613) (lf 1008913530458210348) (lf 936839990548758566) (lf 101715094462613)) (node (lf 4094074925) (lf 95668115193886) (lf 4094074925) (lf 4094074925)) (node (lf 1810587) (lf 1130534357884059662) (lf 1810587) (lf 1810587)) (node (lf 3326229) (lf 8560262102494514708488) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3408215) (lf 7231952420594004721684) (lf 4630683653)) (node (lf 127005338427527) (lf 1008918477656555596) (lf 972891877311971408) (lf 127005338427527)) (node (lf 5973270537) (lf 7527082324569524437036) (lf 5973270537) (lf 5973270537)) (node (lf 15906676901) (lf 1098968479434702884) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479093899) (lf 123158389325859) (lf 114360350015526) (lf 112710479093899)) (node (lf 846771849111306380) (lf 7895990173451506008088) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223437) (lf 8265105214304626065460) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485231) (lf 1130517868967493702) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 99516071190661) (lf 864777994370547742) (lf 135256305746036) (lf 99516071190661)) (node (lf 9002857885867424759972) (lf 9371729701549977747484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419557713690646) (lf 1107970729612066824) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2089211) (lf 134149546344456) (lf 2089211) (lf 2089211))) (node (node (lf 253979) (lf 1008901984982138926) (lf 1044942872669356080) (lf 253979)) (node (lf 8523358271) (lf 139648580960286) (lf 8523358271) (lf 8523358271)) (node (lf 14832738461) (lf 1098963531162615828) (lf 14832738461) (lf 14832738461)) (node (lf 3490079) (lf 738667307924226060) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2617319431) (lf 3440993) (lf 114359276273686) (lf 2617319431)) (node (lf 57727112241161) (lf 1144031961552699459) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 7822338316140471222316) (lf 1663051) (lf 1663051)) (node (lf 16040927463) (lf 1062940781927301158) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671480971) (lf 864774695634100248) (lf 16509747248) (lf 10671480971)) (node (lf 131403384938639) (lf 7527136356769936703512) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 139652339056726) (lf 16309215443) (lf 16309215443)) (node (lf 7986896979) (lf 1130522267685158992) (lf 7986896979) (lf 7986896979))) (node (node (lf 47830836387863) (lf 13087604776) (lf 8560118002699601379364) (lf 47830836387863)) (node (lf 12416622761) (lf 7896071240443822080028) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061571222) (lf 972862741059141644) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1148555360443678942) (lf 882780298319101960) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1302559) (lf 963869282075574307) (lf 1071975465952673840) (lf 1302559)) (node (lf 11806492703664705601584) (lf 6641602578033813061672) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 123709890961617) (lf 1130517865746268182) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457325) (lf 972854493916626956) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 882787994900496406) (lf 13356032135)) (node (lf 128105521160359) (lf 6346391613663047041048) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124496039062568972) (lf 117659421818926) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15638241449) (lf 138003205521456) (lf 15638241449) (lf 15638241449))) (node (node (lf 13959807112) (lf 734173611149213724) (lf 130855037943876) (lf 13959807112)) (node (lf 1369129474381414440) (lf 6641539521041959993372) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 12544182333624451366932) (lf 9371954907919625748556) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16443416757) (lf 1071986464089030764) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 878300894926897196) (lf 936839987327270950) (lf 1253401)) (node (lf 1564851) (lf 7084306415907579953182) (lf 1564851) (lf 1564851)) (node (lf 123709622509781) (lf 1130494775464869902) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 7674728314962298044424) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 14362632278) (lf 936849886153408568) (lf 1368227)) (node (lf 1663171) (lf 8264952085320225423400) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 16845832248) (lf 1892581) (lf 1892581)) (node (lf 3359035) (lf 7969741115451901263886) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335443) (lf 3408207) (lf 129752305074196) (lf 1335443)) (node (lf 8412526040113757855906) (lf 1008911880586788928) (lf 8560226107782356140102) (lf 8412526040113757855906)) (node (lf 117661100425350) (lf 9371909852132142661672) (lf 117661100425350) (lf 117661100425350)) (node (lf 7852630117) (lf 1269888) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3391869) (lf 114360215797796) (lf 1155085)) (node (lf 26941055131661) (lf 94568200896536) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747527) (lf 139650057355316) (lf 7449747527) (lf 7449747527)) (node (lf 15906676909) (lf 1130517868833275972) (lf 15906676909) (lf 15906676909))) (node (node (lf 46731190509573) (lf 963877533110681628) (lf 14496563288) (lf 46731190509573)) (node (lf 93091568025198314593222676) (lf 94568469331996) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834291348) (lf 891797947497889800) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577798329) (lf 8559964864919107715080) (lf 16577798329) (lf 16577798329))) (node (node (lf 101715094446217) (lf 810743593928343587) (lf 1044926381605847078) (lf 101715094446217)) (node (lf 499757) (lf 9371729702649489375262) (lf 499757) (lf 499757)) (node (lf 1826971) (lf 738675560972320788) (lf 1826971) (lf 1826971)) (node (lf 3408153) (lf 1071931486695702536) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3211609) (lf 7305793440084505690132) (lf 11074084997)) (node (lf 1035920284480454790) (lf 1144026463994478659) (lf 1062968267906056280) (lf 1035920284480454790)) (node (lf 5436383241) (lf 9371756731943835041836) (lf 5436383241) (lf 5436383241)) (node (lf 9003074085041038983332) (lf 137999849750566) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 11611119757) (lf 734173610880778264) (lf 134151559610406) (lf 11611119757)) (node (lf 8707709974640019669132) (lf 7084360455804573614104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15101206733) (lf 116561118134336) (lf 15101206733) (lf 15101206733)) (node (lf 16040960209) (lf 1130531063107223622) (lf 16040960209) (lf 16040960209))) (node (node (lf 117108525670533) (lf 963857187447791646) (lf 6789149506826970382372) (lf 117108525670533)) (node (lf 9002857885867424645268) (lf 7822230220953321111580) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881943) (lf 698139315498287116) (lf 122610110881943) (lf 122610110881943)) (node (lf 208915800162412) (lf 738665108900970504) (lf 208915800162412) (lf 208915800162412))) (node (node (lf 1269899) (lf 1144009971319988270) (lf 936857579513495600) (lf 1269899)) (node (lf 12953575599) (lf 8265006123018195828766) (lf 12953575599) (lf 12953575599)) (node (lf 15101321375) (lf 16845553686) (lf 15101321375) (lf 15101321375)) (node (lf 3227941) (lf 1062926485121531916) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764852231) (lf 3539297) (lf 130851950936086) (lf 4764852231)) (node (lf 31338833158153) (lf 6198808653873847435288) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 8265096202707324796972) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1130537658029604902) (lf 16577847527) (lf 16577847527))) (node (node (lf 11745353871) (lf 918817891968114712) (lf 114361557975096) (lf 11745353871)) (node (lf 1071952929991475342) (lf 9371810764144247308312) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 8265060184905422045248) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 1071971070926241872) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118207768879251) (lf 954855490918711336) (lf 8560172045895129923620) (lf 118207768879251)) (node (lf 12416524441) (lf 7896125283639350624284) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 1071941932861472780) (lf 1777753) (lf 1777753)) (node (lf 9408965512754617893054) (lf 1044909887320358920) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10551816850382935736334) (lf 1008905279020490804) (lf 134149009473584) (lf 10551816850382935736334)) (node (lf 106115624304824) (lf 7822194198753371848744) (lf 106115624304824) (lf 106115624304824)) (node (lf 123709958095056) (lf 1071941933532561430) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522863) (lf 9529851918) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740061028098481635332) (lf 3342701) (lf 1098960780235505686) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 7084261376612771282968) (lf 128104447385737) (lf 128104447385737)) (node (lf 130305886871749) (lf 7822284274044454305838) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040960235) (lf 134150821412912) (lf 16040960235) (lf 16040960235))) (node (node (lf 5570207763) (lf 774704902311346204) (lf 114362497499206) (lf 5570207763)) (node (lf 12148170899) (lf 7822131141761518780444) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530389) (lf 9371954913417183887446) (lf 119311307530389) (lf 119311307530389)) (node (lf 69826975260759) (lf 135250333139062) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 31337759301641) (lf 864785690951942188) (lf 1098969576328527910) (lf 31337759301641)) (node (lf 1466539) (lf 8264898036627138740254) (lf 1466539) (lf 1466539)) (node (lf 123709622509721) (lf 1130504671069667342) (lf 123709622509721) (lf 123709622509721)) (node (lf 3514795) (lf 882780302345797640) (lf 3514795) (lf 3514795))) (node (node (lf 29140078370853) (lf 15033172035) (lf 8560181070686570725444) (lf 29140078370853)) (node (lf 55531042086981) (lf 117659019165736) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876131) (lf 13288128539) (lf 1876131) (lf 1876131)) (node (lf 3375425) (lf 7969930266636251168782) (lf 3375425) (lf 3375425)))))))
set_option maxRecDepth 524288 in
private def p38474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcf29c6c1ef049e4e32954c1f72551147e0ca808e8a37146c2c8851e881f0fcc20753b78b6a073a997c37f05b51f1e11682f50bd34cbc3e345e58bd2179411753ab87e64eaa9dac32906460e2a9d9c67d0d294ec632d850ea75f18143038022a75b0fd431593ab808e123c20653a9891a12042d545478a8e16aa9d3c7070c294e963fe8894a747226c43185f4a74307dc11f539f8e0a4e76442939b913222329ccc19725cd4e461f99390a72f1e943d8539585320e2a0e5c1cb02994e4e0f78653045d4e46025840ea71f07bc32a822ea5df1974977538d858e08b29c5c2c301c94e26183834aa70f0f249c2c5c503cd21ce43987d0a7070c5498b936ca703001c00b86390a12103a9bfc59b09214df632f87150a7f182435d453b8a7e14ec2d55325859208b22adc3f5264915662ac85990ab54dee03b92c8a6f313442ab53778c721424993526987e649a2439c7fd10e619b23c4c8510f114dd60ce937380ce023a211c66500d6108a9b6c1ef26d94dc63ad86baa6df002c003816aa6db1924030822e883b0fd420e536b83de03f40bd822f02b61f343ccc8810f314da60388420867f08440a1833b867e0dbc19d53678b5a16ec2ed52a980ee4aa29b2c1630b86155a9b1c1350b6a14629b0c54108391c0e2fa870310c6226c447535f872a0e7c61a41738ece1d8c610416f82e6004c0b7535da6ba4d7c851825f21c54d7e131826b21314d767998f2904c23c8a9add139215a0c5c81353599e163cdc18b8f22a6af07d4022821ca6ab0ed49835353868e0d0c5655351820a051205bc019016e49b23ebc8830fad4d3e14682cea69b18f411245038a0616aa0f4c37306da16fc0f44241878a09029a5c10502d94d2640a88a1103d499693282ce840b07b401882ab04094d1e082814aa4ff06ec93f85aaa67f04b499f534583ee199c120534386b60f922f1c37106f20f8a2f0c5e30b1e17829a0c3f30c7210442da851307b54cfe2da83da83a706e40e9533d86b60f7299dc5bf0bb54ce626986de910f226c443533783f20a4c0115335802a1852444c88111114cce0fb86630c294cc640287828f7b1ef444d8784912321c43f2c8910fc94cbe44c87e0a65b0a4416d532b89ea4ca6451882f912e20ba993c3f3264b010420753238c2a1ce436d85aa913f0ecc1e94779913e1de4990c8550b9d4c7e1c983d4a63b4c7498f90bb048a428a98fc25d04a2425298ed097219e092c857531b83da081298cc78d0f7d4c5e1a587c711321fc298ac105028d4c4e22c8472a62317141e4875ca60f4c1c2e7530f836e0ee406a81dca61b0f0c39b87070eb54ba61d992e8a6170e7c3498742a6131744983c3d7260b216c42e880283cf06ec0f353038b7a0f9a980c56d0b950f9e39b83c30eb9071e3bd87b2829f06d42e784f1038d05260a4800b029d0f961f3836d07c94bfe025840aa5fb1e143b7c0050ede1db297dc68308c5109603a8424a5f31cdc383875b0b321b7a97bc5d125eb1d3c3d0c8ab10a5154644b87a0884b0fd42a8866508494bce1e3875ea5e318bc20452ef83ee09dc11f47c58c3a0812287c3f50f891406280850f0b554bb62d98496a5d71bdc39852e9872a0f5a973c10502e11d7e39b875e8feb22043fa441f87ea107a972c3f303ea013401152e389a216aa970c291056d1e4e44d87929b2b365c6ca85aaa5bf18f4026840c901b2144406483f907e4b7644d87bc883f150c20f52db8cb64b5a3e2c54308451dde3bb87c48f2f1ddc3cb409d837e0272420c88110814b661fa841ea5af0fd421052d58cc24b4e33482dca5930fd496452bf86e20b823d7d2bf0f5d4b4635282e0a59f12ac966c77d0f69499e42985d09043499c41052cb8e6e090433186670ebd4b263348420a58f199c11f52c583ee0902961c10502d54b061d681d0903b207495fc8ad10a54af609f812d00454aee094813900454ae614882e083a316d40e852b78b66145a95ac3f508494ace1fa866908494a860dc92a0a56307dc3348240a55f0e9c1f1478d91221e32956c35b06ba2a6294fc1b9253d4aae456881c8f2b22043ca4879912221e2405c89b10154aa6334823e906b22b441a52a78f4a21523bec77d10414a9692e8854a54720d4456889c907b217441e477b8ef620e2950c5b7253f0e9c0e9529d901a21443e147ab8b6e1eaa3acc7370eb14a6e3f7889711454a6614882dca52f1dfc4535295813e1a2494452938286101c28f529191562272947c3a507b94a361a89252a51707e40fd838aa5130a4415e5287a4e20f52942c8010f4b22843d25283a4e20f4a940c20b07520ada93fc10d03cd49f61fb83f90b5549ee2638534a4f304443708518a4ef0fd43308075084149d614883a9071549ce0da81c6a4e34974400526f875604cc1ed526d83a6073c1d5814aa4d704ec0d852698c72103a430c7bb100b22643e347818f0220123efc7810fbd1dae3b588610be94996932874ea4cf220c458526591621f6e44187daa4c704140115261837607a292fc4d10a314976450889ea4b71ffc92cc8ad0f5d495e45987b790ba1eda455c8ad1155495604f82bc869f0d3c929c3a307b949461d482b8a49f0f5c926c8ab115a1ffa3d5c1b901960eb40e9477f8efe1eaa0e8c1b9026a07421edc1b903a10f661ed836307b1492e0da8393038d49260db83b503b5491e34383850b55) (ReplayFast.packedGroup 6 0xf761d383dca90f2014117448d808e12342065485808a0882100c311040151ce31e9472a907096c313831700fe1ef410354678092519aa40c5c324c151fe02280f2869b0f3c1a641cb8086072a41cc4c7107151f641b8530a8f7011c20554798c3a515aa3bc63d009a1042342c685053509be13792a8a8eb150c9595473809a103a29cc53d0a7216aaa38c50b25fd51be317885aa4d3012c934485b808e216aa36c47528d72064413546984e650ca992c64f2649519e13e863128cb0cb4111546380ee4b6aa2ec31328b9518603a92daa8bf196c9b4545d8c4e081a343c45f0d0d516e334823ca8b301a4047545780620a9498d5455806e0c441035453807e09fc9ba545180c208baa27c4f9105e20a2a26c63b0445512e2c78556a89317dc96b544787524a22a22c0c30929510e0af810ea883019c0cd808ea87f09fca1ec069286550ee3188220a8734fa496d86c6a86f16642ed543580ba0b1c32487c6a86719749d054318c7a088aa17c379057950b631e8220a85700fc10e5429a5ba21bc3365427868206aaa12c1330756126e2db83da892b12542c9849aa84700640b854218d421b1a9a5c2d7111b198c96242c1820a0b049a5450785ae223227fc50709fd507e2e7941d8ff22152a0dc2990c2950662948704a82f144c208541587820f8aa09c7a5249550461b881d2a7ab01849ea540f877e0f82a06c1830a522b42a05c3c9281317149305407825e043a8a9d14d0a52454aa02c2c70459500e02094018c5e10329ffc80504514ff61d383daa7f70f040f153f985fe043a8abc585081d224e4499157227e09448a453f78b66450e28b85a109253f6e8a18fdaa7eb16fc0f253f381fa00bc048876ea2874fc48a1909ea4d3144c93453f180d64b629c6c06b10d54c4e2e281eaa5cf118404e4e2d9c5638b42d5516589722dfa8adc7730f9d22b64569165087a456a965c05d058e192411652938cc24ad2936c86d0cd9491e14f83090fa9458e39a86d90e65450e250909c915b10c4213915e914318d4206489b815e008a44cc5bf24c1225e2d881ce9127224c8a7824d2285224e12a826722792236331823c9107220c8b1842722b9220e21d842f22b5220630b866c8f2b1e54002486b8cb64ad2434c06525ad219e0dc926c90cb07dc965485d8e76491a42dc3f31119214603992e6909f015c9c645e580c217923e2c1ed0f89213625b9312900f16cc94941dd836e0772101c1ed040508260f68208840307b4100420783da081a0e4c1b50391070e0da81c2838b06d40e2440387d6100a0efc1b703bd076e0db81da83b306dc0ec423183de08c2114c1ef045108b60f7822c845707bc11547b9900e1ee23d6c8070f591fee42e87fa9037217442d47fd90ba206a147c7fd051d1dd63fe87748fd31ff43f447918ffa1e423f5c8510fd51dce42887728f1f21443c7481991062062408c88310211f4e44187d28fdf225c3f747f991421fe23eac8a10fa920564508814904b22b4412477191021dc2425c88111250bf644d82fc8f17226c3c547ed91321fb23b4c8990ed117d643585f4909321a42fa484790ce17d2422c8650be91636427858c905321242c6482790961632412c8450b191fee426858c8ff3211c2c644cf9052133a3f6c825099d1fae41384ce86d71fec1b547d58ff20daa17ec7eb05f91dc63f682fc851f1f5414740058ee200123b4c76900091dce3b980048eeb1dd400253b783724eda9f7c66108394d9e2bb9366a71f018c9c7536987ea4da2120c1f704814d360fa934ca6731ce499c42058c46081297dc3f725f54bfe1f992fea51f0efc947441f80ea107a978c3f325e1143e03a850e821f06f408746df8e721b7a14dc1f905351d5e39b87568eb71cdc3ad475d8e6e1d7211ec1f7047908ee0fb823a88c70fdc23141cd837207320e7c1b9039d07560dc81d4844b07d4112422383ea088a10fc1f5043d08860fa8220847307dc11c440b87e6102a208c3f308211a1e39d8686860b07ec18244dd87f2137210ec1f5043907960dd81e483d706ec0f541e38376078a9f6c3a10e8110361f9840c88130fcc20452ef80e64bba988c73726214ac603b92b0a5bf0fcc96f488d890e10323b6c15d00450b0606b802285770aec1b882c08be721bc436889b11321db444680050be61c129f5c06b27d3198496b53e780d64b22211c3f50a82108a9d5c63527554f9613a93e380d208fe0fb8663047d4f860348275258d1f463fe87d0a7ab09549ea53a58b22154a3cdc6d10a5e1e6a979c5c125e54e0e12a93828f37056c38293a50f354f7e0fb8667047502de2db80b6a58f07dc96353618cca4d829eec855105b228441653db860e048a9ecd28507a14f5e03b92b28a2304242d545038a22140a117c1ef045d4f560f78649045d4f4e0399344a64b07bc99248398a62163441c889710914f4604b85aaa787067c9e1454da66201fa2a3c54d0a8d4f3e3e885f50ffa21aa9d8c075276113fe27f85aaa6d701849b553cd8b661462431c65b08430fd403584208007192c33e8705111e225444d87fd10c61e6c2fa800302b521de44d8876a797010431793270b0a023a9e4c2a90c4211bc9d953c78bd20bc23e3c1ef0f8d4f160d093c3807a023a9e0c62f27214efe3e886eb0ffa222a9dec5bd0bbd4e4628593908fef22b43fb836aa7770f0c1f153b98752)) (q (ReplayFast.packedGroup 6 0x6ec4c3892d2bc303546c0846f1a79577eaef824504b63442aefce23049e343aaeed5dd04ba094471155dd9c620914729538b86e60e1415e81bf037a0fcc01185ff25ca364cae985a906f6165c20684972bbe57844a5938b1a8e1b0414380eb2b62577469e55e184ba09143608e52abbf06fc0de92e51bd157761638970a71706fc0de83f30046252c2ff840d08ca06ec49492e506f6188c10287bf25ba21e443786c1050e03acad8897101aa1a546c785eb8bd619b26c9c373070a0af4ae985a9037a165c0df8d5d1cae4e2c01181f50bfe181c71982452bbe3aa496b8ec1081a125c6c987c925ba51e4aee55df9cae07d471982451aba181ca4d87bb100a364c96b8ec09b2706fc0dd865500c6364a9c5c373070a0af4ae98e571aba06fc0dd83f307ea3aa476080330caa018caef8e33054a18a4122931b27161eeaaefc3f51d820fcc75485fd0442575c778827f2bb14e2e4028d93a80a08b49c58d92aba716a40de8597037e07dc01183f30bfa1264ae98d5d1d52577c719822104e209cc69684451de1577e1f98ea9054a261c2358edd2bae57763608ef0abb70fcc75482a507ea3b044a682792bb310b469655d787ea3b041f9842b1d51574e2cb85a907e612641fa95cf054e261cae98d4d1aa2575c2158d5aabaf165c2d483f309320a9c4c395d31a9a11a43608d54aba70fcc018846f08da3a74ae995d58d823a92ae9c2a707ea0fcc74c86230c8e0974a1487c4ab9f17f41fa83f32b9e0aa44c3846f1c523a64110827104e6346cae8c4391d49573e6a68d45044209c41398d01088a356aae6d5cd2b8f357c6ae8373070a0af46a481bd06f606fc6a382dd059225c41538d4503ea4b94ae3802292e306f40df897112da008aae6c1bd037e07dc01183f32b8f571c6a655cb854e3512ae4c1bf037a4b946a6803f088a3402ae3c3f52b8b10ac6a855c382ae0762ae0c32f043d56fe05481c8ab7b04ec1aa81acab771a5c34e8614ab7312dc05481c92972551aadbc6350c661452adac7672b674a1c3a155b183f207dc16d55af8b6a026c04a85ab06ea074aad6c16702d2008aad5c1b50ff156a6199957aab4f0a5c17055a587e60fdc24855a38b86058c0f255a18efa20eaacfc5c302c6079aaced2a70ba1566e06381d4ab3316842cd8556ab2f0774acac7af0b9d55b62bd956cab27481c7c6842d243d3db6213843f1ed956462fb86010d461b1aac7c09f019e03d2ac6c59b092e124c025951eab171ba43a293292b0156262858492ab0f020c07b55858afa53b2ac1c5bb0afa176aac0c4c70aca13e2ab8c39105d255c2abfc08d01f155f62608494aaf718ec11255798e1a19e43995577878e0b8e38685c10eb50b7e171837905bd55d609a93b6aab70eacaad5573a9be4c2aab8c28d055955be2638824aad71ad4ab5556d826a145aab5c3c70eb955a62d8926eaacf03040e7556589b2043aab1c35d07b955860378238aa7b54f4451555f877a1d3aaaec5bd0bb9556e09981cc8fbf18dc11042cf859e1f7c25654f1822253c2aacc3bf2519555e1ce94c30dd21eb4454954aa5a3033c968554faa9e0b3aaaac35307c1554e0398238aaa318dc10f554f8f6e1f72aa6c4bd0b5e4ef2950c0c12541552e3498744aa9302341af86790515551e22c8474aa8b1a943a755438b6255062de953f8986177aa9ec82f09f154ee34f95398d321852a9bc08701f154d61db874caa670d0c44f55318b0653b2a97c39b0dd21d02a96c3ad017e073409281310102023499b94fcaa57104c2a955278176549aa94c58729d9549e0588022aa4b166c24b5523898603e2a90c461092e124ca8fc635081d54763fd88a6aa374a0c3a0551987a6545e9388742aa2b14642d08496aa2752cc238551188b211c2a87c13b0a310c6e1cd831b0e81543631c840caa17198c11d55098d6a0f1c16e950780de0b82a7fc3ad29fd54162de85daaa0713540875501849245ea419c7ad106553fe2d894aaa9fb02fc0e682bd056e04c4a7dc637044553e61d086890e8553de1058336a9eb0e94a6254f389a21552a78c6e1067153be05f81cca9db130c2f054eb88b212b2a74c1110675539e09d8338a9cb044419c54e386ba0f92a70c06501c9537e453881b0b9552de07a80f9056e019413d94b6a9bb1a8406182bc83bf03540ef52cda59a12b2a60c3c52981536e332841ca9b3035435584ad103e208c3be87f90f7222c40ef852d0ea1535e22c8820a9ab1aac3a7529b823249ca18dd29b063520863a788210959534e19e94d186fe0ae2a67c14107b553361a983e4a9971ff445954c9905e13d2a63c5bb0afa1772a62c3bf07c50c3618682aea9870e5c05481c38242070aa5fc583297d530606f8898a97f16b42ee54bd81be0b82a5dc65d04751f7e3ef8822831b1e7c0c654b990321ea2a5bc03f011d52d63328420a9671ff445354b18c76087aa57c4630b5552b6349930b0152229440c8474a95702fc0e9479f8f4a1e7aa54c04b1141529e024821ca94b18c410f54a38b624a7aa50c21f043a17dc003823ca93f16c40e9549d80ea4b62a4dc62928ad52663189497807e0882a4ac25928ad524e029807ea4c701b493154918caa08b2083c10706094d2e037934aa91f131c27a548d8b7a1d6aa45c07127d1455e318804d22ad52263be88268a0f01bc28341cb8086072c0a6928b1135) (q (ReplayFast.packedGroup 6 0x34ac68c84e98cba18bc96386150e4a1b7a179cc291a020aa41b98385057a0d3c1bd864f05c2385401285a9036606e42cb81bb0932346c31093c908de21f443f8b231716024e3c7880d0fd2100c06782c3015a0bcc04983b5072607743d887a50ff213a49394c29870a0dec32782e11c2a03ac36392db1c0a127c700487789e60c5c61c47e7870a193c161834f06e60af43f38025185221dc6808041007e3534ae58d450c4238ca72bd2dd0fc521de15482f10fc621dc96e93c9040a34b6696804d0082343a696cd1b007e38a2614c5a90b2e357c69882a9008212646968eac8fcf0e141bd864f05ba0b84161834f004a1f9cae58c290c4638ce98d8d938f7e1f9417847e7870a0dec32782dd05c20d3c1b982bd0b5206f42cb81bf25ca126402481bf037a4b9416180250376364c72b8e3305520bc43f187e710ee1e249e4807f1b4e05dc0bc936f1b9938ce6a6842d1c65395e6af8ead055211bc5ee8273088a3bca6c9c1bf037a4b9402c8e331b2635247614e339a9235426c9c2a905e21f8c43b93c91d3235263349368985300942d4859f0b2e1694ae58d451c6a352417887e30fce21dc3c493c91c52012c6cf8c2900fe01646c94c29837a06ec0bb817902d63702327c64f185237a26c9d3691c593526334865d1c5610e47184c299852193c6a482432bbe096c12e823d0cba34aa6a4cd490c9e3854ae582050f7e1f946ae81bf037603946b74d4998520d3c3278e152b9600946a28d010c46096c98d87bb100a35246a38057264935266a48d5b0cba4b126a4c43925623542614cd430b2e16a41a7804109320dcc1c282bd0c9e385433e95cb1852352431182050f7e21e43f293c90d2a579c6ae80eb1b01357616582f09a9301047148d2d88de02245ee4c298082090c6a48e2908de30a41648d2d1c453526121804104ba09146a4846f1d4a24b47224d49848a188c121803d0cfa00940dc8b230d2a21fc3bb80871a5a082455181191b4126762378bdc930b044c3b9464f8c9e3852496c65d0479193e2cb85a9037e06f49728499069e012401f802506e60e1415e864f133a35346808d3f125a351c11e865d130924b6127892c933b06fc0dd82a9133a11bc6148d2d01ca5782696cc290b3e0dec11e86670ebe1aac62e499d8552346c4ce8e45047a19a432e95d11d312676164824f17a9193e024803f037e06f49728025048608444ce82a91a5a346c6a48e450592193c02b82f10bd208b26a4c1bf037a4b941398ea508724ac474c4d2d855206e42378621279230a45918c3710fa0b244068403024236846838273088a36d24cec243009200fc0df81bd25ca00946a68d011a7e24b46a38273130b57246ad492d837e06ec164864f00ae08b43e787890886355c0728d3d094e524c6a88179083e35021a7c373070a0af42d481bd0b2e06fc1a7898503ea07f497288232ba6008c24c83f5133a34b415495cf1a9a3544ae38d5b04fe24b2696c3f50b2e16a424c838503720dec6ae8ef71d523b0469682dd1cae0b244d980a9120934b613895d8933b384c1b98385057a165c2d481bf037a2614972849903ea008cae981fd069e0decae782dd2bc526161a78373070a0af40de859f06f606fc6a48d932b962614af582e105ba07dc0118d2d1c66357cae68d5b1aca1d744ce87490e7a358c38b8d609c670fcc2378dfa9a5b0fcc6ae8e331d5211acaeb8edd1de203acaed825b1a5957aeae581bd037e25c4af595e31dee38cc1648e5703ee008c30295d7047a3bc412195daabc725c40df81bb01ca06f40df95e103ee008c1f995e2abd725c40df81bb1abe0b2c0728d3cab9757acae58d5c9b2735241a78373070a0af42d481bd06f6165c0df849907e6008c0fb82dd1cf657844b895eb1b263572af5c2a5055238caaf0d5e105960b1c72c55e18b52167c2cb85a51aea0b246ca4e7b837e06ec0724d49869e0dcc1c282bd0b5206f41bd8597037e06ec73d8d491cfa3894af082ab09320fcc01181f705ba38f44b882cd01ca35e21a7c373070a0af42d481bd0b2e06fc0dd834f1cf63524ae98e250556578424b849907e6008c0fb8607125238f4af5824325ae081473687bb0caa018c402822d0586039406a8d78abd707dc71e894b04961b0473c55e19c4a0aac0de81bf130a11bc73483f3004617fc20655d386e60e1415e81bd037e07d49728823004639a41fa8e6d085610b473c827f1a294e2e72282c71b01364e6a38d3d1a8a0b1c1538970904706f40df8822869f364c1b98385057a574c0de81bf069e0a9c1548d4503ea4b940118d4d07ea35449c584271aa94e2e15483f51aa206fc0de82a71a8a4b946a685970b5212646a3838506f64e2c16d8d3d058e1a4c4d9538b81d624b62168d00869f364c1b98385057a574c2d481bd0b2e06fc9c584992bc22614af3834f01d6090caef8823844207d42fe8022869f0dcc1c282bd2ba6364c9c585970b521264af089852bce12cc06786a5037a0dec0df81bb2bca57ac0fa80230bfa24b44a6822508b20d3c256898110460ed43dc81dcabd706f40df95ed004657ac4a655ed929657ae3608286abd30ed41ea4985837a06fc4c289870045579eaf3846d08d23532af3cd5508de3a72af2c1bd037e03acaf380232bca261aaf3c9852bcb12d470255e1870a06f41bd81bf03760b6c4b895e3004624a4af08984abc7) (ReplayFast.packedGroup 6 0x3a82446ce9908863ae23b7c0492b51014e04980530d7e1dba3f1d3e90fc6111421c8bdc8fc7347c2158d1a8edf024c029867f1be20e140de8373037e17cc31a92e5056e1dbc6808d0f1a460a94018825d28f210c43df8d1f0f1a522c681862108ca1a8a3b7c053089610e44ce8eb48be717cc222844b1d3917ce691843d1a35014e02980f8815706cc6d740539be2024c1c283730be60adc4dd844d088a10e40558d571a8a35346a8802b0c6a1214a5484091a5a34fc2848d3d1ac2014ca41817702f22232055c9bf1c2a34b413487e3015638bc3b78d8a8fc738a43b78d80815734b41348373070218d43de848500961024284833d0156367c6b3876f854a51e472b8d5c81570e141bd8d2d05c2009c134866b037202ac1528d730122014c16587e3015231b43b781191a551f8e5ed8b088edf02a408a89ad13621dba055c02704d21f8c3c592dd10ee35cc0488053059602ac4b5896f184604543b747e3804e1e143f181b31aba0bc46b494752bc126fe13485a90b3e165c2d28e2d1d861874a3c8643285126ee2f98df11a0234c468786430c3a0974a1494788be737c41c281bd06f606fc97289bb1a0234c468d86430856110468f8d271a5a340c17085f304860944a2d8d108be706fc0de81f507ea008c0248d0701224b9468d80330c360fac9b0841f25b234dc684852100b603f42f9866c937706fc0de92e503ea37c41c2859f06f61134134844508723a846a68ead1d32009c1fa80230092369c69682e11b02024402982cb0eba3acc1fa9361083e3ac46e68749036603f44df89bb25f934b61c2837b037e06ec07292d326d134ae3c2807e9853129c6c04bdda7d23a625edd2c9050d1fa63f48dcc933b522c07949838c121a8a446c7e91a8121f668f8d31093e348a43bc25d28f1217633f9332901b092c71247e9837a06ec2a1816c8fcf085415b47bd8c6a1e3e242840c8f0739d41fa8e6d07e639a42cf85970b4a1c9438f8e7f0a2a3a042a984ed0a4a2912327c1bd037e4eba326cd79094e39f2116c22d1cd913a630086a2869f1b0c049422d9ce212846bc42058f7a01fa049cdf10126384a0d9c05502f201fa049c34f06e60e1415e8093036608b427485a50b2e010401e85170b52126410282a90c9a11bc62b864f1b6610a49f48daa8c9f13bc705464d8b4a165c020803d0a2e0aa4750864d2bce315c2b88087154519369f48e99086a5752310c091015913a60d98d0a845b0dcc1c282bd069e024c0d98d0b040a01046fd85970b52010424c803d007e0aa4237822d06e60e049f48dab085636d4391833d09d108b69f4822d05e738042158e0e845b010401f803d0e4606e459183730b2e0e042d2833d0a3a30dc0908c56840b16a42cb8d01008200fc01e84991a9a572c1028d5b045a1b04af387231a7e35342cb85a51aae145c2778c56845b34fc6a28d4d06e6165c1c085a51ac20cf428e8876840b4fa4ae241b39a86024c1a781b305e6016431084391b1e39ec16182d71ca6093c32a822d0f9210b496e8ea5040a0134718462180b20fb41548025012210e42168ea5009a012c7188db503da096c10287bb0f7e1f0c3b4878d0f1202ac089807e85e74fa41548ebd04d20bcc3e487e305e20b0c73d8d852596223472442f38b5206f42cf85970b4a06fc96e82051c5a4b942228e9883670aa4049834f004a0dcc1c282bd0b5206e42cb8381036607f40f6862304b6515c3dd87c30f120bcc31084970c9a0fb402c807f085a10cc74e8ee300960cf46d78317163a30dc05081130ed11936179807b01e6522c763873d1da11886360809285e71b0403d80f329161c8c137c26f1d6a112475c426f886610dc76a41b381260aa41a7802506e60e1415e85a9037a165c0df81b304de090c17992e50092084413e849909d218842378e851c8a369c0c2805700fe1e0c40293930e2e3ac2310c1b9164630dc2cb85a50c42048462b87230a2d18866d38723088636ca274c5970b5212640dc85a50a3a13a461b8b2318ae1ba40908db685e701ec141872505e638da137c1b3055201ec0498373070a0af42d4859704de577c3608497213e11b45ee42f38e7a38ea137c2a901260d3c1b98385057a16a40de85970b4a06fc97280490c62126413782f32b821474310824f1c8a368472e846f09e6315a310cbdd09d31b04af342f385523904742824f133909be154837306f60d041328bdd08de0f7c75983cf17b506ce04981b3037e06ec16b80e48367024c03d86c101e5024e1a7800d001e0dcc1c282bd0b52167c1bd85970702169442e864f05ba1f9c12182f304b609a4132826f012638d477981b31d2109be1c085a51a8a356c6a581b38c62197496387e88127165c2d4834f0b3e169442e838506f6193c16e87e704860bcc12d826904ca13a424c82e1004a00340078373057a1934707809308de517c74c4093812638a4742826f1d31024e15481bb171606e459181b30c424f2443e809310fd1936326842d1d49193632683ed055219f432e878f1c4e3a143188621279211bc30a887513061b3c3b5478f8cba0e042d292ef258e1e3c31887e98c2a570436f478f8b3e104c2d2855d1c52370471c846f0a5e3162274c00d001e0e042d2804d1c6213a471342f38fce090c1c2837b0c9e0b742cb859f0b52169442e834f001a003c1c08c2905e60fec696825d04b2)))) (q (q (ReplayFast.packedGroup 6 0x169474094630e4a192c3a48e6d0aba39fc36f83ed0a5e1b44313867a8f0719740fb8d010e521e0a33dc70314b219ec30a4903abbe38f471282491a2916a62d48d22904718dc15a8220901b240c6f58069101a090c6f880531046308a481c80d1bea09346f8480d8486167c2d28beb034a066c482880d03ee4b1c6b0855728664acc481480d97d6066c0d2859f0b4a26f44068d032719203648289bd07ea346c40649bd920a26f45edc0e700a526f65f589bd0336167c2d281a50aaa0e141bd871f0d7a2f6a482cbeb03360694032806900d626f42cf85a50aaa0e141bd89050e3e2f6e1728d6917b636546c28ecb1d863ae4166852918ed36561bd859f0ebe38542538d8b0a4e31dc3558cd69ad335a46ca8dd097d72fac6d9806500d201ac0338dc31b8e35a46e882511b4136ce5f581bd037605ac6de4823856a208a6d0cddb120a36562538dde97d72fac6c9c0070076014a6bac147067935960328d9497d7364c6b28243011e05442cf85a500ca01a4035880d120a1c7c2ae8fdb1b2a09147268beb1ae936567388beb1af12036aee8e79101a38f26c9cd65048618dc11082b5070a0dcca5b4d6581da014c03486c31379358e39483389abf093c163817f29264cc41144d5b837a06fc0fb80770045346e0de81bf1a35352e03780e49a8f39c476f93251c9935161d087429a87496c1ea4d3d9cf210e47364d07888a113475045a997d616a2614c07728b52fae25184a11d8516a62d4859f0b2e16946c48d95093e36124decdf11c1e09446f549b3936638f41348e529367093c12b8e78935f364c43b497184ca3902482c015002e195c680486985924f1c9924795849a2f9a3c7c79502450bce42985cc81271c342a9405380a61304434405390d2024c1b9838500a61e3c01f82b70d7e0d3c17982431be20dec6a18e15120a0b8416e8d2d04f2367a482c03f1bd20a940758d6f05963512481c905120610ac2208eb8920b3a6475284351d41240e6838ebc8f1f024c43486c31a8606fc0de878f00460fd4049805310d20d3c1798df106e60dec48186bf120a09d413883df12e2352c68f82a5085638c24b8cd2b130124161c281b906f60b7407595e1120a25c405489b2920706fc0de878f00460fd4049805310d20d3c17982431be20e141b9829d056e09c44d789031d321afc75680eb185126be35f83f51d7a3bcc07584a71b1d240e1fa86bf01d610ac7248d851d864b2c2f48d5c8f1f024c0298869069e37c41c283730372167c1bd81f503ee0adc35f86c30eba0b7407595e112e226f448189af1a9602a46ad8d5f1aca10ac22087491aa2355c2118d62869f18d4020878e85e72fac1a7886900a637c41c2837305e607d40fb82b72bba252c6a58da1054a03ac0fb8d4706f656c469e82c7129d368630381f525ae36ca179cdb500a636845f5834f1be236dc6a18dfb054a21dc3df87e505e64fa46968e151aba35ba6dbc03f1bd136d60298da1007e2fac6f8825d1bd136860df81bd1b42008a6d9c42b1c5536861fa834f1b3f0bcc6fd4d0788523b9a5f5ce0f069f0d3c434c09310d2341c5f586bd1db12fae5f588690cc64e840298beb03ee35846838e9d037a06fc044802307ea10ac75a4d0780a62fac0fb8d61037a06fc68382791b3e0fd404480229b3f35cc75284271d7935ce218843d1d31341e5f588690a0e03d2434ce0500a62fac43481f71ac24b246838427087a3af2683cd071d3135362fe860b0d45208e01f88229a97352c6a64869870a0dec5f5865d00a609e411e82e110d2359e7028e01093e38526a0c11d2b1534ae70f83cf1be9308e6f482591be92fae5f589bb17d6308ca458e009a3f16a42cf85970b4a35441528e2c97d7308c6958e0500a637c40498d4117d6578435e8d1f00620a946b388770f7e1e346b9843d271535ce31a8041081a11943108d85008234426b3cd8f058e394a68fce23058e35ca5f5cdf11a820dec1c282db18460dcc69582b717d6181c4b682a525ae38aa5f5ce051be235041bd838505b6308c1b98d2b056e014c0de81bf1ac2347c0118beb2bba35141528e29087a38c26a2c08917a92fae2d4859f0b2e16945f592db1a8935860de81bf07e601040114d459c9209147164d4186f60e1416d8c231a5638140298df11aa2351c69e8d45048a0b1c5f58d118c9e4b5a5f5c5a90b2e01042498089096a2faa611cc231c0a12846b74c239a820dcc1c28d2b056e38140298df1012634444dd8c231ac210c42138ea49ac306f40df804100460dcc1c08431085e547c7188ee70a12142c1528ef51b6a0cf418b897293770e141bd89ba9a23104c2188d5b0d7a34426a0ce0507e635042138d4c9a8335041b983851a560adc2d4859707e6124c0078e0500a637c4af284271a970a947144d41870a024c2d4859707e6124c7028df106f60b6c6a08d4b2bc21af46b084311ca5358616384271b01352e4d9846b094236026a0c4a11a7934ae70281bf037a07d4029803f0046347c0df81bd25ca109c6fd4d1f87ea380268dc1f5007e008a102c205040134466a8849f1abd341e24f8eac80a7014c07c4d038e3e155a680c62b0702169433f86150e4a1c7c36f4c238d7a024a2a6c0570a9a4c925eecedf087e3ab2029c053069e383a5edce591c92129c6ba49bb85ba39ea4d8c25b04ca389a4ced319015922364468437085a) (q (ReplayFast.packedGroup 6 0x561a6b0c4b72a8d06ce01481b29ab70e6494d4d59875253da100c0350401355e02e94048fd70fc43f547ed87e21fb2267c3f1099d1dc60f9877085fb07cc17e428f83e20a3a6aac17b270535461ce95be920b16144824d478742072269fc063292134f631d95c09a770e7caa54d37875a52aa698c5b5299d34b612892ca9a570f0444c4d27874e0742245c637091509be31c826e9a470134a164d1f84fe526268dc04d269934561de92591156345268cc3c12b3d345668381db0dfa05442ab46b9878e1ae411a92989a234f64adf4d0fa5be4eac15b4d0987b6074c04a92bc9a0f0ef43a64d0387421e9492e927329e24fb2680c11b18470e8493945d98b5e12f42ec4beda396060483c4beb8eca173a5eec0bf2ab52f6e06095748be719e42f949bf8d6a4c424decd591aae16aa4ddc3ab03a11e3e048802f0f1d26ce0ab81da9363173c3d0c7a10e9926ae2b0927a92e317141e4875a929f11642c649058b1e1664446c6f72a1d21f61bf836f04160ae2427c3a906ae082ca6894f690471c34397480d8b6e074a3f1c3c70d6a1d623c4c52b0ff119ee3ad875707621a9496681dc8c9f1c2c9d3464d87921714988875b0d624e9a2f9c0bf075a082c1ab928105160dfc0418089066a04ac99b45a984160a2a2d2c3c92625122e02282b5044911fe23f848b0b550e0696781d8848309040f3412389e20c5c091432f8c6e0acc110426f8096505a116c06904f24f2a103c067020a06540b841bf9fe23fd41248f0681570c5c10340538156342c029806517b5014e0df8e1300a601ac1168e13037e014c035826f1d72362c750834f09423b52137ce13037e014c034808300ce01ac197834f04dd0cbe2cf85a5037e15541bd838505b60cbc1c08eb50b5237542938bec8703384c21784471b0a3af435e84a31d85014e6c980530c9e03b49d592d707023ae475a843b1d310e061c08ea1085e3a721c0c429084e3b52137cdfb045b382c2148e00837f09bc0df806b1b2634420dfc0ab1a1606fc1168e011c0a12845ed8d6e845b06fc6c985f3065e384c1b9838100d20194116864d1c923ad46c292cb058e1f2c3f28d7305e218d49bb932727560a7468f850b0442089413d83388c9b01946b785f3037e08b4034806700a20fb41978e13085610c474e8e4d1baa18d499393ab03de4b2c2858d550f924fcc6d7422d80ca08b20dfc1bf1c260d3c6cf45f3837e383a2d4c67b1ce109be0558d0a847b00e4314931a837f19bc70986bd0d8602ac197826f047a26ec32689bb070a0dec16e8053037a0dcc0df887d2bc200ec1f185a9050234ac4d389ab004516a60de81bf129e2544011423d90fa014c1c2837b01ce09e4170823c84df384c35e86c301560cbc137806900de16a2137c26f1aca3452137c38506f60b7443e80652bc20dcc1bd808307c61ca46958be88157384c1c085a50be61f8c406826f015607dc32e86c310460fcc450951f2b76142438e86de8157384c2f986bd1c261f8c40680ab04df22343de826e8157384c3f1880d120a37c42f9807b065e213c41193ab2782014c02880f300da25c43e787890156009c0148d3e92e34c946a384331c9102ae05584331b5606cc6e840ab81563752482cec3085a10cc75687bd1dbd203640685f328be384c2f986bd1c264eac4278bdd1c0a10fc2518d809207005c99a484f9c261b0c2f947e39c2617cc3f1884f0d86359a427c5f30d7a384a411c823085a10fc75a48239d3210cc74e47e98c5251523f1c00725b617ce03d832f1c260e141bd89032756208c7078439089611142f98d07120a3a644278007004a010c3f18da71d5a34b417087e90a9a4ac472247e982ee05e43f4484f87ea0cbc70981b9037e356c0668e4501d20a7415a86491b0238a4427802b10c21f12482c489091e3a72481ce13101a014c003890512e2240c75e49718872112c75a84450f063a62482c053000e34f448284391207240c2198ed8920b3af46a8844b1d6a1afc4df4903887210b43de8ea48c9b193473648239cf21114734480d80a601c403d80ee8f07121496f467b9c9a0b1c6c4432f9c26090c197867b136620343c1805300ee090c197867b101a1e0c02989b300de208c1348d8f1d7a129c2508ef30d7e3b62411c32f0cf626cc121880d0f06014c0378e6d1af2129c2508e7d0d7e39c2406c80d1cf2098c712480d84d2096c718467b901a342a197c6bd101a342c197867b1cfa0994748467b901a090c33d87831a160cbc029890300ee241403784a71045241673682651d11208e6be82651af10cbe38f832e8b2f0d640b7432f904619ec121862b0f06014c0038223101a342c32e8903065e519c32d85970b4a1ca428c951f1119208e33d82430f06014c003943b0c56088c00b81f507021694482832f10452416121862b0cf61e0c02980070446005c4068d0b03ea0e141bd83810b4a240c037823b05c219fc30a86ef0dbd240e48189711c79240e12782531cc9208e36f95388f070114411467b901a240c33d8d151a1e096468c92ef101a096468c8d3b1a12167c1bd85970b4a1ca438f85571a4e34dc3ad85290d861af469185d91a6217243a48cfe8cf72034481867b1c4a26c43948e2f0d86112484f467b8486097c12d8e650f0619ec1c2837b27be541c963467b86f6167c3c1875d1d0639f49778dc703da19740fb862b0702) (ReplayFast.packedGroup 6 0xe84aff5601868a44f46ad408b841a022c14555ff915e22d4afec2d51b6d57ee0fa81f7050957e62fc86baabef15e49bc55f5913a1e8c1cc9273061e4fb2af9c3c12be30e941f14d3f87da34faaf7c3b719b157b615187f6aaf70a14abd8288a2b7196c30a4d3f80c6456c69f55d78dc2497a0c7c18f0f4d0b561d095d681330b5404c557b807e55eaaf5c2b72bc318dcaf055e785224a24022c2b9008a57963188222abc71bb499c55e1807e088aaefc2912ba222bc3d88eb0abbb04640c655dba4b222ac0ed85290e995766370872eabaf1e9492e9273062a4fb2aeac31727d9574e1cc812124e557461d087a524ba5742758c3bd1d6157466a392950e85573e32c8714a8630134a1843198f4e1fbc18c55cd80260512ae5cc9d0686330aae4c6f30c294cd61d093351a8d571e15e82b9008a5132ae2c04500860cd2ae0c007028d56fe98a9538ab730ce40248336ab6b0ef40ed55b1877a077295bc40702864adaad7c5b30932168428e55a9aa7200fc19a54e58dee5392773cee71985566e2cc81eaa9d31b84a74558b8ec6319aac3c6a5019e0b7aab6c415237d553e10d833aaa9701cc16f4ec19d821d3a52dca1f0ec6296aaa3c1f903ee0b72a9cc33529e20882a96c23505bd4e5639d9394aa4b12cc3635515aa0601cc16d550f8b66497a6f5c7391bd5541e02180450675540e170823f05b54b8e2d992e28d0b3ccc792824b1e45026604c8684aa031d8c5e94e698b6e0eac73454f787220f5a51dc7b3031f15440c74a37946e28ec01154ab8dee16d4a555485a9e2521419a54f1866a18ec19c54d18c9219b2a67c07502e152de40a882d08e6162c27a54ab8282497aa4cc2a30fa95246142828b00d24b1272cc03d028d0ab672c82aca90f0edc3b183d6a4bf15e492f54838b8607aa946c3c3251951e633c943aa8eb49c41eb545ba90e1eeaa2ad27127d950d62d98490a4a70f04929542d8efe22caa0dc6790d99505e2c08732a8130f04946517b84c245ea99ac7ad266950161e183e0a7e71ac43ac46878d5a1a1a969d2d31e5242c412b90e2a29f171493e513da50a0f523cfc79f03253cfe79f914f2a023d7a79fcf3f04ae098c89e53e387264f7e08d9272a793019403482daa78f3da48c0824922a94cce1d4832126653cfe79f824b1e914ebe2089477008e0ada963c3a9042a4b1a9d3c00f0042051a959d2b30e594e2e00882389e9b09347a6538389ae1c243778e30a6df16042ac536188563e029a6cf531ed209447cd4ea987423aa283fd07f0e7a41f299ac8a90e894cce158838aa64f3d947b4873d1ec14c660f3806d24c14c4e1d4813d018a073297ec59903cd3f7e8578fdf059a434a979c37f056d4b9626e85aa84bf4b9412f825321294b9679282471e454b4e969825504a63cca969d0bb04d63c920c6c3a1031a49ca968c5811de94b2e8c58f5304be451a964c06702e14b1e01d82b6a5671bf43a8529baa164f7c3ac527f85c24f8c16d527b80d24e8293ac28b050a3fd603493449fe313c43a04d8b8d3e362a783c46d0e853bde00382389deb4f7c958823900e61562711c1111c453bce0b481e49de316cca8a4ee795a60d2460048658b8a0f244324ee386fe0cf276fc3950e811a1e34b86869dbb348c19d4ed98dee04ec19d4ed584160aea768c6f504260cea765c6a10575193698886ad0c993b1e35286fd1b813b0e02385169d8336dc45a4ebd8cf21b2a75cc6790d893ad60fd8e289d670a441e386b50fc637ec33392989d63557c96881dc9d5b4a5c6a34ea9a4ba1e946a387431d4b027c34494469d43163ca924e9d8e760a541c54e998d4a1b1a3b6c76319b107560b0876c8197032c0ea4e918792033ca044e89842e3a1637a833a9d071b846ac4e8182ba540a73fd25b03b539f633c820b050939ee2bd84d126c539e61dc81dc9ceb49743a14e6d837a0bfc93a4e658742399493940e38dea1cc2070c0e301c139a609e959a9ccb4a5c9f64e5daae239663eb87a89caf16e42d54e53825604f40114e4da50a0f5a724c4c7129d3916ad681e6864b0ea41bf8325056d2196432806f2811390697487ff1c7b49649874e3b86fe0dc41c28e0e9c730dfc1b8833681c303840114e37824e008a71ac1e724fe05c2719cad319aa055c5da4e3186021b7a717c3370672012411049979326265c30a4e2d86021bbc97c4e2b8e1a4bca714c2ff0045389e37a872c9c4b4c3c1dc954e83ab16dc0ea4e238dc20cf270ac23301c60b7a6fdc2dd1bf60b82709d10f213e092c85b4e0fa516506c1c54e0b876a2ed2702c045287538061d98c789bf701bc9d04deb86020e2a15fc2bf067937a61c5928b1bbf0a5430a4ddb842e0aea6ead25b07a1374636d86149b9b01a411c429b81320a6a6e3c2150575370e44286ea9b8317141e4875e9a1316d46844dbd852a1a1a6dbc78107a936d6370851a9b670ed40ee46b78d6e1a1a6d7c6b50d8936ae0a881aa9b4f1ee44a74d31875634c26d0c13b0a35367e1a483d8857f0dfc15f4d958dc64e8a3fec5f70e291f663fe87d89b27197c38a4d8f87560f6a6c5c3a9042e362614882b89b0b1abc35986149b032f74a964d7d806a520a091c03502451536127854c9abf015c6af4d79837256ba6b9c3952b6935be1ce95b89ad30944a1a40b7801202da055c627015535061cd8d409acf1344ab64d6581ba))) (q (ReplayFast.packedGroup 6 0x19d420684c1222d48ee183822324755ce633a8659092e536c96d845f0e12240ab9bc71f21d55cd68f7842923c951469058429244517b637585ed28a15cce84c90b104923ca2b98c3c903cd5cbe726924aae5b15842e756d9adb254d28c8d19308524642b95cf5708523d62b94c1110a355c9e2d085930a2949162d694370a29485e90b9244ae4b172484f55c18b66145291dd09f24760c4c8fb523f8026570290bd23f09da485a1f0c3a32dae0f82b91d2a70b9945868b3842922c139161e08e44857f0ea410582beae43172c95293ecae3f161c2f0571d98464e5c0ed571b9ab64e5c4d95719872a0edc2e8885310aa217c455925d0f0254d43a083d50dfa1b841a08730ae2f0f1c3ac571583fe427ab89c65b08395c4606a92ccae1f54bc374953cae1b0e64939492d80de24b2a6ac88f0e0939f61ab8e7c816f06e405b4e8182523a0235bc2990d6d136e1dd94d4815700d405543858606136a1b9c38500a61a241b982bca9b30ef4a6c54fd875a53f2160c06d05811e6e031879aa27b15cc2b68ad89ea30e4c89e4f439e863d4297ad2f50b9d5c2e2b98a98ae13159c6045707876e0ecc63d5705a3fa5a447bccf79087a3e5ab36d66d1fee400c1648ffaacdb59bcb369178ae070e7c3a05701873a0722b7fc56719d550b6a16924aadfb4c2c5904e75872a39d2b7dc58125693b661ac8ed8adf3004400380cc948b159c2b68a44adef3544620513da27a0722a21c1272885460e7ad824922ed3d367a69183049e3daa7a6c2651e995bd67ab917504a6468ab79d1b31eb610b48df56f18a1650d2b77d29726155bb61da89b29a071e946a3809f07520af41bf8d02add70bac97452559a06351c1bf9254a63f0ed498f56e990aa1742137c26f1c715b9e3348614adcb15cc55556e3808e103231fc6f50c7d5b86b40840a8c7f085c31f56c5a3fa5b12b6fc39326115b167bc96c51f2d5aa6b54851cadbb16842c98518adb70e7493956d9ace222ca3d0c7a10ba15b5e1bb836d066d5b5609981b09f5f11bc7d756d38dee1472084c109028d3d3e122825b1e9d5b1e0fa96c6ada30edc97b56cf80160bfc0979538a80f1354a0350cf9e4e433c12b90ae8de30c0437856cd888a48125e5c56717955b2e04f96c9872607228fed1fd241a10b491256c783f20ae2b62c42b1f0547f621c844523f9521e1ca9486ad8751cc24a562787ea1994b1392b4a8871364a2156c1a5be102497f8639067518b63168631066d5afeb58840aad7b18bc20756bbad762b642b48ce2ad7715bc2b08adaad730edca3a56b7a54a1d02b40c04d2d015ad61dc8c7a9a230e741768d10ad6715bc60d56b1875604f402381cc9ea345348bc82491eb9260e2fd89829ca70eac75a8339066e07d47294f43ad623d441228f42ad63096c1279140ad5f16dc24856ad872a57a2b55c1512b29090633393d304815a5e0fa9696ad534b7c19d56a7881a003430a55c5ab8a0332b52cbb92d472e246a88afaad4302f4011540785fe501ab4fc3b917d15a762ff860d0d45525e31b9496a8870bfca2144e98bee13a299cc37f06e256a2378c6f126715a6e691851706661452b4cd5b70d4537066e083c9084a079a6f4c3a91bd138de0218e36ad2f07dc1415695819a03e2b49c7a51aa15a4690e923108723e2ab47c2eb1e7d534e1d494d2ad1b18d4204568b807a38dc0475689807a0cf2b43c34107a95a167f48fe508563f8ab41c7af03b55656aca81daad030ea4023804b057d59fe1bf8371067959f631b833aacf7091c84b5679906a14c2b3bc4bb2ae559d61d581b91c534a2c714838aace701ac07b50bd85960b1c85e567190361742b37c2cb058e466ab36c2cd23ad59ae0368065035951d61ca94751dbd2036060880cacd347547de966785564532b32c3b52cc717443d781dcacc30ee4acb565f8b22043a545c2ed05d22a2ab2ed65d16e20ba45b7565d85d60bb45c1565b876a565a5f6cbed1eb5508e0089422acb316d469b55c98dda5722b2bcd51250a53dab2ac08d01ed594e1db83b517a559461b6875aac9f0af402494faac9b348caa893570929592e2c292bb0361584e1d087a524ba351c3a1809f2c2559269488742a2a7454c8345647a6ae529c0e656458c5618cc396529d874e4eea3f4d29d0fd1359e2da8d66ac8718dc11256418dba0e2a82ec73d20b9572eae58c009da30d5c768563f818a58f609881ccac770f241718170ac730f0caf856378b821d726e8d27d1ba216aa36ec10b0dba0c120e1c399038558d61af81aeac6707fc60556318472373403981a6960706d40db8b02818f16dc09880c6a9cf1bdca734e458b863912065c3ad0195577e1d283bf2bbd58be12b9180ac0b0464b02562d83fe425ab15c049056d031e06381ceac530e543a156278e12589a7afcf5d1ebe10d47ac56278e1e56eab12c5790df54c8e3329322ac470474ac055f98bee57e2b10c3bd19b1587e14683970fa950561d39414ac3b0e6c3a2561b8bee18dca48453f8c0614faaead5d524e5586610782baac2f0d7cb0ac679051157de38695f6a67b0e9499e56138d120aeab08c39902320c646ad533d87864cf2b07d5d11001583635f82ba9d830edc76044db89b61b7ab05d5ff0e9d582628d85b89d6349644558eb0ac0f1ba408e831aabaf49cc9f681112bad581608e8b64ac07574c94b952eabff) (q (ReplayFast.packedGroup 6 0x9c413f873b0e7207d4398863b0c2a19043308243045611046fe422b9ca239dc7768ea30592186c439822a9ddf0e1c17b8f210cc200fc31e840d0ab609ec212827f06ea3e841a7885b057a3bba7d0d4211ddf4bac11242f784e209ec7cf824305ee3e84790859d0b463bbc38785529ddf3e84a39850b1ddd3e866fe8ed38856380a17bc2f7040e3b4c0ce816f1dde3e847e5cfcb086210f474d4fcb9d6e10ac74f4fa18b3a0df407592609ddf00fc1c38375070618f42069377067253741124ed39e2635a47018871886a10c47288eef1be6018c784939285ef0bdc6b488711e4135a66b4842b086a3a8a6b4cebb08823a6a438c03f070e0dd42ca85a30bee21c475d8441088e3a6c75b820728e60d3c42d8519057a1bdc1124871886a383217bc38706fa0bdc7458e6f1c9621c432f82dd1d8a0b247378e8b06ea0df41c1871907be3b4c7648207079e36b419c8fa090e33c8474d843d1da63adc1e780eb1ad2361a17bc7390e6e10ac21887150cbe17dc01f838706ea0e0c10387190672089414e8fc705ee39ac739834f10b60af217bcf130cda21c43f282f71f960f3c7104fcb9c863a4c7cc88689f8f185c30c8eaf1dca0d3c77c4fa1862a31aa7cfc27f1c213e7633293689f333a2c0318e429e8f393c0318eb69e431cec39c81f507e618f430a4f138c8e19247254df39dd60d3c76b4d719bda37cc6968d709d5f186c30c8eae847b19541228d5710c208f2784c61710e53c16153931a9c0b381421584351f9138167e384411f95377e3b2953497eb0d4ca074903874e0732443c68504c6095c84a487b8236063c9ef47f189821a8436447c1876a4c223cac80110061e363d2925d10361dde0a793ec8d9f0f0c3ad46218b7e0f040f34209806a189c10445ed8a36134428f85150b1e53ca28fc067007a147a2f2c34b0fe217b440285e48bdb1fcc3f88887100a17b2114c567246d009633c802480ab355c310878d0f95009e98b938e804b1964013800727421c74b9b802700aa012c02087950e2e1c7c026833b008e009400386cf0f821b0c36082bb04521ddc43d8fa11f3a3da418982a717ad21ee43d843700b2490c8ec8d7d209121ee8e491930a9a48b23e0c7950f7a10940d68a8c8f7b1ef43e09227086648da3e0c4370892488a3decf991f2a10bc7c447958f2a3e640c48f128f2b062c0c290488eef3d1c8b6843722cd1b3e9658253048e3d1a02ac027000e196438e805525ae12168c89223240610ec9134055804e5cdc38f87170e3a1b0c02a803d007600fc28d833b05761ddc9549161090a09643674777804e015401d86c3007e0aec38b871f007a0cec38e851b000e5cdc11491611f9a1214367c6cf06220c4c82646cf97ea2f5c1539216890b47648e48429237908a632c92d680ab196401380070e3a240c11492d70eed009e33a86590e3a1f0401380550d821c5cb9b86cf0e3e08a43bb945f090a4aa421282df0f2a48648de8f4d05962f9a3cac443005a46748ec8d5f21251dde9018443244d121680284431ff908a636097371f12517c7cf8f691e120b2c9bd8f5305be1e5202ac0551efe3e6421d8f9480ab0154224844324150156909843f246d009e38e86590e2e19d4b9b87c10d9e10342428f99244e518c212919d212605fc0138055096605fc02b825323b21b24a459005058e357c114802b0f9a45b43fa93892bc9009e24786bd1fae476492080270a99121633a840d0e3a196438b97370f821b3c3bb844903160154242848f0d7a488c8e88fd12472518c013854d232d015633a840d2e6e1c7c38b84c1244648ec8e886c9084a518c132948b2122465c1a5900100aa1fc416393fe8eef3e24a318f53084a3c840308675081e10342d997371ed209343bb93ad0d7a1a847828f9f0fbe21a41528f468eef3d4cb9b8f69049a109479080611f3a1ddca4586c11e125ce416382290f961f94178829d054e38147a3477789821b22367c90307e6103c20684df08ca48ac21784371f423e54a3787bd0d823c147ce8f691f3e0aa430f867d0d2a21ec43f88890eee52547a381f52bca088418383a90dd60af43678ddea4573e6421984c1246d240e4818f99085a484a481c429086e3dfa3e0c71d0f82240c88f85e9885243f2177c06305924c942f482eea32346449098427246d4646209842f28a145868b0916c9f9b091c12c919122f1258e060849492071964210910a8f8319d4b9b83f3081e10342d989632e8213044818d1f0f825cec03597392c4e5d0c00d82592e89240e26085b30cea196435084970d920aec22f81f52e791f0638b922f0cea196420684c1081e0fccb9b8d1f2e761f0412c91c88f830c4c3138fcd006216cc26f945d0f82222437586cf24563b640478015120656ec22f8496a457254c5eb95bb055648aaba0c9632e8219d420680b322165d1633a840d081e16cc1f9871700d64e34047925f12aa4aeaba1c86323915d0633a840d0cb25cdc061927b1a3e5cec12c973f848e4602b9dc86322cd258e4b1973b085e51bc88b573b8e3a447a4b1c71d0cb219d4b9b840d2e763f5c26091d92e7e49ec8ce806312c61af435092411a3e21a4152916c92c71c7491b8675081a103c2d983f3092e166c22f85d912c55cfe1268259233a50fc8b649638cea19644b1573d8c9e5794a2386ba92c712e420a8c1d12c61c2430a573b885e) (ReplayFast.packedGroup 6 0x50c4a39803300ee08ac9e08e031a1a10dc706422f806601dc7018d0d085a37f2115c3750b2a0e0c2d186f71ac6146207dce1100ee00cc70184391a1900ce019806500ee08ac00b873b0e7207d41188fcb01f63adc6c38ebf0c6208bc30a40fb806601dc11582311f96005c39d873903ea03ec318866f0c2908be32b84a31d8908ae03b80cb070e0dd40768e03045610ac6fe8d23069e0af2115c077006601940348067019603b4701837d070e0b6c00b873b0e720dd42ce85a303ea08ac6ee8dc91a3e18c415e8615069e196432b8dcf0aba10a411787291bb108ae701873b0e7207d41158e551aee18c430a8657094e396a115ce0306fa0e1c16d873b0e7216742d181f5059a36446bd86310c2a196432b855d1b3208ac6cb42cd9c061cec39c81f51c2218c430a8657094e385a117c22f1bc2129c6b5422f859a35dc6bf822f1b310b361668e611cb614bc1658c76859b129c7498efb045f09342978bfe806700fc03b80cb070e0dd4047803307e617f41108223059a03b415e822f1ad21b0c7748ebf08523a9a117c08f06ea0e0c11787231c223b4c1f98dfc859b0dd41c183331f9608bc3918ebf01f73a9c2138eda8067032c01f808f070e169c1ba8383006603ec1728389059a50c2172c5a7070e032c01f803301f60064047807706ea0e0c0fa8333278a06941729527290a0872172c0cb007e023c03b85a7070e00cc07d8333034a4f147e5873b0e720dd41c181f5013a036417b95612b5253c414e861505ca37f42138e0285cb3b6c7398e8d1c9e3d1c32b824d10d23b8207dc0ed01d60272019c0cb007e023c0bb80770e760e1c2d3873906ea16741be85950706168c0fa802301f60b941c480ed01d60bdc183968b021e066cad494f12a060af430a9631069e35a420d8ebb1dd239dc4de8ea31b1a3a3c72886572cde00cc048824d03de34fa20dc41b1c96354c6c38e9b1b5a07bc02e83eb09de1e3a20dc4291a9e360c7238e6b1b523a1c017809103de0b1c1268d3e8713032c01f808f00ee16542d1833328622234a39433386660e2475d84271dad0e2621d84291d6d0cce74d8e9f085e3a8a17bc0cb070e0dd410e82230c6e0af2172d375278a043a03bc0771bfa08c6065838706ea08c2166d377045d08c669194dd25bd01de1fa873b070e169c39c83890b3a0df42ca873703ea0fac30b861b088a01dc19993230c2a190433082f700a201c4035841b05ca34146898d391a660b340f78c7718f608c435386ff279d0bde30b844503ea01dc1998441087a1e6c39c873b07ea185433080cb1a66344c1c3837d05ba345c12882f68f3707d439c873b07ea185433086410666032c1c385a70706168c01f808f04420a743cd9375278a069408780232a4e027407593f11ce6393c6eb8db11d1a1484128936a8f373b5c77680eb1b1a39dc728864584a217d602e8868845f4f140d2833880ef185c22084450c7618dc2fb861b07d64da4a24805100ee01ac6898d291a5e34d468286490f3634cc33e82cd0bea08bc69c45f583de1b442fa87d10461185e70881f50c62144a17bc2c917cd08be39c87370cca0bda065c22f26f6032c70143338e761ce41fa96e68197032c1998d0c884733ac3558c80866710e411782731c2108be6f680cb1a1a08bc402886d0c8a090c1998423089a112c76b4423884611142268ea28847534430b844d0f063baa199c22f100a21b432286490666090c39384230cda112c438442386661c9c117880510da19143248eaf084521c630b86191df21e0c772422f8c8a090c3248057045d1e6e39d838706fa1cdc330948b05b61aea322c33304fa38422a0c1050ede1cc42a18199299d144e39d873907ea456a211c2430cd90f7e082819902e10cce065961485ef150438a422b8a5e1912065c24304e209ec7cf822b019652d417b837d007e0e1c39c859d0e6e168c78985551ad21c5431e840d0cbe0b741998e6f1c963b1475d82c9088e31dc75b84bd0ace31e2199c435086239446f98f09271d0bde21182f71e4251cc9bb850b06663a2c7258d711ba50cce21182f70a164ddc2188fc706ea0e0c19c865f1e260df42c283df0cda21b440283331cce390c7498f9926490cce9c78e3f1b8a368c72f8e6302f60c541e78abe85ef3c4c17b842b1b9e391c74393d5100a21b438c8eaf0cd90bde7898332819708ac7cf827b04e209fc12182f71e26144c065879b06673a2c7258dd31d360ccc9ea479b885637f2065c59d0b46157401f8375070618f4a39840d26ee137c2858339044a032c3cd8e971cc237946dd8d551df91e6e1ba838306723c4c4388e431b963a2c6d28e950a5e03f43cd8c9b02322d32438cf1310e237147258da31cbe14bc18a8c9a90e321c46f18d9b1ba6186418a86d1277e4e3a438d3d50f9a212c438852f1ae33b246aa8dac90e34dac64d87050dca36e2289cf131ad221c475d94731d16392c6e98ecd0a524dac6d685130e610bde115859d0b460bdc2ab93f08c8b0b2463b42f784563e7c13d827104860bdc7038df71c3a36fc6f6843d0c8a4f546fe880526ee21b470c86190cd90cce402861b24d90bde03583f504e20e0c1158f9f007e090c1c385a706ea16542d181f5011a03ac07681d3013a008c08793f125ae19042fb93910af205241998eaf0cda21b44028d7084570bdc20f8eef05ee10941fa8f9f04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x46ca4a6c3f507e625348ff844723f5253621a842f240d220e1fa83f32e6a10bc8f14027804e19e44b04871878a567a434ca0d07fa284a013c95d0bfa003c4418223002e22dc047896106b22534110802710d203b407586c110e225444b2c24d21c125468cd84a71fed21a6013800f002e22dc0478177110625342fe82230c0a0d644b2842723e64e841269194804f003c00b88b7011e05dc441894d0bfa088c302835912ca109c0138d9112c225343608950804f003c00b88b7011e05dc441894d12c217f4111835912ca109c110829d00c621a401391f30d8247e2013c00f002e22dc2fe88830446023c0bb8307004d25962fe800f04461814183801707e6479c9d0918d049a009a4b0c3f321e22574215911892bb0fd4880494d87ea0fcc4a689612381253645b83f507e647044a680eb0d823fec25391d691070fd488083f3110625744b0d1d3085646d24aec88307e625744a688b707e603b436184c105763ef48da8d9b23a9257644188b712ba03b4361966892bb0fcc4a6d1cb084e46d2441c8b707ea0fcc4ae8d970d861af44b08da3090a36644a68883054a369407394ed12ca12e42538ffe9b4b3f3c2138fc891070fd41f98883213d3666a7689650ece1d844ac963912d1365e1f99119132310ac878495d916e0fcc4ae8d9701da0aec4c8894d1b3244624c8c3f507e626442158e050552483a4c8d169054e48f24aec9910d82368c4ae8427221925761f9915d241e4814153894d288a257425d94ed12c9368e00b860507ea0fcc6d18427110609146d44da38c0a005c84f82451b234e848ca4991916e1b2407682bb0c0a0fcc6c88d991b46005c45b80eb0982369412289911b534e848c64da5a2d6129c7f94991848a09644c882a7054a3f524c8c605002e22dc1fa83f3130e10541fe8991131a17b49d08725230d368e45b83f30d8e48348b4923d01da130415382bb1fa6366e23789869b3310ac12e915c9b2f365c902842b2461365e2188427241936464a886c892c348cc213921092a3005c45b860501d610544b0809312d24e8416f89512cde1aac8014b13962646d2682d3dd09ed29268fe8437089a110c8ff4a45885210d47bd49e1874650124c2ca4514a6158c52440938b82024a463c415084522de1f988b7118e10dc4bbc4291e5523462208f84918f22dc46383f507e6110c87648c787ea3cb245bc3f507e61f3e8789101085a3cc23e1c58126c918960ab90068c1f0f14930450d893e44ca1f4c5af2b4906760ce81ef9a0a0fd48858d7b0852344c88f419d8c0a0fd41f98d7b0c4a363487690ef21e610e421a8f2b21e2364428685d310aa1e9492e8c2327da351437081ef034a067486d90531aaa42cc93d83f31b1a0fd48768d7b0c4a43cc21a850d0ba621543d28c2308723cac87890ef1b2249746a293ed0dc207bc0d290db033a414c6aa90b3062a044413890c72c260cec154897683df1a240178111013e0fcc1fa90ed07d2005c007808f01d6431c7f182a900be02443e181ef0ee6045408988d1057e231a0f7c1ef03da366a286cd911b1a0fcc1fa90ed1af61894879843521e210e479590ef07d2005c00788b701d6431c7f1805f0122366404788ed0f86143480a802f13091436007801707e636341fa90ed1af6189487984391e5610d48788d97218e366404789e11b22027c0e093a70a1a183a3e1c7cf0f8634b443b8d9ba16609c484d4d9987e6069404690db04ce25926cbcd8d07e60fd48768d7b0c4a43cc21a90f108723cac0e083072c0629246cc8d9720293666010800f034205126cbc1190b0a23b26c8cd8d07e60fd48768d7b0c4a43cc21c8f2b21de03b47d54d8d9af6218631288610856449a430c3f5221518961fa910b1a0a0fa400b800f085a10a488b911f1e7600943918729227644e431286d110c21b04361808f26ea44d489780eb02ee41947f7805b0a5e000a430d0eb048609fc13c90ad218600e49c7886128b9361e1fa83f31b0735fc876843121e535fe213843d220535ee1fa83f321fa34be213910a946f11149b04997887610a47c0460f8c1618142fe8021002e003c307801d1a5e28dc6bd88a70efe308c6a88111132e0ea41058ee3250135ee30586050bfa183c6a2930b0d123b544cb4d2f87ee0fcc1fc85b30a3a126408886891a5e308a6bbd6ef1aa135c636987ed8fda370a6b5c1f103e61f525fac3a317e9344e689911681270fd41fc80929ad31164a894d6387e643ba6a9c7a7105e13da6a7c3c91a7f0e8c1f14d39876e0f5269ac46d21e934ce1d087a524ba3c1c6a34d2fa52e3512694c49f0e9d349637081111cc934763d6894e9a2f1cdc2de927c9a27387c2ea85d71c4249f2686c689013e34267568d449a0b0fcc87e4c0d9e9a5bd2589c42d238126f62d094348fd33f3c84f82a5239500de01b862904b21fa42014871a87e1e6e36182ba8cb319fc34082e08c2f047408c8b128bb701a49e145a7a142433412d8f308b470e9ca624527874e3422277c4ef20aa14a488444ef8a4e1494831441b89423fb2199c25d06650e262c2851a870716b42ed433385ee09848d342f7a3ea09648e642e5928203544db42cda8621bdca39423187424a1c6a2422f834a023a07dc17301f508ae005800702e103ee60687611815032e024946480ef01dc219842d1d3d01de69284271a3900ce07d822f0196) (ReplayFast.packedGroup 6 0x9c68990cb079e437c3e3911111f71af46c347c7804e1a2439486cc8f13007450085e98b0e009a0cec1b506d5007650387610f8e3b1450385c70d4a0074756819d078a3a5c3c485c30bd106764c692f7077a24e200ec1410c16181435d85a30d4a281c7628e5113923a7c0a0860b0c0a003c00e92f7077a067435d80df01ea03dc47d80cc93933b144f58a068f133b145038e510d4a172c42987891156170c7434959811a585a3e3cec5140e1a944c686050c16050435d895905ae037c06782c31d8a281c74f8e510d4a381caac85fd07ea003c87f90cb216e018c32a87c70486374c4e44e0792722834ad884592599374e122825906ba46124e4c223213d261e4348e6123f52566302860b02821aec7628a071d3e394435283f312b20efc877898d1ba621a24acce510c0a182c0a086bb1d3e03d407b96551d8a281c35285fd001e00747038221019a261c84f858f24de3b244c689c912b207fc4c04ec9a7fa067c1ee4e07802e0a44a81498d8eca5b424c3c60b0bfa003c1f9801d0442033484f81b90d46381c87790cb222249f415385b5130e0ff44c64ec59ca227c26eacdd52dd91e26352885310aa22ac955874f0e960da41db8a0d143611643c484a893d71a94b6889ea9d7f45548b78251228d3a7e74f8ebb89662182757ca2f1ab53ab60a0860b0c0a1aea74fc761140f050450349698ec225a2728c4c102823a7c51494e302823ab474f876112d2009c25c8017001e3a8c047807d1ca21af43918f8f0e7a3e42756c1411d3e4d0c5144ea78b461aea751c76111e93a7e25c88609d1b3dfc7468f888c1f037c3074e9781be498274ad6492abd28a63b0876714513a4e04f80f49d1f11ac2348fb089270fdc1f984929d1b10ac7cd4e8ba1de3ebc8884e87a5ea557c74348fb91064f94947419d833a23ea743c3b7127139de1ce82a9039139ce019838706ea0ae2249c5b7092539be1ca93069cd75bb492d95e89b0f361c1fa83f31ccf43bc87f842b221d398e08d900690f70e4c43d47c1872a1f02730c415143521861f9886121f938461d68e109cbf0f0cab14e5187ea0fcc72895930856396e21c8f769cab0fd41f990ff21de10b47974e5187ea0fcc8fd8a37243d392e1fb83f30d821af4b574d8da83a17323cfd3df02361e7a0a0c14107e61d9c6c690fc9c1b206442c4dedac765cc26e5c415095137163b38ede92af139c4124839878e372a40ec81d0b950fe698283d4866712dc2e8414192ae130425c88391ba60ccc50688db08b2009c2b985791ca2286c20a81411bda27220a0c3f307f21bdc0a0891107421734429885525561e9425492730d4a04443ae858f0a3905060a08dc49bdb286c46d83f50042005c7218911037216d4706816d1272055c82a43339072374c1e192af004e0f94010800f07e60fe41a987270e42051419948399bda538c0138a131bda157c2c08e511072392c9c248398972255c2608e51141a284c50d893908b2131c20a81b710721fe437e881f0eb21a942544e51878627aa6f6c5c7004e37b42c44e4f87920b8a4abc9eb097218142fe8017001e393c1a9835b2742088c01387291c26255a727c3e513d50cce28e858f0d9d0bde19982f69c9725c437e93110d4a0f241718a1b097205444d5883b28161df420a80cf095d391e3d7930e9c8717349538d5a9c7f45c48ef824523411ebe3d785cc9c4b0ee4b8d4e1f8e3e1b3270cc3a3078655524f8c4b713e1385e987845901aa12dc9664da18dee16146d04e11817e4a22706c737229d38161d983d09c0707fc17691489bfb574c41984f89bef15c403e81929bdb0b8c1e48dec9be7082ca484ded87ea008400b83f90b821c340b5855c86370c6c45483671b6d379637490229bc703043514de1851a377606a8e24892703042494dd9acb2052c0e64dd78dd242a26e9c585004d373e948955e9b971ad41704d99874636626e4c1b7098e369cb764dc587e60fe42da96d29b870f24acf4dbf8b6e559a6ddc42d1e6536e68a89145049e3d121a8c35107c936c61ae81b09b530e54a8d4da587364a0ca97487d90fa35626d1d28524e5366e20a910a88df11bc87e4d99878255526b1c35704160cea517d2a70ba52386517811b11c1345e42a88152a21294e0a886fd0ab1097e12f973294471a4c6b7498590aa4974a97496188b256aa4a6c27f044523b60dc85b11a2d23a637d8734916f097412291988bd317a4476856b14a517a62b3857311d1009e01388b729c6121600b800f2686023a049c3c12901009e242802707e617a451185670ada15cc50d8a1311b6359c049891114521d840ce45e9898617a2441c3bf265917a6013888307ea17a4013842f1ac517a61f990ec890b009c2428961129a26142f44d97879e43226c8d0db079e431a4a6cd911299261645b80172786003ca20802707ea0fcc392871f0986146c2ac89849b23110421483f52205258601388b707ea17a4140894d08521104881494d87ea0fcc879843521d917a64a6802707ea442c1f985e892bb16fc2d885dc929b009c1fa894d21ba0fcc21490da92a3188c782494d879e0fcc4a68429218d25361fa90c8890b009c242888387ea10a421d90fe890b0fd41f98485004e22dc4a689511106003c00b88b7004e0fd41f9944127861c9438f85590a3617844c24951929a0fd41f982811107220c1e791b1085e)) (q (ReplayFast.packedGroup 6 0x28d276bc7a524ba575a769c1110f4a308a766c6ab25ed0fd61fa87fe9d9349649244ec58b821d5a75dc3b7071e1d8cb0048998b7e226400781e69d6f0ed451dca3b03b53ad63d2925d184649e43a04ead811a06c2755d711261d3a9e1db89b09d4716c4aae4dfd824237f23d9c82f0f650ac615882b307153a7e56c876315d52836a2e86d1141a1eea056c2a90159010e04a8043001d3a6e9308e9786da074a743c07125b139be69693312925398e24a8d1b213d1e3e611878f1a8d398626385329cab16bc729c4bf0bbd3946b4185cc801f003c9314527801e149a722c00f1c89392e00796a69c77003c7294de9801e37a271bc00f1d6938a6007964a9c1f003c7144dd3801e59d26d6c00f1c6d361e00795c883ab003c0ea40e1801e03826c2c00f1c1d36060078e3a8c9b003c326464f801e193a42ec00f10b917ce00785f29aff003ca9d4d7b801e36126a6c00f2b5934e600792ba9a43003cadd4d13801e4af20e5c00f0395185600795268a9f003c6c042c1801e0b022a4c00f266d140600786148047003c011447fa5ae4b64300854f0a9211fc206968d0012118c2804c178b821c343ab494d807e25324bbcc1712ee3cb260bc443086e43b2529c4c72e1d293e020840a94530fd444e4a1b807a019c082817126ce052a509c65d04f249ea506d39b0e09280613a822e935f0b5c35d498189a215dc28a493986fe0dc419a491584ba0a944d748ad915a427a488c00f01665a8244dc00f0172226a47ac8f5122230642b48c16922315bc2b28c1c91eb2a4c54b8561152923b6b5d8ce519d2159456e48e198c215bc55548dba1ea13cc8954869a19e21a4799824f217521a613482511e49219e1a1886185da0f623e3c4db24ae4c3a305c52d0c0b1294a0f401785fa1fda007c00f002d17a64178816801f17a400745fd876e39ba234c3b700ed0fde2e9885307eb22ac26d43f397d64c1451a42efa82621520f7c0df078a4ae20a0c38f028105b692c88ab2492294c6ef4141868a0f5203bc6ab25e9009e1e294bc803b170c307400f801e005e500814105de28a4430400f804e00742c18017262205b400788ed00ee16bc2eb891503de11a41fa41ef83de0fcc80c43f591ea046c52743f38ec61f1a03bc017004316fca9f400f802e16fc0dd80270b06008400785b110ce49f41be889901d2039c03b416d802e16fc0dd80270b060bbc30585fd0042003c1f988db02da16c4a7f886724fa26040608a0d10d21a8c3498eaa82db009c2c182ef142616fc0dd857d07ea23b4488811b02da21a42d7927d1cc236b20b6c2ef07ea0fcc730903e802f009c2c1857d05de008400b816d07ee236c50d8a131272055c30288ed1cc62442302c2ef07ee236c013857d143624e40ab8021002e05b42c1860b0bfa003c1f985b129fe219c4c080c1141a21a4351869321110fde013857d0b0607bc1fb86052a7e17546c3872907ea005c00783f30cf2023c6c88e550c2710fc2138f2c8c0b16bc3b188e087ef009c00e86130c1618142fe83f70e6e16f43ae875706f6374438e85d71b0d29662de875690c335ec4304a35872634e203bc3f507e601da4f8c5950b3a177a249c0cf092525a67f39113094e43fa3c4c3bf2531124e85e8fde85df538c9a182ef002e181452c92c50f1228040a085fd001e0f941a9822312d228d498e4485817e0ada177c4930f12280400e8017001e1fc4242808f1d7627c400b860509262964962829d079a00741fa8f952446474491c9197049e0bba242c0170c0a2964962835b0cf212141444a59a9ea124a520c7612615124e24984c1003a182c2fe86a307ca1b1451ac729004d27261de89b29127224c4e4825904ba09148c449c99392091c8bd49499d62499a48cc3c30eb124060d2819b0ab1124e3c48a01003a17f400b800f0282009c24994e30d963a8c33c87290442023c4b4807d09720fd41f996f31232427a249c01d0d921e2450084b90d12124c013855f0f1228042e5885524ba1d0c6a2839f1201124e2498948930f1de43a14949803a3534364491984b23dba48ac0270bae16c42d789191229247e218844b1ee91e26261801d0f12009a03bc0771d6e348421f8e9a91db009c010800f0b0e160c0a3478992921b2a1f4d09f1e9e460a00ec60b0c0a007450083e911da3a9c1f4801d140216c43c4891f0bbd1e264c3801d140216ec3c48021002e16fc0b680270baa0fa41fa83f30b0628d449c88db1cc2055c841908b087a21a4725908c946b007450080270b0616fc2ea85bb0f120fa44768a3511c2392c6c34a35803a11a45004987803a28042dd83e911da29642348a1a91f7131c08e970e88d31d8c0f743e988d2007450084bd11f60fa2234c469123f00742618a0088d311a43058605123e53d4b1c86ba923f11a430585fd0d46009c4a486cc9233009c1fa83f30afa160c48f891907fa105425a91fa92931ca41f2446988d2283425a801d1402130c01383f507e615f42c1898691c3290452c8a4f11ea37244a447c7896a2902234c01d1402009c2c3801d14021f1c26180270afa160c470846903dd23869d383f5122a28d44708415202d11a6689802707ea11a46e98e070d7a35fa703d0d1079e43926e9c3f50e5235fa689c0271a261ca46c34d1387e6281e6c890fc93d744fc8a4824f1e8127268b9824b23551f1e00e8a010986) (q (ReplayFast.packedGroup 6 0x7ec0fa94bf29da051c461875b06da0cf4393833491871c8438c833a8e2b29541e687b30e2a0d04a948fcb0752242c0fa87631cd600dc461834912a9230e46282ed118539ae3b196b9290e1b844008ed30675295638a83412a5223c41a48fd312cd232e0fd81f5066e349419a47159216232c1e687b306b2161c30386110e2a43a487083cd0f6600540fa8de514aa149495a90dc9bcb0edc1c987631bc9232e1e687b31216232c1d483cd0f66280c711c3b71c4525160fd81f50222046c19e86f71495232e1e687b311960d5c00f801502e2242c1c989f71f52248c73588f11332259c7d889449cd71d8c4698e6b12613ec61768dd49f5316fc1e687b312163d1ca6081e72e0e0db4711899912ce344451e4e23872607ec0fa8763207a388c6d148cb879a1ecc4858fcb0752232a6f2d03d29d2368a47ec5bf03cd232e5018763076e0e4c0fa83d510021e944bc82311a8e0aac8ac48878b7a55aa404c7ff24b222ac80144898d1258a2140c6892d8d00de7fb88bf03ee003400f81f50036232c0a290ad2186436481388fd110e00d415282a709be3ed489780cd0912123c232911721fa18a421f803708063cec87588090502039c40291271a5a3fba4b9cfbd1f4e3ec245fc8bf11970d5c7e948bf9bca25cc4e08fa9118a411cb1488a90f0222fc7f983d4917f0ed41d988cb117d411e0fa86931f4e030446e4fa983ee07d41a28679050e3ea46b989790d1207d47d380ed0d993e9e7d78fa69f530ecc78789e313453e9e7d382a71f51232e4f188ca91ef23dc1b39606a0830ba41e8503da8aa0f52471c1bb11c5407e47893e31495400ead895872abd3e860a885329e6f12cc0794f0f876a24c24f1c1f703f20f144f14973871e0e444b94f0d8e4225c24e9c6790d8d245e2b785ce91c71cdc1e4928a910f245c44388e2922f3c3c48b89d29e1727044f3834511a53c0e0fb81f522aa5cfc8d74ebf86b63f4a71fc7612e0537b645784da9bcb185c4fe4dd78d4a1b226dcc00d002a023a507c1f703ea38fa4f9cfb91e0609247db48b9917236e24f1c0df05b527368a0825122d124260fb81f51d7d0a0e484828292ef3d541249172921307dc121800d002a24244bb90af1f3209241ae808f1e4d25de12181f7001a0054122825904b63c94858835d011d24260fa81f70486003400a9095212e093c4848f2292bf07dc0fa90bf21aa0914854428385064d0c00680151213538c047428383ee07d44aa835b0505236e26080f8910f221c46648b9a17e092479b4887824222e230bc7b32a52003400f86170b624ff4a98814a8c2f1ecc9a188872a5217fc006801f0c2207d40a288db0df6185c46688c511c6375c46148db8bfe00342d68583297e17842cc84bf081a145a30bc01f001a05142ff86110df6185c2ff800d002a01f4047840f1e15185e2ff86110df6257c4a986171bc9221ea7f9529001a007c0a287b3074a54a430686070bfe07dc00681f9002a18440fa934307ca0adc06194ed0986392c04785830afa1ca434292b512be254c461811d1e191ecea9487b32a6223644e285ff001a007c30886fb029625dc50747b3aa5218342ff800d003e18440fa87b30b62221ca9886fb02960f6c1d68dbf0d46236c48489cd0d26231408e8988939b237408e8a2a9213429418b912a91b7407c81186e91f421a4c4c448878f6654a4a7f953112e618342ff800d003e184437d814b13a636fc4e684110d461a4c46d901e8f6754a42ff800d003e18440a295310df637b44f9890913a6046c3d9888713c61d8c81349f393e6047448bc119122d27ce81186e913e54006926889e9e1707d47958f0b26b23cdc27989d292ef04746f247cf92ee1f3a7f1c4a71fc537b6a9488d2910f005400f85bf1bd91a164438685217609248514ffd9fee2552756c35f1d593fee1fa889e9fef0d7c7f34ff386823f4a7f3c08d2d2d3e7e1d989a29e23181c00a92d692470ed41db894492370edc3b188f7aa5e49c40a047b391a617fc30884df0df6007c00681450c0e00547888909121e23dc1da86e9209a1ecc3b1891b124615f4386816b1f3d3c464e086e92ba61eb445485ff0c22137c37d839913ce0d143a2903d0d120d84261941a9e1f046c08e89089d6f055c75b4f0d9e1a3c3c823843f207d3c3e216843320813c367878f0d084e3c427eac1b71fa93f5e1a189e69fab1164a364fd38cf257ea7e8c3992c013f362e095f69f97003400f81fb03ea0cdc19a86f7028d3f2687090eb0b92437a7cfd2d70ab123f64b988c5023223f27cccf991f3d3f1e35a82dc9f7b3ebc85282a521a13ebe15582a9212d3e864e686e91455375e0ff8dd69f3f07dc0fa8f9ba13242c412290c49f3307dc0fa967b215d2176170885d05b5265e5249705132e3dd65228f749f230b84aa380e09f1f063c6114d439a86076a7a7cda125be3b627a6c27124f53bee00880071df5162e239858b09ed3d1e2df8e549e8b0ecc17496569e8338f43d14f2182ae15a4aca4f13878a037c0f14f098ece3c163498ee49dfb0ba444f4efb8b7e075406d81e49df328a49854eef945254ba007c0d7001d3bb626c81670aad1c4e00c80131c751c4638987110a013bae2b485ce9dd312e420a84509dcb0e54a8b83d69dc71d843bcc7792a5d3b863b281408f6756043d989b29d4f1d947534edb8b7a1b3a6d1c3931b46) (ReplayFast.packedGroup 6 0x44222a6c5f521d1143e0c58185223a4f04812405d8062435a02bc57b1d0d00c6018910900ae3ce4431912500ba3fb4a4591330592039c48a8fb280bb015c79c80312212017487d8863224a09141638d2d122a1f2c7d987e527560bc4153912c847b03ac79c405d80ae3ce402e8fed047a03ac88a423d8062442402b8f3900d608f202ec0571e7200c4884806b00ba445411ec43d25b6449202ec0571e7201740768fb280bb017402b8f3900624424122949b0f76201499293eb2265015e11e912500ae43ec015803122121534287423d80ae111487d405780ae00c48848245047a44943e293251a5a44cca458fec8f8b00ac3e492dd10ee25447d993ab225908f60189109047a143ea2f8fec847b143c88e8449047a4452287c0312212196c015850f20c6357c32ac72921d11536122854d12a244b422291250d8610fc88a45f58e5244722a6c0570f7620149928d2d2266449421f86c1222908f6018910928be3fb4122946f1f660a942fa8e3c80631f140188f39005610cc2168437222a43ec88e93c1204a1ca479c90e9030a1b042a69132806300c487d8427047902ae96e945d0e4644da018c7c50caa018c1228031222a10bc88e9377278244dc812945b015538f636091328f8b449421c84311e7208f6018911480ab039c7d940318caa091407680eb1f663fb415280311aae015411e87c908ca43ec96e94030f8a449227cc12109f111f600392d8812f025c23e92fa9c6b06e42e084d12752359a711c72f004a1cd227ec1e503c6163c74b4483881a103c241847b09fa16aa0adc0fd02f6056a6fbc03f28b13796a978afe9b8306f430a83729b7b0edcb054db7a862125217bc2f7213d368e1c993069b030e4c3ff880124b21e94924817d24e5258e2608962948b2f74a7e42b18ac23982019c033056128de21b8a44929b10f451b48818c862202389c5c31dd9176e005871284eb09d42ed4209862e08221c3c379070d18c6318894c8d371a6c6de4d09a63238d2525c3992ba928f60db94d893c75a34b7049a38c56586a4cec033266522362c2888c92f317146e049679a625afa4a9c35929cd0e1e1c38d808e231704388875a92970f0c171400fa70a003ca0549279db2348c6d043f987f2173a465c3b52d3d1e2671e885286230cac4db430b81863b2a162c979058a0e940fc81f5056e02fc0fc81f5074a0adc04f96c70d12232a162c78912f207e40fa83112d8e0aec928838d075a279c4e0809f1216268c1d98f51036a027c0fb81f51a8e1e8c3d688a927da0c2c18987f7058a4252188c78912f20c444f348cb9a12242a188c9a303f207d424283b312160e4c0da868903ee07d46a28231113a229c1a0877f1196308c4e0830906221fdc162914691070d046db4789924e25e40fb81f903ea252c3c483a51106267415b494b83ea07e424289e3121e24d40fb81f52c2622bc3d890030afe2892493c979124e07e40fa84851216252c1c981f513c6584c40083d50afe248a4a5c1f503f212141e68f0b06820ea47e5492792f207dc0fa8a3d13c6368c2bf892314960d047f389271296259c4a995ff2005292e1c981f514960f526d1c1f503f212144854a559cea200251ec1f903ea121451e8393121528f64f189310afe28f45014a4bac262002242c3ad090928f60fb81f5101228ae1268259228d202640495e8933b03a407391171e7610cca45910a93330d5c30b49898062267498d449389263f7c7f582c91fb92606030932526da448a484c1f7121226048c0824b23b92606122825d233d256e0fb81f513d6091412d8f4a8aff07dc0fc857e928b0e4cb9748c5876e2312478cfd7138123760fb81f51f6e3ee41238fba918b1d9498447b389ba52ba38ac6bf05bd15fe1e38fc689e707ec0fa83a9066910462b385ce86571c542be890b08220f343d9832b0afe3f2c1d4836d060e1c540fa82e309e626646f28763069200dc4a544f392161c54195857f079a1ecc7e5836d075213cc6bb83cd0f6616ec0fa82e3118a39ac17680370bb2256a462c5d9130113ce20883cd0f660cac2bf8fcb07520db438a85bb1216003400d876305c617647e98a3d019a5a744b3869301520d247e14411879a1ecc195857f1f960ea41b68715121610443b182e311e1104646285bb1aee176446e432b8afe234c1e687b306ae13cc37e83410afe1c5448589890ec63b4c20889670dee0cac525901f128a1e9c2a88df693130f343d98341001a007c4c4814714561b841958e651c463b4c4a244f389e615fc38a890b079a1ecc1ab8a550ec63b4c20886f706621c946d14ed3802a007c7278e4b82d63c442ac4da383ee07d452588f112ce046c825902d049640aa52ac3cd0f660d041c9800d003e26240a38a2b0dc20cac81e8eff1e020ec49454a2b879a1ecc0fd81f5067a0db417183cd08221eca4c4c3cd0f6616ec00a85ad09a21bdc92f855702224b0c6d18e4f140513ce2bf871512160f343d9870d0e3610462088763140510461a085bb072617fc006801f0bb21844208814714aa26041db8da3207a262427984f1242526265158d771311260651e8d771331184630686070bfe18442d68e4b130115fe38a857f29d9254eb0987b09297254c4a588cb8752232a52ac1fb03ea4ee238ac715079a29543d94d759f96003400f81fb03ea160c3938d7494ab54a42de800d003e)))) (q (q (ReplayFast.packedGroup 6 0x9de1ac89c484e71d9c4fe426b8d262822131c00d002a006c30b87230e5238ea130c9350ece250212ac3ab101908f630b9569065508be06a89a6845b0dec2cf875c840b3a3c7d54203868634420d9c0a91cba35420c5ce8b1d1e34d20bcc97d121e02a450440cb8ece1f0202ec05d14b502ae00a801f2c7501bea6f952e80cb16fc729406389a215dc2ab405d8ece1d84512405983ee07d44f5895b12ed01366c3804c80af348c024851a80ab436479d824f218501362da8d1324bd00d6365867f0d9900c6144803f050900b607e805b0ed100a686b8031005a449401490fb088a3ce4215910900d61104026911c806300b4892802921f610ac88480350c3621cc0169125005243ec2228f390856442401890ab21ae4fac220911d00aa150c8318981218219a47a64055805a449401490fb088a3ce421593f1221100c601490fb005a449421e9115088a3ce40768fb321ae00b4892802921f6111479c842b22124fac899861b28ae00c415287bf21821f943348d5d26d23fb201ac02d224a192401a404d84ba013401f90aa805b01540168f39005243ec02b911d0852218c8844055805a3ce402a805d2181015e0168f3900b242ac01f8057221201ac32d96fb011d015e0168f39005243ec21391150d8203ac02b402d805243ec221854d005243ec0168055218210b42219109223a4ec4a2f906321ae357c7f6405980b2015601490fb00aa090c13c827304ee3ce485590e9005a10b42219109223a4ec4a2f90631fda05fca4980ab0f09015e0318fec80ab50f402a80f700aa3fb403781b280ab50f479c802921f6517c21691088053015c79c8055224a00a450990c08053435c032802900aa44949e0911d00ae3ce4065851f09de156401890ab28ce43a41268bfe8197015489280571e72017613f805c80cb015c79c886300aa449202bc055224a0194831805728c24422032c02900aa44949e0911d00ca10dc88440658052015489293c100ca42aca33807b02a206bc88e90e9031618bc02592db28c65004934840f0026430489b84df04a617941838d1b0f560512032c055224a015c884946300b1015e0148055224a4f0421b911c80ab01940149269226e015c02a86190096142c97f94732a3e435c23290ab225a0a9c18982030f7e4b7443c886f0bd61a5202ec05d2155019602b83410cd600a4934873080af00a48748065215651cc02b850b04f644742268f3880cb43a40328f39005249a489b804b0196142ca8f912d0e7a44ea065c44d22390196014827500b3017486040558052090c02a90e900ae42ac131824b1e7209d486040578c7a032a02ac2430052012c135826104aa3ce485590c11bee18f4a39813b044500a601490d6806b4dec8604029806a442402a80291fda016489280eb08624452026c24304ce081201ac055006a42ac0148fed00b2449481284210cd2430412880eb222a0134223911c809b18f421086692182156c3208065009a015c743808f0a42150c13d906326d643a202ac035215600a47f68059224a386c70e8f3900aa4424225844d28e64b7c88a911d0a0a11ec29c8e8680ab3ce402c8439224900d60148fed00b200d479c80312182449421c8d49221100d601890c1224a097401a92dd10de35241169108806b21dc02a4029805242ac01890c100b2449412e9025006a05e4896895125ba21bc02c9125036608b630e86470cd905e601490ab0062430402c9125204a00d40bc82cb2266198c161825d0c3a18d49d58fb301220a944c48465081a080600392c482f300c486089151f6605e40d9d37b221105e6323825d0c3a4eac896942912a100a60678059224a409431e8179005e00a47d98f39040243041638d2d100a21b40d991090942216c88a417982f23ce4116820184e201a49548200845b05e479c863d019e016489290c1058e34b43e488050f1621b40d99109094244541a792df10b644b42328fb3012202b20d9c059224a430412886490c7a013470d8e1d0ab61084035866125be44cc16f81b3045a19b44408619225a11fc89b422da1d2430402c9125204a418c0bd8d55155e44dc9bb81aa836701ac13d94410442088ca038549064e53720bcc63d009a016489290251c3638740d98179030e418c88e844b222a10e424191090a7a5272100d3a12212198c03141b384d239bc860937b0872442202cd02500b23fb486b82012212218c79c802928c64304018824f2156013496d947300ea137c831817901fa357c0d990e90f0a09f43c993db2bc9080602c8fed040201bc88a420180b2106a037c6c100c7129c8994059a04a0164032807100de3ce488490c121ae014421b911d270244dc32a8029049e08ba02cd02500b242aca3490c125b644241008063223a51cc284913721ae08b4121827f04fa3ce48748029045f0c54287807f0f0e1fd41a6913a845b01648558201223a435ca3490c1009a455c394913b011e43a41f28f39049a143c1e78a8e840b08bc8744201a5b6442402c90ab040210dc79c42018abe013413f808f0c6251cc1ac86f70e5d0166812805d2182435c286911528de517c7d99109040a447411e82a5006a096c0c380591afa01fc89b878525ba080439290e8840b0a9401a822d1e72096c02c943304ee43a428782048a1b017486085f5223a112479c827910c6141c28691088beb08b479c94630866) (q (ReplayFast.packedGroup 6 0x34022adc5bf0b62177a2a6c81508e114e63be84a88a4f51ac239450f836e0fc41f785650ff2143a289c1b707e20fbc2c687b903b5143e41b85048a1b17c42f788af0e0a341a284d4c9105114161f883ed02ae14ca280c20f0cee0a2a279c8b7139913be2779215085a48a2277c4450872480a241cde515ed11fe105927488f70fbc1f887f8883754bc453881b122d0dee038886a840b09dca08809c8317062c102434f824a09da1a6c24704b245da19ace4d03910cae680856f145d0ca61c888c484a73da41299180862308aca2042e580925792162c3ad03a50b063689418809b09c46fb400d801a0132152c00d1b810a0e0068710801f00340074043801a010a140c00d1df509f6006889884ef003444d4273801a2442135c00d0a4d098e0068e4484c30034289423d801a3742117c00d1c5107ee0068dac83f300346c341d5801a0752070c00d01c107de006864c83eb003432741bf801a35fa0c3c00d1af505e60068d4c828f003469c4145801a3482091c00d1a25032e0068614815700341604061801a1402011c00d00450176019822080b301849c940378d123a6200fc1ff0972427a00dc1cd039e0db400ac58f03cd0036141803703ee07d400f800d002a28ac01b81f703ea4564122918a802b00540fb803703ea003400f801b00ba23640a3805900fa093412c8f3c80bb54a400a401b806e07dc0fa83cf1f35005600f803713ce0bb417582c500ba0a92006c9e70156007c01b81f703ea0bb4162805d0c2e0cac00684c304fa4c72006c00d03f2005400d8737078e374a02ec57f00b902ae00f803703f207d44f382ed05d625b416284850ece0c4200fc145030e007c0bc870d0c2e15f41ac8ed2803f007c0a280ab06b2032c30b805c803f05140558037048607dc00a81f5003e4f0c79f401f828a061c0918015003e1c7c3948e4a830f27dc0a28123030e185c1ac834113ce3c3c1ca83d10ffe496449896ed11a5061e0a28179824602ac01b824303ee00540fa801b27864f1c02e82610afe03940df82e50ece08ba0b5c4c301ed051e01b8243001a0054a94808e828b3e6401b4123806e07dc0fa81231e06224c0a2805d26220f2417186c104e6181c00a92b5143e285c25c956c828b02ac091803703ee07d4449800d003e16fc0a294bf028e098c4ae41458b7e048c01b861703ee07d444981f9047a161cab485dd0bc216bc0bc86c324a1048e0558037048607dc0fa812301964e1c02e861706b205144ae87291b723cfa0a2c61706520d646ba94ec8247007c00a80ab032e58ec01b8243001a4e641b085c30662032c02e857d0bb225743088146819700dc12181f7002a07d49e193c6815700dc0fb8015003e07d40558123028a01740b5836d05c605d40b889710196066c38f8f3e819700dc0fb81f511261c5c19d88f12292032c817416b8afe00dc0fb8015003e07d400d88e302d605d460b858101ca061c47881fb11263fe43608fc905c907ee00a801b01ca00dc0fb81f503363cfc36080f6830f07ec0fa8359066905160918015003e185c0a283592b0a05c20bcc60d0bfe003400d86a3019a05e44be826b1f7d051630b8123006e07dc00a801f03f607d44498335067613cc1d58723065605142ec85bf0b7605d20a2c037001a006c066817911b9048e01b81f503ee4c7405581f502461ca4391833b0c2e09cc4f34123815600dc0fb81f5028a40cc8a691790492091c7ae81232351051680880ab028a07d4834817d04ed0516055814504ee05f40c49074819707d419d8187062e185c065427791a6279c11e8272830f00dc0fb917f048e46b20a2c0ab006e07dc0fa8145030e09dc39288b884ef1b8418b81fb03ea09dc14088cd0ece0cf41d5832b11d50a061ac823d019509de13b88d8830f05f40c38f16828b02ac091c0370486003400a808f0e4a54a41ac80cb062e257a065c9c50ece2772055c037048607dc006801503ea40d48aa89091e064f1c392871f0e52283c8f091d9062e13c431386d10dd6222c3cb808f288205dc84080fd024500de0fc814503ea121414080cb12aa3afc7fb803701564e1a01bc5c700ba00dc4f3432787764992140c955064e27f2065c1450502550c0fc814503ea0a04242860d0bfe005400d80cb0d4615fc06084c10699032e4aa81451d7e106c0fc81f5090a07dc1a784b3019611fc1bd40cb92fa264c0658928883707e40a281f512aa0a042428ebf0c1a17fcaa1847b0b6e1a8c20d837b283607dc0fa847f8cf203b4143447b92aa05141409543069e19e423d441b92fa106c4c9447b9d7e07e40fa84850c1a181c2ff81f7001a005414380ed01d6074c1b682db09824b5c20686a32d0a0b941bd897d08371d9c162437b83ea25ca1a7c14505020d3c0fc81f5090a18342ff8015003615fc36680e51bc603d21a7c67912a90d3607280f4854b1d9c4db428192aa05147e9835f1d7e266402e834113ce248c45f89fd1ae60eb414041458506242c0a289e712aa0a941c981f5069a0f5c4009613006d0d36162829d006d05164f389551ffa0c9c006801f1fa60d5c0a289c1069a04643b388ea869b07d44aa81f70cf20a1c808900d201e407430e86490cda21bc43692dd100a21dc6ab8fa301ce3f62193c9991fa50a9614182a5064e0edc2bf8a02864f0a0c4f342a59f3e279a13ec05d0e52178213cc79110fd) (ReplayFast.packedGroup 6 0x9ae13588d488fb0fc41f781b7283d114640e84a884d709ac486433d872a1142135c5210a1e11f419e826b13d20fac1f883ef0ece0e54a0f84510bca37e4704817b0a16367225fc38f068a11461f883ef07f20da4a0f426b874e055c0a8826b07b616d400a893c84d7055c25f83eb07de4a84135893d127616d494f809f08a21872135c15127f617ac13589f48c3b173c70684728bd701c44fa83eb07da43b4285910088fb143c2f5890d0c3a11f425fd4150ec24a744a3447d8c3a143c2f583ed07e214cc3bd88570bea0fb449b8761097e289c23e8dfe8c631a4c23b461d8a1e0fb41f885330ef6215c2e7461b838e502a2fac7670b9d17ae0db84be8bd3035c091c123276d16562cd8204838f036c0e3450f804227fa1eed28726150cf6010850f07ba17d449089430c36008430e8a390bd2163c2ca833d13be350430686930ec62654af98a20867b137ca3b83eb07e20eacb5893410bd620ac27b8111067a07341bb837f015e4c646e945eb8a4217aa2f4c02107d60fc41f78d37132a1a4c6a089df0756363c0e98111013e13dc2f484768c3b0084950880d14420eac3b188fb13bd186e29084df00420fac2c490f08beb0f742fa84df0a4217922fac3f107de1d84a0f45eb8c36179601085891c1100561e0801527f9167e3b283d488a3008425b894287bb143c502893326221a944b886fd07e20fb41f7853110761df474884b080430084ac284510bd6167c52b891d0bea3b6c1e183dc8b3f114450285e50c3a167c01043dd8e420f722f2c5e50abe158c2fac5eb08a2561452b8ea3123917ae2f595850042114452b93030d4a06d430e83f107da0fbc28245eb88a217d450281b50bd600822fac5630bc9167e98185f51db5114601085e50c62167c0da84510ac612fc0a88621126511462cf83bd0c6217940da847b0f6226cc30d882b101e187401083eb07e20fb42b18451097e13dc03d8151022223541ae81a68b3f18c42f286410c92158c33481d70b3e12f4b8f46699e8e23e2324c0212542190631880210bca190448985630b62505433446418c6200842f283eb07e219040db86491026205c41a882f0cee16c49fe81110ac613da33bc0210bca0fc41f688f90ac63e8431046498c3a00841f583ef08e211cc349809f294623fcaf988f88c83187401083eb07de186c409847108e61a24349809f294623fc1d2942f2be10b3e14682ce8c635614318891d2b0a0084a0a893f036e16c49fe81112946027c30e85e507d60fc41f78829104e20bc40c84f708e6157c3248a328c631874010958507da0fbc0da847b103e12ac25480cf0d4a1aac4da83bf257e531230ec4b30c3a19043184669804217941f583f10cd119062ef85bf0bc2157c01085e507d60fc4b8f86410b3e19a69fe811109ee20ac30d81b71265167e47c88bb036e167a320c5e507d60fc41f781b5105220bc27b811b11a918c6ac289f88c3b12cc2f0855f0c3917ae76d86fd0bd518762d885af0c3a12cc01085e52b0a0fac1f883ef105220bc27b863102a21884320891d11f25c7c0ab88ba8c8317941f883eb07de20a441784f702365c7c46a46318bca561425f891d2e3e046c473461d836a12d448945f58d4a1bf42fa461b87e20fbc41245f587e20fb41f784a92b4214c22f5c3f107da186a2f2c4c30bc2160c4fa459f82ae12fa010c02113d114e6aaf850d894656c2282c539104d117e22f8060897f0fc41f6859e88fb502ca458978838f035c0918dbe80c716ec0314065828e008c2038516804354a401080650a0a071c23e85af097e560c9de8a570c62251a23ec47d147e244c2de94bf0be9071e23e85bf0a1a28fc4898e4f297e071c2f28a2c8a1b16fc2d784bf26764ef41c1855f0c822492282c4c3004214142d795830c3a1954286866909be17aa334c61d098614142d7958300421434a98893c8c3b3d1c282c4c3004211f44898505127616fc1c185f58bea28b21c1c58307051416010847d0a0a244a286c61d0a0b06dc1f883ef104a14343d193e280cb11f446f84bf0b5e008445d81b507e20fbcaa0806511e6230441287f90f461ec4b64958f2b61008623e83f10382008446f8dbf101a04441d588cf29da157c2c188e52e1e1d8c2824021804219562af94ec838f15ac5194021aa6216c4261958308fa00843278a33038e24ea327c5b1098603046df958d1ca91936406860d07562762324c4bd0bc1191e2948d068c831794526450d8ec60e541f783f1036e1fec4538741076e1fe43d888030be2179c4d981410a1a4e7437546318ad6071a30ac781146918361f583f12a5e1ba49954607a6ca1554387936888fb53b42af847d0afa185452b8607128e071c30646078c2a11f43038925004316c401046278e7a13d2303c58308fa1854303461d923a071c45d46158b0e185230bc4b521fd1856aa1857d0abe160c30a8a4311ce179448e46158b06550c2af83f107da18542f589710dfa185c45d81b50c3711eca3e4617921a17944fa45eb91f217ac4604615838e2352308d2ab105514164799543117511f62c1857d0ec611941f583ed221611f487e41c78a0a071cb76460d8b0e23ca23ec47d0815181e526855f0b0e179447945ff87260d149ec8d5a8beb15c42f245eb927a17961f583f10bb3046c6a993e28b3f11ec41b85328b1b4c2c349857f914a206423b45779aa6))) (q (ReplayFast.packedGroup 6 0x82caa4433d867a018223dc08d01e50fc604681ac87df215419940018a1e11ec00083f107de56ac27ac85507d911ee23d8a050ec2143a258d2b5084a01c42d2447b88f6143c4f4894b13f213d42b484b089eb000428783ef07e206d4412885309721732258d4e311a911ee3b3850e87d716141ac8da11db21bdc31e872f0e6a07d47a786790d5a1a6c69143758e1e1c24030433d89ae38c218bc5c302f207aa135ca5502810006287890d000209ac18b431b8ece0e5418d8dc4801f0f24007426b8962000419e826b1a6227d2135c37508ca09ac37083eb149a397c508876708f50fae23283eb07de4b046939575013e13ec28688a5103211dc34984f48a1b371469d897e89f70fc41f781b7104e1fec40c88a71b8a17aa135c3750abe13ec9608d27026a55d473d851b013e346c286876704d61a4c9ad897489f711941f58a4d13aa397c508876721fa51dc97f935a896315b4000447b88f618e4204447b87d643f21bac37509620dd423d856d09f6159c52145138d5a07d227dc767072a157c1f883ef1b8624f40db87f9104a200444e870d2d5a1d041a095d888f711ec2588dc30b820fac1f883ef1296284450589370b6e50940db89c7104a1c34374882b09f60444b2883da896315b4526447b8962397c52b856114990dd669381d12aea0dd423d8a27141638d4286c567143111ee0e8838d026a157c1f883ef0ece11ec0db83b50a2620940a887ff2d0e06aa23dc4df17b6143219ec001067a11ea27ad2c103a255d427a892a8a1b28b449d850583a255d427ac36f06da02e4057853288f7159c23d44bf9b7e03042db80c7024a165223dc5730e8e239c2b68a4308f62f6c51944b194321584508433d867a1d841f883ef0962349c0e892c12aea39ec1b6838d013e1b84acf8741113a20940db80c10b1912c6000856d13e911f609994432ab609dc0b280810351006e00d95a30262049432443ed897217421bec6ab1d810cf600083178ae62352010c5c309a216d40dc81e524c23a6c0bc837d27a10056286874e8003005448680210a1e27e400088d50ec20fc41f7941f0b02382204ac3ad29dd006e0b1959f2b46006c1bb836d01b60f6cb2f8276800327e43b083eb07e20fbc23e8001283e173c1b2885524ba1d049508df91c12259c96f8de728e202546ce8317125d00063b084b10c1a137c1f883ef283e0fb40888001138e0eac1f5880d1bf251ec0e6400187e20fac3b085cf10aa20b427a83ef283e0da44d883ed0222137c00085ef067a0d245068dbf1bf251dc6f344b1897e12c450844bf8b6a1d8423e89f907e20fbca0f8365130e12c449b85c3097e282c06081c71d3512fe349965912fd12c61f883ef0ec2507c1b285cf10aa49743a08369136217c42f785e7097e4e7c375447b9a4e4b04aba809f0d9e263a228c4c101e50fb61f583f11a0a173a04ac5c307d60fb404983c1120602540f38263008e43c42a190ec8043243400a8a050042114494e8a1888a30fc41f683ef0b821c344a5956b182e25c44d486a5126e03540db948909610086010845114a2393c4a181b70b8200841f683ef2ad6305c4dc86a501aa11ec40f84b088a30fc41f683ef0ece187430d8451127e4e1c4b89311084a1a9425b8ecf0a0911461f683ef182e1a9425b84508c3718743b3861b1c9e24ec171836d1019186e519893f0c361934521463189b2059c09593f88aff1ac460b4015802a2432135c3eb07de15fcb1440158cd209ac00a8d2725820744aba836f06da02e40578533013e00841f583f107de18c451c8943132a06dc3498825102611da318c09f07e20fbc38881b70c3a209440985ea8a673a04324835183aa078a00ac26b0cd20d4400a8125026204441f583f107de27d427b882b106220d440c8533013e02fc320893b0c6224aa320c0bf015e027c010864903aa4fec38885eb0e2e28e2299c02113fe04cc092813102220fb4158815109fa19043b38761126e397c4a344fd8c9213f200ac02107e20fb433b8a47127a28b400a8903039a006c50883ad02a21d9c4c5853325464c2a00ac0b9015e00543884677804219dc51c89430ef602e40578717002a28823bdc02107d60fc4aad81cd13be0eb437489950ed313d49948d3a8e2f00841f583ef013e02e405780bf03aa26547898693137211dc3ec95708cef19dc1f883ed0e22556c0e683ad0e2e20dc2998151003624dc49787670c191c5e1f583f1105a497427a86e9139e271c4ba876726151c4604f80b9015e02fc2c681d51e264e1c4f783eb0d9e25fc4b7899b0ece2134a6584da8d9f0fac1f7869308ee2064452930b14821d9c513458d87d60fbc49b892b12761d9c2c6467787d60fc41f683ef27fa240c2c7809f017202bc05f8015125624ec34984771026206441a88a50a62290437e86cf128d00560ea801486a319a41a8826a8a1312dc2e64351836e00841f583f107de1424aad8bdd013e209440983510bd618744ca8631147117ae1f583ef12fe18c45054509836e1424a7185ea8a130084523850913bd19a613580210b6e2f6c95080c124de36fc06381250b2a19a44a18a4713be06dc2844669822217ac49b87670c8116560e9836d0c92078c74d81610b2a0752324c0db01ae008a320c3f1127a5c3c49745eb836e17ac30ec76708f917ae50889c70a130fac1f883ef0dd214222f2c1d5270d) (q (ReplayFast.packedGroup 6 0x136c5ad81b51a8a4fb46118d5b104a1a3c36981130fd924fe50b8ce68ea311642e185210b9a214c45592ab1c9e288426885790ea22d6c26f85cd10aa20543d284591c8628944bf86f71a8e308c04f81110a360feca888689127d1d461dd86ab0ea212a437e952a944b390c0da85cd10aa49743d28c232e423514a0f81130da6187c3f64a219c9e25d62e688550f4a214c45589750ec2136a50fc11b194528665588e4f15be285e1dd86ab0ec24bda508c17903cd283e1c88efc8247170c26880211af2036c0748122941b032c07a40218b6a170c01080b91d3528163188a0509b622cc40d913d0b95281663f8c6b0ade01ba318c5c30c62281405c80af0c9205e40f24a058b8618c450284fd02f2192446a4a0b8d1e2072504cad7156229fc3c38ade940b0eac09e81cc91ab49841bc88d51d35280e9c186f500c127fe1cd935e93fb0e541fc49dd90aa215e92e8856932b55844ee425384a646bc8c5824f1ee5094e1298265132927e686690b9049e3cc242bd4f910ad27769c589dc93ef4b7c68782b893eb09a4127919e93df1ab403049eb8476542c32e86c493d3152415b49e790ca13ca2f1c27b0bc60ada4b2d0b912ca43324f1c58f26fd277e1bf810f0a9109bea3b826e93bb3bdc18b49d9a6960a224eac2930139266e033806b29e513ce10782868837106c4cd424b89e645348bc824b23a5273e9568bf916323abcb5992ac808b011415e49cda23242e412890cc8c771ccc31d8734938f1ec492c89c58f4a497442987769383082c71c928093734ac49a28558936f1d845c049b58d9600d435d49a98ec22e7a20dcc69083631d2474d16311d1269e3b08a9893372ad45568ee3157526662b68ab48c7718ec1ba4995849a3d4a4c9c2bd0c6e0ada0a5c4d1029502d601180b50139263e7a095d293171164426929508e126063b08ce092ff1d84654497d8ec233124bcc44d08823dda23fc35708fd19ee22c80d50cf51e361d0878c92ef0354b31497599ce2d6c6808ade92df57441f7496d91823d3a3c6c8af0f1a22ca4afc917254e34024aeccbf07fa32f24adc6cb0d9219bc0df4955881218fa3dfc6f50cea1cd231cc3570f7d1026204863913c5236637c88d892a30edc5db49478dc2213a255c459096e12aa4a1c0d52cc9120e9528482926b0edc49a49418a3624fe96f82ba927b15e426885c10e1a3f3449dcec524ee154a49bc42b221524d616a859e9267155c2a9816527d124c633786c11bf524bea3982ba925715b4567460782c6170c303492990aa217c3c0887e924b0e541ea49238f6249643ff887e92432f3c5d5841b150d247602088a09227244c48e842b1b75247688184451e59244e87690f308723caa488c2eb1c81243e06a965a86070c0cab2409b8d06026c231490d84164942141c3c90d321a7c14148ff91fe359a485c5912895242625b966491ff543473d48f986ea1572479c3b71dc10cc639583310e6523c6ac9894d1cb647ea475c3b7077631c2473c5490139239646e8ad48433086415d48e38df619bc39548df89ae155a46ec345193d13be2778e8c91b31014ae048d58b26027245dc4d70dbd1b6e00c84d9295d0316062820d05750b160b288ba816b02d436d414b875a164426c82c507b603140a548d39156341c92c92491b8a58a4368861f0005233e66d952f194123362b783f8918b1ba45e148c189a216cc44648bf8ec22f0245dc15f004522e63b08a868f0f0ee406a8786916f12dc037489b87761e1a44cc013000e052a445c1f50d622462444caed0ade33ea33bc67705b511e62b683fd0b9a383423c433587260cd23ccc1f52e2d1b6e0628022800b1e6400244dd8db6043426e4881a6a2404a35cc6b90d6a0f1c33c8daf0eb21c1c0df408584660214b0b408b8cf20d7c045487f872a0b54af445138a261b1243cc1bf0d8900b630f802c8c2b215442f82d50c2921de1cc81c888e70ff42394873875a58fa016c02d27651dce3b9881c90df19d4362486d8ba24a9498548578f4a4952424c6a12835211e30f86eb1112203a422c6d1105f1c14425880e904f1d8c66b402d90f2209a000c00100591e3e000878e905300046ca4005800200123bac0010ee9000e0008002904f0004422481d8002212240bc0012745203e00088468ed700043b5477380021dca381c0010e0520163b186688ff70ecc63b47f5985a136c63247e58d9619bc6fd418b83163a2a3ecc6e92c3903261e281bb0d420ea41488d8b288e37ac73980c9030e39b47c8427f84fe1b323e5d47b25fe225a3e4c3b719ad1f16354874b0ca212a23e0c6a526211efe33c92ea8f771d9c66047b98ec21d9c6754797a72e356a3c9cb4d1ab6326a3c8d561047201cc9fd478b8d264c2ca598d608f0f1aac25b94d68f0b1c2c52c447f8cf211fc399477b8d2606ca38bc1450d991c4625b86cf88b24c3c06a86ab25991a6e1ac8e888cef042c3324669876e0e4426d82e9249d00de4c3803725e9199603981708c9b061c1704641896e18f6355898c8c3b4c2c95283328c373544306d2a7066517c61748e408bdf57d4b0f45eb8dc21cc202bc21d2962015a2f3c7a3113a39dc6a24015915600522cac3a90522082c9408d0d1b11163613b963c8a8716cc1398407228512c633284b08a67135c030450f819e568a10dc21b1d0914363d18853113a351c78385d089f7) (ReplayFast.packedGroup 6 0x273e4e786cc92070e9c05f84852c9e240a689c76100a901de1dd807698db15cc97a405580aa31cc002805518da34464a58ccc98db0eec5eac6ab09724bda02ac4b700a9273e27489b493334d1c0e6493fa6162e4a490d2ab1485154e95581b708b212a42098553098a209220dc48b0d8d015600289212dd224fc92e841b2616266404995f32686445c075956100aa2f524ccc57314f125ae1d1835310ad24fe4a58c7b0ba2215492e885324b20ef43d095b50dfa054420d855f1332242c9858a41165634dc612441b9296447c2bc94cd083524860028921129625ac49f899501264d0c88b80eb2ac20154b8549958ae62a1a490c0051a2253342e988531156252c4ca9415223e15e426d8920932b252c1fb8c6d0782024c9a19117223e0f944ca80eb0af21ca443489ce98db31b45434d118f12174a687c69f1bb5341614592df09dd1be637c81432a9d321e5958d5118490b2686690b90592446a4ccc573133131b65828eaf17552e565a88d5118952ab61fe8aea94b74c3c5824a57972635445824a5595764c3c5434a519d22290a40ec349068a4f8c939817b2b2a2f0c5d2881d16f10bbe0bd82ee949b19e401b40b58a9202d2523c7652db1167e1db859e8b1b002c2c6431183360c4202ec63700b923de1a288f6948712dca75488b8c02222a47dc56511f528060348a0087e71d941f94951876a2542520c3a11dad20a630f8828947f1d9cb8c4a33872640f250dc3b51a8506560ca8a1a8f2b0e843ca49878ec2261a2fec7670bf9289e1d98c72944b0ecc1da8b9a94130ecc1db83b5173d001625c8004933f0ecc1db8c8a8c7b0e4c1fc4037872a00da07fcd331001028625b8cbc800b00143b38c71000a1d9c00280ff014218f445f48c98ec2339a31ec9810e223312050c0ff014217043868bad261e19ec92c88530b9a15bc49e8cda82b7354462a40a194fe2b5c050871115bd02862e08a7f0e1a19ea002c0ff0a42289c31e8a25000a02840ad83b50ba2215442f925d0f02050463d898d2db2192c464899f18da26b6b148edf108b1a2c347884491935b644c6864b0ba2215492e8521295623244d68c872c523b7c33e86e70da220a4a6a48c9adb2263432583b50ba2214c92c81db02a6217c3c0814110aa49740db8521072a58a476f868b0d1e1b44382888f05fa205c0f887f682b72e6c5cf83b7072a1744436885510be2e0c92e8781017e58a40a0859f0d122e541a48ed516e1028655d8a79076e2634b3285d110a6215492c925d03b6016c4694005800a02841da85d110a6215442f92590f4a1e040ed8a2f165502865cd8b9f15ea0edc4368fd10ba22e0c5ca885510be1e045044005957629e41da8ab31192298c2e8966510a6215442f92590f4a1e040ed924b2d9228d407e805b02b600bc0508004940b4fb436889439a8e351405280a10d161a3c3b9463d940a18f44a14a0987521d4451a4943940a282451380ff128628ca51cc271057528ce5e482bf17260ecc1ca85d126120bac5154a2f8726492c0bd95e888031f1c67043ff88020ffc3b94a09944e03fc5048943150219045434a09944e03fc5044a27944a289c1da8a2f0ba2215442f925d0f022abc1ca96290e825ab434486e1069231cc43687eb8fd630944278be6945f289c4a18a24944f03fc5d780ff172e289407f83b3144e174442f87810da628ac516c32b170d28ae1ca885510be49743c096290e82050434486e11742213c5ba4a2787660e5415f8a7705c60ccc1bb893d2612215454182eb24ba54bc53a874114f60d5c74142bf87660afa512ca0518e128862e88a19997a285e42a925d14174c2c6204a0581fe1744429925912ed269657d8d5b174525de9878bac92d70ee44bb4123adee2d1a07fc1230ece048c07f8e4f18e625ac4d285d110a6217c455878109b60cac62e49a587661744429885510be22ac3c084db0da6050460a8cb10c62082cb098b6292d718f457242bf85d23c2207fc12301fe18c47279707057e2abc3f5967110051fae0a08c68857f18c4320833311ca217c3c0892481ff148472780ff057e25d4199885524ba1fac59b8a4116351fae199885524ba1e9442992ab115611646a8924b27c630c44b58113131a5b64ad587c52c521a9c36b87eb141520762bc8638857f0ecc1ca864126120ba462540ff9c9e148415f80ff16560ccc42a925d0f4a214c22c8521036a492c9f18d5b134903fe53188c9157606d422c898d2db20ccc35386a910a6215441287a524ba1b5c92596291dbe03fc34784eb10390afe15f83b308b21904199885310aa217c92e87810da605045028b19168a58a476f8689128d28160a0925d0f4a14840da924b27c6269608996291dbe20943478d70862b0ea442b42bf876619041998a7310aa217c1ca87a524ba1e04984924b2d9258a476f83d505d6044404f86890dc20c5454c82bf159125d654d8d7714c51d461a088568da70bac6cf432b87660ba4a7b41239c9e25f41958e4f14321b4c09191168da72814662432b94320cac3a886d3197924fe1dd8ecc8da7148472786d309be1fb43b08b5b14463152369c93f0ade25d2195c52118fa26945968459036a393c642876106660cac429885511564aac41287a524ba1f1461193ed1a8a044c369861f0d1620763f5881c8ea3286465e85730ea11fb622c833310a6215445587a524ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15a403b4d95abe60f944c58569223e1ca44e784b310da2c7a4c5c61d16491fd65ad8b57103a2bea177c7f505de24fe57c881d877a3c823facb0116d61c4459947ed800a24fc3f687f51dd621543d28cc51b3257cc6ca47f599d657cc40e47ed800a24fc3f68eeb10a6215445587a51ab635443fa896b89b631c23facd992be630ca3f6c005127e1fb4af9833310a6215445587a51aa21fd23f6cc8112be1fb249fc98b19ae3bac42a8c7b0f4a49741478d5b127e2f044b58baa9317262c775885310aa49643d289c91ab635445d08b8712d62eb24c5c57300ee31da40ecd7718c90bbe59b8b05051f0ee47904005800a0a3c566426b8ffe179ca7b400584d61d9c002828f13162074135c0052aee00141478daf003a3704666828f04d636bc1ca82ef0a42375ca558cc70ade245c97a89b1130e215435386a924ba27b4621970310531b4441494d49baf0e546e88dbb87aa200c40d8dba9ba30d1464b4dc1876e0ed45e44dbb8ae617d2135c005003a00141778daf051e0a4405f83ad057a1a246c38d7304d60d2464b928117f9361e1da8bae903b55dc4c042ef903a1d9c002881d2aee0a3c4c5898083070e4c1da81830b9e0fe41779594903b0014abb828f131620746668cbd072a2d241db83c501be520c0b481671fa2361c6dc857317d536e61db885510be1e943c0924b146a0f5c0c48c431cee261a6c3c2910196540c9408c96903b0014abb828f199a0a3c6d783951692361c1db8beb13621bf440e4daf851e262c65e481d876e215442f87a50f02492c51a81891039361e0c18bae9ab335646dd498b8972262a6bec76115c9262e002828f131655dc666498b8ec200141df92af000a0a3c5668bf50ba2234e42a87a5117b325c6ad8b4891732bf46ad8ba490ff1d846b8421184220a2a147c28f0b86183c0024845988a4f8c58f43ef9b5e0fba147c005051e21fc45c8a7f108a1d94abb8a86908b0014abb828f10fe22e45438a7f0a4212dc1ca88bd148e26342e8864b10aa49743a088450e8522e643f828f11a6252c45c48d3800a0a3c43f94f514ee1a4c98588a51032168c52e80a91ac121fe002957710fe0a3c469898b1ae31d9c56f498b800a0efc9578a7329ea2aac0548d510f52206455586931ac1234e3b0887f93160a3c00288d315be12dc2e8886d10aa217c555925d0f0258a4b56868906823844539887f1a062b22469c28f096e14842e883bd25ee598c42992592b6a016c565885524ba234c429498b851e00141df92af131625be5398d7712de2aaa4c5c005131628be30e8a9e93170efc1488d8692af1d9c5b748958ec21d9c62a47d58d6654b2244c86d18950a3e0029577051e35f43b3897c851f0a3c1994237846e0b7a1b2c29109090a3e1b2828f145e001425b848910da2e1a244c85524ba0eb405f848925111cfeb3b8b8686cb0ccc6be828f145e001442a925d26162e241d680bf25121a243a1873f06ca0e6c5d194ab177612dc42a881510a611644ab898a8e0b04fc09686e781b20374011428f945e35f400286e7066655dc42a925d051e4c2cb148d7118950a3e42992592492054c1da885f0f0205040ee8855115606dc16185212abe341c325845901a21a9c41286d70e0a223c44a82fd24ba0e54985828f0fa91b9e19995770a42214c42a88ab24ba331450589e52abe341c708864b0d121d0c39f839b0da2325438294ab109632fc37386a7101d36769858c549ae31a247084a579d821a246eb4a2f945e35f452b48bf8ece22fa52bc76714ae00125b7c76116b5295eabb897c945f00146be8d71145e36e4199957710a6215442f88ab0f4a49743c08a571bbe1bf45b7930b15e52dbe9f18d511b3a28d45c683490af218e45b74db9971235dc57d4a2f8666214c42a885f24b21e9492e87811b0249245178d749b0321543d2812283070e4c6dc8d812bd21e8c0c18ec89ae300146be95771ae20ccc6ddc85510be36ec3c08951124a0d245154dbb8f4a2bec75489a49ae30ccc6acc29110a6215442f92590f4a49743c08dbb12a249240a08a2f167235c41bb83950e825ab43708341069235645864dbb852233145a38eb106da57426dcd24b072636040c495e89b5f1e945ad8d5b2ba20ea46544dad87222bca0adc15b16b535f600283bf255e35f26cfc4b71ca1357642a96931ab92e5642a87a517290bee3ba82fb099d36766ad8d511709361e7588853066514361d0850c9afb00146be876112962d443b08d869b2b356c6a88c3e9b0f2fd44a58d871b1312dc6934d8790aa1e946bfcd5b193d35f60028d5f29ea35ee1998d7990aa49746bad30b163d35c67588b509abf25bc6bb8bf50666357642a87a51ab630ca4b7c3a512dd355e07a80f700760332193c0d5064d350e067889a9a2715b40374a8394ba29ecaab8a8280ab59dc5944005800a252c02a8d1318f534466968d5080ab01546898d11000934d69578379299a240a156cd5101520ab2186c39f0d26354405487a30f524cd43fb87d706190156002894b1a26015469a8d43117257cca0a8aab144629ca6a1cd35000a344ca668d429aab15cc7214d4d874e50549a18bab1702591c6a4c2e72c59350e4a58d41976e327ca0a84bb0ae6390c5a84d399a02308ca728bce9a6b00144a58d1315aa12dc987925910a6349a481d343120534b625b97229a4f15cc2e64d218cf2) (ReplayFast.packedGroup 6 0x83c178866526221a944df873f1dd6214c9558a508e7f1fec1ca83d7188e0ba463b46658fd615a4775885324b25bb439f420f800a0154107819d012e015400282f10d7219943c485690b9e214c92c96ed172d19961d986d30cca15a41478a2b0b9d199635c87888c7f0afc5c7419d875a02fc0ce420f841e001431f898b0ad235e42e7463f841e025c02a80050c7e199477588550f4a492c42f87811ab635443c989bf190d1e4e08886d303ee30cc7688bd88ccb18fc77588550f4a35440c18b868c7f0ccc42a87a51aa2311a2d2c3c90e6e0a4473680df0b4a199416d44cb8d620182237c4cb0951083e0028055012e083c3c9421783ee1bd434f8675042d083e04b85690b9e215492e80551b8a1b8423781f70cea215492e96290d121ae41078217842e18fca699681001d083e42f8781041e2cac59c83b30281083e42f878110aa1e94b098d5b041e31a43698bf088df025c2b485cf10aa49746e286e110be1e0402a86b910a64964b76893f24ba58a4344884f08de2bd43698af088df4974b1487a52c265b2496f846e927f15a42e788550f4a23723c9c6b90f1207dc34f833310aa217c3d2925d0f0231dc3698dc50dc21e4c4278bfe8d731ae475949258832105c4a14097924a025c0028cc10ad2285c2e74925924a025c49f8977096e28824bbd29d00a924fe04b8005127e15a42e78d5d1af524fe19987e79aba2d323e0c8530a074aac3e08a42833b4e1ca05822b0156073204bc19d124a01543f385c503761cdc0fb93110cea1bd434f82171a1e18fc36694d3012e140c20447e780aa001449f82a58e6e0f1c7368291075220e4a8480d9054a032c3f38e0e927f24fc66049259c3201523c4cc7709122eca0cec055000a1e240ce8cc1124a24fc1d680bf25121a2414885690b9e215492e885324b220e406787432b860e6c5d1493f8ad2173c49bc85324b225dc6384925817e0eb49c3965904562662483c6b503dd06760ce85690b9e240e42a87a5192a356c5a348dd95f2356c5d04789ac7201520cec60d033912263c4833285630354b30419d96ae356c65240558562067402a800511ba12dc24448dd91ba240c1d680bf19ae3c845db88f7a62634dc0e6858f0256192429548dd9206237447b490387625c1c4a8829101be02fc1b182db06ca09c407748f791ee15a44fe48f79972596447b8cfa908b0d2443047f597260cac5cf42b1833a015400282b119ae2e5477542b18562335c2b48b510726173c42a83a90fea5744b8347f58b9e217c3c0885507aa0d2443e42b1856215a42e787c990aa1e946bf8b5085631f241584595960a356c5d544cb8832105c2658942856332e47e88b6a833b01543fa856917d6215492e8595033a2114985856917d6214c41a83b725ea20745c38d31188a131c3208c2501be3c4c0a884590562507c2538d6c908b15a45f5885524ba20749858beb10be1e0442a87a5076e4bd43528845163e2e1c37b8a3524960d040888641190e009c407c37f06e20ce23b8c771101d1fd62ca80050fd718746234595833a015400285950ad22fac42f878110aa49741db87f50c820a741ca8dc50e860fe43708689069238443f547f58ad22fac42f878112060d243fa49038ad22fac42a83b710fb49741ca8dc50e860fe43708689068221f46818b0c8b2b190417883b70b2a240c1a489248b2b1fd41a48c7717fe16545a649038be62ffa3fac3b712490bc6401881b0665067602a80050fea15a45f5885f0f0223cc0ce8beb10aa49749858c32833b015400287f50ad22fac42f878111e63a9c38086ff033a2fac42a925d076e3a9c37e8005072a261c3a083f90d161a3c370834105e21f8626f85c70b121cba178c6eb110a1dacb2c89d0833b0a742b48beb10be1e0447983b710363a9c38086ff072a17f44c383f90d161a3c1a4819d0ed61f8432082f0833b07c40f9819d120d1fd625b8a470ba22634325885510be49743c088f313ae26b2295c1e5040e03ba1f7c4b707ed0da67ed80f686c7037c089d5151e25017e26d8b2a80ab001402a805f0b46044c2b485cf10aa49741b1860f0b1e34dc50543638b460d8c6ce85a3103a2eb21b1c5a31c221a243a183631e422eb2089c5a31981017e02a800500be044c2b485cf05df214c455896b1989044e089861d18a1044e6758c8107765964b5d842325e9017e00283a7299a4abca0a934306f20ec44819647215a017c7908b75170e07fc5d0405fa99a4abc1bc890307620f942b98cd70b9e447c97a88550e521a9440a91270d961b14259868909d2107449b951080ab0014177805f00aa2d6c5ab87f50ad2173c429885524ba5bf495588ab01be0f1495c86a508b212dc3a7874b09520da4295882480ab00141df805501be57cc9fd94c507ca262ca11822b06e215a406682db223e28040774055a9ea044c2b4893f00a9044ea7a898a80bf357c02f81131b023baa089c61b18a1017e6ac80df078a06ec14892b907de1a9402f8eeb0ad2214c42a92f511564aac3d283630e96356c93987010226365492e87a5138628146998459083212a202fca150a1a116425b833311564aac3e284a9095a21543a5805f0f4a49745028113184535666ac8daf1dd6214c42a92590f4a5a8c4e4815a9b5f35dc6284d59998235647754d959b160ea43f6cdeb030d0bbe00287ed05de36545ad8b57165a)) (q (ReplayFast.packedGroup 6 0x2b6c26381b51a3a35420d9c6930fae06cc3b18a728317042c261818b15622a6c55d8a090d261d8c7728d211515062e085818b15422aac45c8a7683170e7c349828d031629fc56f81b707720a6c5348d5101520ab418687a3266a0b9c55f925911561b8454795b10cf20d5c16592b2853716c4a638adb08b212d451e418b8d261f5c3b194ed14aa160c55684590f6212d42a6410b8986550c4428971262255049c3940b29da1bf42a286a50b5a054406780d70abe042c56b8aa315662b8c57083b305d2131c9a78535107a1f72085d3110d5a502c14d938712e215141e485bd263206ec39b81f70e421c64b1d822b07be042c20580cd0716062cb3e83ae910b2b345579543110a550c54f86930366299a442caa1110a29fa469c2e905d62a22442c88514d116563188594917b57fc26d48b98ec61f1a448cec10ea222ba442cf411aa121f6903923108863e32427d2d726d259ca423ce870fcd1feeb628a491ee91fae5348ad902422afa3f3c66126f60b7a235d1ed1f8a11ac8fb478f81fa1e3a3f0c3412d591f5e17483b31e091f263c096ac8f271c3452c476b85d60f5a2d2c5a505e201543b547738cea01823b5c76719791696284929d020b0bc43b38055020a32f2120c67506ae084c93a41058b4a36642d28509270e0f0c2e295f32632015400293432c7608ac082821d199215a49a185c50c1e0f0c98c8971048207dc1f286750e424c7480d8b1102322fca37fc3470155169628483c31a7e001402a8509199215a43758c9716922ebc0558e431c4a0d1c2598c7317fa1ad475e40ab8156356a178c6430a12015400286ff05e21694380c737079217140ce93872632502ca11822b1ba6026498845a5999232f46c38f21175d0bc602a86ff05e23bac429925910be1e04380885524ba1e942b486430a1232f45a496291b8a492c37081110b4a0d041a4833b17fa084c0fb45a58c86142402a80050c7a16941ec4701997a1bac9248bae8dff190c70c85088b4b289c73b85a51885190e28486ff0b8a190c3078055000a50546648569197a374451389fc8dff00140b7805519924194375c157175d190e02a80051992234c775441988322cf408e8b5c8833046408d8caa882f105c20c87728a130154666876100aa33342848055000a190c66485691dd63a9c42a86ff0e02497475386fd076e4bd41838055000a0e546e2962907f21b8430f867d068227b43b588850fc21baa321c0550c863bac42f878111e6325a321c00500aa0edc6568395068a36ea284c50900aa3332284c50900aa0014664881d197a50545d745098a121d9c2848055000a2d246648ccd072a3bac42a87a51ab64f8c92e8569076e0fcc75392f506921bfc380864310fa36e2321c9cb130e1d0433e88468bb72fac4c388550f4a39da284c5db0a1201543218d991979190e3218eeb10aa1e9402a88bc8cdb0a5c01146438a1201540028cf519ba1d84002805516be190c6ad8d991959190e3d288550ae6173a284c5090bb701543b08ccc8a130bc402a8eeb0a12214c42a92590f4a356c2ed8baf1dd6214c92c89c9051e33845fa8c8a8bb722e44e48cb08a132d8c40e8afc85e3001402a8cc8855f0d141c783d0831f496c1c883b32081015602a8767012d02ae08c818e812f025c15780ab000a4c4435686a50b8a0f2439b93872846118c284940b1a12033c2da96bb12420bc2284c097055e00144b880ab270e054437e86430cda15a42ed85088cdb2d5c5118c508c87085c05086430ad2240c2e6464396ae355465242f587421a4c14682ac81575054002897126221ab42e283c90e6e171caf98d4f28164e1c1f280d72696026c11580ab1a121c6c06685b9268607d4390871f043a146c31a83110d9a12cc4348973160e2f845eb85691c850abe0028097055e4a7466087890ad20bd43f186fd014217342edc853106a14da17ad29d0bb50abe0028097055e38640b78cc10f1215a482c879305861ad43f1905f0e421c6438e904f20a2418482d82670c86186417a88910cd91e4e04b82af1c32001466085db8ad212dc49b85cc855f001404b85db055d1e260ab8bac855f33042b482af0fc61bf435c80a10f261732157c569055d176e00285db0ad21e24b1c87e30dfa14243c9c8531aba20d457c81570a6f105429b4789896e15a42e6885310aa49643d288dd0ad24c3c6348e431655176eb1c87e71b110f8625b8e46855f1424429885524b21e944d289b307722cb46ad8c6a838b0eacadc85db1c7609dc32481d30b1e235204bc1c5012e50541f04097812e071415783e192fa0152157d4cd000a015410787610b464abc1d883e1135235345c9420f8ec2335a0e2c09700aa00140e2820f03ae01546cc87611a81071604b8055000a0714107c89516de1ee46a885691a59071602a80050ec20abc1078bf506a634fc1bb83b107c22e4c5828b9f0d2602a414693350dc207121f0c56902ae367a157cc6514462daa0e2c39d07460f8419c81fd022207143d487d7055d19963749622812f199404b95f3198919963b080548b2b0eb405f88f685e3214c2844097800a01543b080971a6a331204bc76119ae1d8404b8cc517ea083e2b484b70f92173204bc5690ec2025c45f8c8502ae0ee46cf40978ad214241d2885310aa49643d28097160a165469f835306ee34e204bd6b5136501560028055012e) (q (ReplayFast.packedGroup 6 0x2d8a0a7c32b1006206c40087a505d20ecc7a29475029e3d3c67849778fae0ecc5468a611652130455185f51b46215417587a517ca25dcb644aa38abe262c2b38c6494c30ecc5ea498b931604dc5304a8d872a0ecc1748a8389724c22530c98b02c6021c0d447d794c20eac40685a5151a169433487d715c929861d983951506296652c8b2914c22a4e3558c6c94b30ecc174866914b229ca545c35704265242541c395150616945458a8d954619045554a8b9e8a19a45724a83876613045418a8b17aa2aaa545c4c11506312c1d986ab14ad2a0e1d982e90656251440081110f4a5b2404f8a8307ea51d47728795260e1b843448aeb0abe3bc2541c2e9076629662b9930694af4bd4760874f031250b252ace772c5129461d4885710aa104251ec853082a59e251ac3590b0a1bdc4a9872f0e6a0c04ae74a2b8dee543a513c5b31481212626088489447130406186a11b6e0c2a510c3b51ba9272e0dd873707924c444b8940b13964e1a50bc0f701de13040664a158982030407a4405828a10120efc3b903bd284635a86ca941b1304060957e941709ac11895ed1ea101962d9806494030f041f1837106c50e9e1d3964693db1304b26421f843e57e4aa894a50d89240e48191490cd650aca5092d293af427caa88e6288bf0e6c374845f098e158ca9e445f8dd21d12010c1c70041101624a92ed080a117a4e0c97913812746005800702e9273e0838135075e0e2a4e5c0992c8125e64e5897910f9272e21d844708923dea4e1cf8d2d2210d47c049c19ef23e2a47bcb9111ee2ea24d9c75d0eb216642c7871b0a3126b605d8dc69353197c03049a584564d424ccc2bb057a08541bc829303aa079c0f1859901b6049c4ef498bab46510c32441fb83aa16442c781e703ca0ddc06d864903f6043a4bbc09f2afd25ce97f90f092870d0c701493fadf203340a38ec2926f0364ad3492185da0ba45f7490da1d600a43a490e6920746aca52914891ef07fc5bf44999a36554424c48f3811a06a2303c6072b4523761bb88b986fe0c0442e48ad88b255ba443c1ff1801063e0c7930e90430a444438a4489fb0a4441040b5817e192427e81610169221e1d68873017e07340f981250dcd221609881ce908f0a4494482b72bc203ba41ec0b101960b1404081ae90670d0c6d248219e260f1406f815d02c20d8c06581f2900b020401141f3811a03ba093c127026e008a0f8c1f103e61fda27cc1c3106613e2085c6ab02151f761d0839f14c11e16ab7889c864f0a3417483268c2f1fcc1a5447388b212d423943278d560c9a29ac66f037e011223bc6b50fc61c2c6fd43a388b212d46e543838b8628421b4c16714190c360da94c3098e3472085c0d5104104265698109021653d456695f3098653b41f287290d961a945578a7d08b212d4755410b82122b4c18685a3098653b4a6283e507464d0c2c1857d0e5211dc2a286cd2aa2042c5518ac10c2e2a42085c5452982130c443810b07062a0c1de83688707298454e8aa50a6a2a9a1b4c1b70f0a35443d187ad24b20e0c0ee8abd03fe033c1b4478594ca297c30bc1ff11590c3626194ed07ca1c843948edb139d062e9878aae82172aac5648a732aae2baa084cad30216042456594c10c2e29f43b194ff09860c340c5834114ce1c641d48857115e1ec4400955f200656c4a4386a50d962a34509826509463e5238cca8d06862af20c5c18b14cd1b7eb0796ac8c2f221c56a43df87be3434486410982122b322dec6750d3e1b32084c109159516b63748dfc8a9b0e8475a430d8ec6506c75e86890d4a185a084cad302160c34084418b8ec60e541db8a57046104262d694ff0986062c56a85bd0211062e2d694ff09862b54084854d155d04260c586c90d9a1ab433a81f500c252341bb836d06f2578c15c8045042a1bbc71881090b220ce439495048a9b062c1ca86890d3e1a640df81f50a9a52322d6c4c328363af434486a50b5a0edc3b19629113a22ac3a746179b9e58a22d6c4c3283616b456a85bd8d3e07dc53e45ad8986506c75e8aaf072a2b5434c869f0d121cdc2de818b03ea4dc40df854d86ee06dc22c930f0f6249743fc8745098a1b8436f43df9daa0a6c344834104610a6e10592811382349449c410b95a60a6c08542ad8d261d8c772429b85362b5cac2888715ca1d8c57185451b350a6ea6084c3110e0a6c5508a7f036e1a4c1ef8a691aa202a46bb87a90f5a4cd440c82ac87bf130c2d895830a8a2b6c20a861685370a6c1ef4545908e107229ad4c114ee06dc273c4c71a3a574a23bd68d25e21b321efc88715560c362618763096a445a14dc29b061a1d8c6bb8a6687072a547248a92861b130c4438a73036a354405487a90f5a206445486931aee34ec156c6e108b211dc4a783fb09ce3a7c2c192448537530426185b10d260a6c1db876326163b9444e82ed24b222ac1569583222e4b64694910a855b03746b280f714ea01a4801429b8d26130c44385e10b062ab425a90ef2d1a44420d9c3ab1b1e04ac13b81d283171ac43c2410b95a6042c0c58ad715462acc4028ae483172b4c08584c30316156c0d98ab115362aec53187631aed06ce0c584c30ab616fc1c1810b03662a845558aa514c20ecc1ca87632c060ff488b8a9d21fa34ccb6088012d0d06ce0c594ed0afa130c2ad85bf0706042c0d98ad914d2) (ReplayFast.packedGroup 6 0x393c380814f02090f7e058844f28120f7a321d34b0d8d0f7e1ef8cc48b2712dc22c84c70ac250742e54497896e11646c643df8ec2164c24b876507be3d3c321476592ee136c459881b0cbf5cb465f464389b622bc65f8cbd098e258231bc22712b22fea2c9c7d71981125e0fd8b46889f02c42278d99092e2b7c3b0849714d234c412a8ad70b8e18c447685952cee2a8224bc50904aa2d1a22bc72d28f25b5a227c0b1089e1d846cc8cc4889f02c42278d991595113e1788d99089e0eec549444f92be339c37b8573098216cc1d085cf10a6215442c92ab0f4a497452088111a8e308c3a18ceb013e044434484972b5e12e420a845707f6113c254866b1d3100b62e7885524ba4bd40da83a1130e1d046b5802c843715a42b08aea8163086c0588c68866b03046df800f007a03e210dc0b104360cd43b385928b530ebc4e54593a816033c24e8c970f820cca24ed3872816035c0ea808702ba0f242e2931904e6236a19ac767093a086c05883350b2616a42c98b45196232e405a84b7187e159cab945a989b61aac458877d0b5202d459e83a3168116a626d88b10efa22bc92e86ab0b5230dc1d18c3a8b534c2c64b45938036568c5a28d43167902d604a8d3710e604942c980b4866b02c410d81b5093a0cd42d482eb0c6e32c465c8bf908b20234aa489590a1a55bc9eb8cb50b0a4b7c3e74637876619043558cad0ace4bd22d4c39307660f5cb6f87ff096e22ac26d8cb0866b02c40b195a301b60ecc2c089b9066a0bac4ac8bf90c822fca24ec767043612fc058849d167115be5308b0a893b02c410d82cf0982127417482eb17ae13fe046954914c2585cabf867909eb4d2c20d449d87660cd625c96de859f1304061957f1445086e058821b066a1d9c002864315822b1498886a5096e1164167849d14c90b3e1d9819d28162a7406782e9059d127628692ab07450cd60a7821a8483162439a421b816209043b3821b01620ecc19a849d168a2b2465c87ab0ad20e5461f82e9260d127633484db1166206c27a849d0f5630ca24ecb410ad217d219ac3b3066a2d145648021072a32d447288cc866b0cd433484db1166206c24e891709eb29943d58a9c893b2cfc3d58c38866b008459c421b8162086c120c50915921904560421b8ece02c410d824107260ecc19a8ac919723bac2b4885510b20fe43d2925d102207249258dc52c52027c08881850dc21a24ad783fb1dd10cd635584b91319086e058821b04830904564895f196909061c983b309b61aac52b878d1585086e2d984d1193e0ecc26d86ab25ea22bc2af854c842f030c35096c3061506263d2925d14a902c605881890436085c0fd8b2b0ece31dc7a7835904820c547a782410f4a0e4c0e4925d036a58a46398d770a1a119cab78c2a84832154b968c74842f086c12082170e02041453142178a12298c5598abb1a621d9410b85952cee2a6a120c1c1020a2aba10dc7d70009062605881890482086a093c3c90b8a049a120c7d704810a6e1d48a3484830d641c983df098225dc3b382410b9e21543d281c92496027c088957f01ea03e406b80db010e008c71b81d52a72043c1b692fc848331dc2b08c74831302c40c4821b84aa2caa0c4c0b10312053c10d4217842e15a42b78c8c84375c1c3b383930436173c990885f0f4a1e040e483d507ae0d0463d8c77130e29441548c24843715cc2b38ab6821b501c097810d2799085e55a8561156d06267278a8d0ece02c40da97070482173c10b85d10222086c0c48a2b15362aec55a826b09ca1e34412849d0e9d086e10b81112e0e0e4c1ea821b0ade28ac63a424190aa1e949258111145631d408d8aae843728ac3ca8ab4842f492c105c7a509e906be105830a816302c43b382170b8a0f240d78127a8164e1c98c80d7024e07540fb8359043506be0a782f1000a0ecc0fb870112e209044698a67072a0f5c400894502220bc498393090abe12cc0d78d330f2a2b820d7c1f712e2090400284b10dea171439b81bb270e5b741158675035e13fc46186370d9906be3df94410f79053e26081f70cea1a7436640b18ece053c19a83df035e0e540fd83b301622d8c25b930905d613ec58c40b187520d6442b880110aa4ba417580b105360ccc60a40b186b202c4234c55f0b9d06be0fd83a906b206bc234855f01622664344962908db2274455805e835f0d641d488571bd902c605880bb03aa06ac0d78081024d0f7e06183a90d42266219ac14f0cbe0cd41ef85a50b2a29ca1efc7ab16a10cd632f814f076607043f885a515ca0cd41758a9906ae082c33c83df053616a41bc8e39127202ec07381e30dee4c5219ac393066a3b9423693088fe3053c1d486a10982537414a87f10d76195c3664aa389b2192232fc14f1546165432f85a50c8229aa32fc3b30bd70e541d494dd052a1fc435286bb0e9e4bd4760865f0cae22bc2af834124ba17ac6e2489187260ea43f886a511221d3a551c393029e0ea426d86ab11212a361d486a129ba26b41bc8293070529862609654829f1d9c0a7497786b2368476c858524d6023469147d78b02262a0a7c7d7029e07ee937955b017202bc0fd414f8fae0e544bb814f14c22ca462e81b5066611642868855104a1e9492e924b1b8a13ac7a78c6094c329843208b2294c3136c320878d1e9e315a0a7c32b0cd2200c40d814f0666)))) (q (q (ReplayFast.packedGroup 6 0x1604472847d1e9e245c48442c9880200142c088e5110622fc0db847d1e9e2dbc464871109f64b4470b8459261e1a943d887a50ff20b242728c229107100424480050b0223945e0847d1e9e2bec3bbcbbb09c706d425b845909b60fdc457925d0ff2138c9f6440188021d9c2008963000a16044728f4f1222243c3bb84fb110622444bbc7c716c5258e002858111ca2f24200835912222bf433484db17160c54457491188fa0012200c0050b0223945dc89810801220e4888c0e8e231c44987939702b518f61d095972b2a173c95384568c0b0ea41ca885510be220c42b45eb8c7a0d0430241af860a06bc2f58cc10ece24e24afc4b91a4d24e61dc80d511c312e4b3148c18ada1732448d30f100f0e844e345eb8bd61d9c403897c90b327643654807a70615fc60b81450d5a018433a84c10d9917ae40385eb035e0c1442c8891118223343bbc55f11ca0e543e3930f1c821ec492c82e90f4a49744298b290eee3182448c8590abe239440385eb060a06bc1dc804b1122238451581111272251417487c72dc924e61ca8a5890b317ac0d7890f0609201e42c94ab0bd606bc182880708fa238648787c71c820ba44704859a9562332403d38307721c342bf88e5182e157c35680610cea389c1a089fc8bd70c140d78939100e160446088e50bd623343e3930f18aa2d6c3d89259073e2712403c80710b215cc1584939860a201ca5585eb0ada0ac242cc7c715bd201e472855f056117ae3e38ce6835f012c0d787671759085e1bc836d29b906be182804b042e2ef40d783b3072a2a0a10bc04b060a085c37b8579100e04344af8a2b022224f42d994ab118221642f5893907ea26524afc3a90d425374061854909823a844cd80f892730cac3fa8af3148222ba2f5c3b30b9e214c42a885f11561e943c0924b0fea17ac5824859a956230453f8afb0ae621623f9c56d1719085e0258305175a095426087f30abe239448b82171211245e3ff88ab122e136c5e749178ffe22ac26d87ff24b21e5452d490986561fd4579878d17191fce5d6825509820ecc3f985cf10a6217c4558781042e1fd23f9c4c1270615fc0a2941b042e59743f948e5a7061c342bf8c170d5a280c03086750e55233626082168feb136c3fa41af85d60ba45be81af171d22461d494dd018613044484859898221641d494dd0186224614980f529c203e242ccb8909820e842e784b910aa1e9492e87431cee432a3f9d3071b4636b234dcdab24911a3606a890887cf0bc456d430598d2056618294e3060a012c1f381590fe631c450488cd0d1a2f7434d83591656294463b469b8b021a6c63d8c7511222414268885918e51a6e5ee8b3102763b646d088c10d360854206468d97ba2cac2b6868c90b3345428647f380960c141f38159172e31c45ee83eb0f1e31d45958c770ac21a32302c3a913ba17d20acc30511a62334182804b10b231c44728c75076a06dc0ac8c2d18620d2e2b0860482b30c140bb8c77002f0ed41ca81b70ac25cb49aa89fd2b2a214c42a82ed02b249741a58dc52c521fcc37182a1002d239663a8c250a4205dc63d805b8ada016a348c6791d31016e1da83950bea596caca89871d4e4bd442a805b0d22497400186e31b89236e252882491a73b642c28da11a4618e44ac808d27a656f2466c04b172d21661f58b9718e21e3c42c8c7490e71a24a0d4859872a31dc2b0972d26aa21543d2925d184a58a49858e7718e65094595478f86b215fc3c78c1710531ab45014605898e596c30292f490471604abc4479897611e23c7c581104511f62c0847c8ea3115c0ee468d87520ed42e7863d0ea2215222bc05b0f1e49ca182cc69299a0c141f3c76718e10c16557804b060a2e5c638818316550c162b982f10f562e5c698830518e2173c42a925d076a3c8463d8c751342309475392f52c52371432583df8d1a20a2182c2f1172e39a43d58c710ae60ed47908c770e1a0b8c2bf8c1713fa1ab41a08a0308ad02c652088548097012c0588d9918d102c602580b118e104b69c3815d0b8a0f2498c940b0e6e06eca0a930d06ba0f9c117809b0b724b92025c12d00960c14a0580cf0b8a0f7c94e83e72c721a9419a810514ca2a7456086930152290c9a48d60866b17144b883e509820f9c358930d0e3e1c5a182c0b107be0c140a7804a860b2afc02a8ca0838f130419a404b809604b6a7188588127350cad1404b87be012c04995f32686087c1f287010f7a1e44173812d098214243e0412da63a432c39485c92199024e02595f300960f7c9a180931936327c26d88b310363bac55e4093800a13041e083e3071a170c04981e72632035c0b3817904e603e402084950d1204b461f8bf905ce4362096d64909b5012e1ef80b1157e32a4284804b12fe0eec35592f50ad232943d58b3b09b6257c4578a271945012e1ef80b112fe0f7c0588abf0a12012c65440b7838e04b40f192c901e1012e55f84db009622cc652881b1dd5012e1dd84db0d5622bc3d2925d186a130455f935f1c7e1d0c370868900962cec9ef970125ea308c651809f0abe0444778404b901a36fc4b18021016e0db4025838280670c14019485987be02c464a47f1882a48723e7c89328564b4a018c2850062590a3e0c76115911ef63b08bf88ecb1d845a247018ec230fa227c71d2bc616221efc3df024e0f7c0588e191596) (q (ReplayFast.packedGroup 6 0x1bdc2af85cf2d52215408887a5153e59dc4cc40cd860e0a3c07087d50cf2009c37b833f004a34c400289bf078a508c33b82f7019a0b6c17080730d4a1abc0b8812f06763b44138806101e6578c25986fd1455038601280271a620c1c1478bf5137e1bdc1e2894706fe0dc44ec833902222a0a02ec5b309aa04bc086832d0a390096183828f004e16cc2328bf5137e1bdc1e281bb004a0d041ab80df1a6205a4260814300ba113ca0381eb0cda16642ce82370922146407088d906464ed41c395e30e3e387c365848f05a603cc7ed84b907e5124639087290d9a1bc40a2444f83760f1437b835701be05a40a184c100ba34c4a8a94232cfe081c50b40e18b665704b9384d309210096183828f004e1bdc012833f01c2037c2a28079889e501c37c8083046601e2227c0df0cf21bdc1e294230cee0bdc16d807302e204bc698833f067609c450b42f78dee0dc419c820710a20a22012c307051e009c2d98bf5137e1bdc1e280df02d213042a081eb0b32113c46c969b1c721514170927f030e0c04af184b90dfa009417b96912e12159c5238c1e889f0c1c14785c7004e037c1e286f7038a1504a03866d046e07ac26081690a8a186434e87df028a22e419d8e39089e142c93f84ee8c33166c4f196f11db91506183828f004e0f1437b80df137e05a426086772a2a0dc44ec8e392d9e0ce44ee8d230a824b244d044d389a60512196cd230a160cea190d6c50ff6292451b88d080bb16cc190832d00ba348c4de851c828716cc20381430456566c28e43f39c260fcc2b38fff246248d43f48fcf012218644c443f3952a302460f8b150ae60fca37cc90f004513961b884e4838b16cc20381430df2271c0e2851d09a621720b4c579121205a2272ce2f138a1ff471340e18dee0f140dd85c30af2043471080e112224b8a0e2c4070286541cad74027860e0a3c3f689bf01be27d400283c50b8e218401382db0d4a1acc51a8a5706ae08cc52f86fd1b261d2c18081c514a2139252fc6790b121cc252bc307051e2184530474b8e9628aa528c2f12e5a2b845368d7715491d2e178885311561d2c25b8ae494570bc42e8885311561d2c52f8aaa928f540c93f8a592df23cda430c307051e037c4fa8005078a0dfc1b8886106ae19e43ea8a350672251c0f181c5040e08cc1444947860e0a3c430835701be1f5451a837f06e20ce433c821114a12186183828f01be27d400283c510c2078c307822b0b1e06cc033807300ea03dc16f86c1081613ba430c9f505e20c1c14787ed17ea139452b83411456173c42a885f0f4a1e0454f8acb10c2251a52cc2f10ba221543d28a9f14b2251a52bc9f5060e0a3c14c87ed14ae0dc41bf89c72b7e3c4a541c2f1000a0c1c14783c513ba1cc42af85cf10aa1e9454f8947133212dc52c4a57860e0a3c3f686f50dde28d452b86a3030e19bca9244e585e200142728a6e94c30f141b14a5f85e221b45724673846a19cc1444a5b8b121caa52ccacb05da0ca456a4a57860e0a3c5fa82f10dc2174442a925d1b8a2b2a4fac307051e171c06f89f50cf20d5c3ea821102d2162451a873494a34c547894a358dea1bbc1c38187004d27d612a84c1060e0a3c06f80c9078a28d452b8a5124fe0dfc1b889f528823c4a52bca57011e48fc99c93c894af130405e80f494ab10cc9124a518dea1bbc39281870d9528d6183828f1463037c26080f6945b162488f4a2b8ac215a45674a278e460cea089c3c5022527d601f9688862f4d344fa962f23b905a606f83c5290605a40b38317121f09cc4874211811208424eec7fd1c5e0dfc1808d9305c127661bf83711389271e1bf83712b7127163168e2e934312e447847ed878a06ec1488d8b07521fb40f7499b807e51fa4cccc2314d519b63369502846f1acc11b499586fe52124b1d0cb04ba443a4a3ca5f15223544544467786fe19da488c461062d1e563ca8a6e8cc3401491384a1246d128e25184a124821984913490f852e4b9a484c4d1256d23066d381de91231d8456a47fd8bf61ff242bc761176d0a3ea6688570ece0c1402a8857051e159c487428f851e220e0258a7c90af2b2c147c055060a012c1478767175a15a40ab83b90da712e4728428f851e1ee41d985690b4a220c6988eeb10aa217c92e87810da6215c35085eb1dbe251c57848838f720ecc2b485a51dd6215442f87a50f02215c3d588830bd62bfa441d3e315f1215e51687b98a421ebe0b7878920c9139627285a50f2b35dc553475181ee03d40408272858b510c099955b015e02e413b82c50102069a346d30f09721eba31fc2e71bc10b26043880480ab533402a42bf8cf21cd20d7c6c90d96025e337814480ab0c1402581af0592025c34680550ece122202ac05506b218fc5808767057e2e3c1d484fb10ae1e545be463f97ba18fa02ac05515091a360258305035e0b2404b8bc5146213940bb83590d1a2d7c3b3875118b20ea427d885718221e5640096ea8ea31d9c1c983b3065609ac400879524b21e943a892488d1b13945ee8c590ece17c2272c5a515c5025e5de8cdd012e12243dc83eb19c612dc987925910a6230223ccbdd2ab6314404f869308f1025e04b8ada88030bc457142c9835e0c1402582c90ece0b24200868d000a1604472847d09ca13ec7a787118766245c388839307ae0bac3208b808e23190458244e5800a) (ReplayFast.packedGroup 6 0xe840db85cf2cb6565442a87a524ba35ac93981c908ae1d043a1811f0122187c27580010ff221d422d84590d2903f609b8307004a05b407e8101073e556457d8237160a261c2fe83b70d260bb457e82d315e108de1e386b50c3a08dc57e410182da040415085f5073a04dc42a885f0f4a49743c097010e860aa426942a182020c1c01295591aee0e7407e816d026e2ee45e084c106b2261c2e7868910aa1e9492e97012db6123c04f81110dc21254a39833a82030e7407e816d026e0c1c01283590b9e21543d2925d2db6123c3a181110dc21a24407851881fb05b4183802502ee06dc2e7885310aa496492e80fd073e5c0c3a1930b2ab20a8c1da935513fa492417682a10fee1b5408082fd0c2d0a8e34485cf10a622ac92c8b53098208845ad83bd136256d41f990030dfa05445ab937b26dd088635a86c881fb05b42e7885524ba1e944299259036e0c1c012839d2e025b6c08897030e861b843448e7705464d54aac8359101e146466283bd13624bd4ada80fd044114661e386b51d7211da285c61d15f905b60b681370ada2ec2277c4b9147d05b60b6856d1695139630e8b5282db13942af856d09de0ed41359259115649246698d07200614a4667937b02d913be5fa8cbe89cb0c1c01283c70abe35dc2b683591c5a1f8c3df870b03ea0e1c3438cc689a725441eb44918ada2bfa247d3ed2e062bca227c7c910bd0bfe37096b681934aa406493a080e72744a9c837705fe01ca1efc4e90d89095e036954a80e727440ba95392cd601cc9974137826e0c1c01283c51e260584acf8359064619cc95a86791e76442c21c9126826f0c1c012832306b23c4c0b0815d078a037c12b81b1026e19b212bc307004a0c8c1ac8f13078a037c0cc951506e2095a191cf1302c2057406f83c5010e02343364257aa2a2654077421b9da20b6c32682710dde0cea0adc15b19c1060e8bf8f6504ae476a097cd75169100961478183064600945fa82a510fd0096191818307520c1c1478291004a050ca6e82a5000a0f7c6988e110d1229f40978acb1ae60e543a1889d114e4964455881b2492173ca068d0704350f7e1918183060e0a3c152829107525374002802514fa050c565812f03d62b445338ad50a1a576c2f5432383060c1c14785a507520a44a6e4183830616941918307051e2fd43b38aca867f1d9c56d432d8ece29fa191c1830b4a0c8c2b381830b4a0712191c00515c618745534241959a299c6a88a9e838b173c42a925d0389060e183828f0b8e060c5fa82410abe0c8c43f83c72aee38b4ab587e30b321c2c0a286b703ea2364196432383060904191856715a10c8e0c183231a6216cc1f688551482299a10dc21b11110c8e120818312550906183828f17ea060c191824110fd0c8e183828f04820c1c147802517ea0c8c0c1848f1a62137c1ef844f067d123e2e383231459113e56883f3836e173c4299259077a4bd44d895b10c1656d2191c183060e0a3c5fa80252aee0fcc56a85cf10aa497409781b70a422b2c1ca96291b8a35ac19143f394ee2a1c53f839f0bfa261c1db82ed0d124bd453a86a50982274a1efc7dd14ee2a1c53f8a5d0bb617f219fcadf11de29cc1da863c81330264866432d8ece23b217bc7671191060e183828f030609043b38307051e2fd44be818284830f1c35a87e31c5a1c2c0a286b710de1e620c1c573060e0a3c12081b705ee060c1da83950bea3c8442a925d1ad658a46e2832304aa2d44abb8b4c8647187c75392f50c961b4433e882e85ef050c0128307051e0bdc66286b51c561ee466042f78482173c42a925d10a649640db8143077a207497a89b12b6a192c0a982f71a6231044f28cbf073e38fc1ef898685ef0c1c92e87a518822d1c1108d4705463512120c143004a0c1c147824105ee0c8c1e386b50fc638b42e7870b10be05143c08eb916ea21145c34323848200945db42f7978255dc3d78bbc8483050c0128b87004a09042fe82ed076e2dd4169c4c1149909060128bac846f38b426081ae8443192c92e93ed0da249741d08d4527da35ac3fb861f0cfa1dc20f5c2f115990716566930b153d05a63ca8ae2825f0ed4565409d852e036423080b3013903263338558813342e44e689f9048a347c85040798132383a02ec2d705a649fc07b4027ab62300a012c307051e00940138bf5137e03240664027804a0c1c14780270dee037c5fa89bf10fe14240b4805d06ae1f5419f841d00f101760128027060e0a3c4df8bf510fe142402e844f1e2501760128027060e0a3c4df8bf510fe14240b484c11a62255c06f86f7078a071402e866d046e04bc0f58221048206ba110c6f7038a0e842fd82210676044493987a510aa257a120c6f71b26051430c872e825f19dc2729514804f0094183828f17ea009c09740cd8b4a21fa013c307051e171c260801d048203341ab8026819b0c1c14780df078a033493f8a30819b171c12a84c1003a09044df8f1304564c54066967e84831bd43778187035d050e1838bf5051d04be2d28761137e35c2070c249215d0336a1d82210ffa296a013c67904810096183828f0fda03341ab8027004a0c1c1478bf5137e0f1406f8d31128e296425982971a62037c6ab40cd860e0a3c06f8025004e34c40028307051e26fc37b83c501c20cfc06681eb0b32163c09786390a2a1ff4206412f85e2))) (q (ReplayFast.packedGroup 6 0xf06749970085fb157c1e084c105fa11a4236c85524ba118ea978b4a88af157c228c5cf10aa1e94ae98bb0883700b424185ce8783157c26082fd0abe0f040168b1d072a4d54176856e8783157c004802d15ee130417e439da4b222ac29c43978d4a0ca6aa4867908350c36b018bce85ff002457c42fd8b9e21543d281b085a72c8426089ed2e2a2c3a154ce9310ed06c674996c8829b05340de85108247048c65e4199805a30ca096c585026a16d49b185170de65b8a07ec5671c460bfc2e5406f872e0edc19492470b3d019673b8742801300249c3940b01ae0754043806f0126141401685c700ca04b42d44065893a00260cc8065001206c430d80fc8363538c65e400980ca00240cc81b100965c1caff82a91aee136c61242a9836a0e6c6398c43051a0ba413587f7128a0c3ca3a41b1989635dc666419980120194037850516a211b409740938af6024a004c06500de0f143078f1301be081419185990b1e05840ae858501ee03bc49f8009126e19b435986af0d820d7c0fc873480cb00b4037804f009612fc2c280650126066466b83bb188e2d3426d81b5115e22ac2f7419980de16140498065005a013c63b406580de1614260856709724432027c5b30c1e3c4c06f8323013a01942cd816102ba07540cc8273080e013c0f984988127134430340778ace01da032c60f1e2602742cc816102ba0192037c06f0552370c6678567012601bcb3b8c448127024c25f8cc700df024c1548dc305a6012ca0a806f18ee0f242e29319270e0574a0586490b1a0e3409880872a5e22a43c082fd0362157c3bc42fd86820d7c660889f141e0bac5f0406f81260aa49c3815d2816192404383c90b8a4c6413b82d30096158403784b301f10b4e4df82a981260aa46228205097e31d46698ef9198d0aa604982050096006c15482d318ca3bbc61642d3840a012c25f8561184a3bbc45b8c5c8553024c102804b00360aa41698eef19ad0b4e102801b18ed0aa6102804b097e158415496771dde3332154c205097e1584b3b8c72840b183c78980df0b1e166c0b0815d04ee08144428022854300b459c421b87660edc59b40938542086c049940b01ae4e1c0ea80871b860aa424e839c855326fc24e8c75188a3d1466342a19696086e049940b01ae4e1c0ea8087137e012c6e185c70436574c3d2880110aa5cb439f849d06660c3210dc0931b86086c1698b250c3a2d7a10dc49d0127024c10d94e3197e334c622866918e9086e049802d0646037c5a58c9901ee03bc259809f0ba24a9c43b40938126086cb01804a8437538c049821b05522d1cacf83b12b46036c0b18093009616044dc895907822c6c15082fc8783024c0258b2b05d20bf6374947485532d5c5998b6b0cd22c9210dc0930096072e4c2972c81270c8c06f82a90126086c17e81cb01ee574c259959c81270aa4789815d02c221c406f832302da024c22883c108ae1834ae94457805a186c61d445199920f06b9688550f4a5b2c07742a99e2605740b0887101be0c8c0b682a916990e762e3812d197d0c360968cdc85a74e1c0a8940b019e2d242b084b708b2172c42992ab106a12b476389aa839734641e081bb005a012c6568c3b0646183c78980df0b3a05840ae80ef03960b4cb3b42fd85fa048415142fd898e1584016804b0646037c07b84b30b962154ad58459192d024e17e8cc5073a00b41868cbd08a231440498c2688a323ac0da94c30f461eb4455874d0e9e1bf4211894f098a1f0a1cec02d061a06d44388cdd18a202a4a6184b708b21e8c3d487a5104a206442a884d09c2172a186c04b10e2329217ec02d192a32f41868c4085a7157c6d842b1896e2cba154c56101ee03bc259809f0b96215440a847316910a8e2b08a5285430ba41758b06846f143c5ab421b86463c4c06f816102ba05b20bac80f043505b61398450826f118c72b4133813a1d4406e82732a6e008a016c307005a01542b38137060e00b40ac816d0266012c0ba85ce834f215442f87a50f020cacb52417590be1e041958bac82db04cc183802d009600940ba816d02660c1c016804b004a05d470c8b89072a05641d9835900aa5cb42b08855260e4974b2e8dc50e86552433c82130dc21a24289872c82eb04cc183802d00aa012c0ac8025026e2e240ba88d3171905d6b96885310be22ac3c087f482db0fac5c64133860e00b402a8567026504de18394e3004904ce183802d0562056208fc9250955043642a87a51aa232f2042c89d114e49643bf808480e71e94039408583b601ce92c81b703ba07c422b402d860e009401689270b0a1bdc1ac813b026e25b404281ab1e9e04340ba402d826e0c1c012802d075604cc08f83591b7e11f45c3816d0b9e157cb6a81ab011a01ca0b6c85524ba4c2c5d7411f860e0094016813307565564aad8dbf015e02e41ac847d023e0ed40b6808d010238dcad4416d8362069c2af96aa823f047c183802519ba11e4671411f9432197a07ed4e3188100b609b8307004a03f408f8b8d15e655645c4816d17260edc3c6874f2a6a192c3f98af30f1a1d3c1d085cf130e215433e87a524ba49cc0e4848f09d61b8cad58467005905b609b8b8d2aee1f8c5c786fd0fe65cb42638a3c823f03f458f80fd188a0c1c012817701fa047c2b68000823f0c1c0129559188104061d087a524ba3fc49394001876a) (q (ReplayFast.packedGroup 6 0xb401b82d3002a033c4ff810105620ca2080c1b5005a0ef4ad895970f6249643d2925d1a8e0404ae98c4f2bea52643a141018202328a194cce72c0632a2186c03700120b4c0168ba317120e6426084b90ba221543d2925d2e021d0c525809f0d12398a184cca3060a201c73c42d7877a0ee464242d5860a574c63f42d3806e2c84272803705a62d6c0048afb12720ac459642d3801200dc57d8015019e0ef44704189811a58d201bc015006e033c25c9664806f00dc0378009025e21b45d7412f896e2eba01bc03700de0024169832b172d00de0978015056200dc037c009170d00de01b80090312200c40d85cf0abe20043d296c9013e492c08885d1098200b42e3806f27ee346caa4916505da07fc8aa406f8f4a492c92e8393036a0c3416a83b700de123a0c4c867001213041c9802d0b8e580c5d8858509a6062442a85d122ca02344ac86792a924dec68d8996806f00241c9802d175600dc169c80310360fb201bc3b7001200b41eb82ed16e60edc06e84c1005a256433c954905ae1b1c01b96430abe106c00580490a8504be1698015025e033c1da81dd24b21142097c2d3001204ba17fc5672ced0b4e00a80cf05fe0ed40ee92590ffe0b4c1ca83d705622cac1748b1e85a7033c58f83b503ba49643ff802d167253dc17687b124ba2d442318585161a19e427742b189821ad43f18707035d082e4ac957f05ae0ca20d3d5450d8d01be1878a0a802b082c03782b1002a069c086ccbd1aee12246134015841604340378015034e08a62608585127a24e425c822919010ac6105810d00de005418489391659082e004806f15f600245c48d7704162ee20d3c10d06120052086c2b100de069c0ad83bd05a606dc086897b189a0ccc25b84590a1a2154b3187a125ee209492c87a524ba034c32595b502062812086c0a1021a17420adc15b0c1a3382169c1a700de139459042b1834e00240378afb03632e2430d8bb8816306c42d987c709720a7c2e880b1190106c649c8c84834f01bc00a81a70362082c62a83bd0b66161425c85d12cc64bdc42a84a50a9a1314ad5420b898212e4105429f8ace0fca105c5d110aa1e941e041b1834e01bc5ad83bd005a01bc59d84c109720b4c10592f6834f00240378afb00122e240168ba3098212e42e888550f4a4974b808a4b013e0a7a037c1b100de069c1588473127231ca24ac5f118e50ac60d3806f0362125424482b110da2c6a24acb230be22cba0d3c06f036200240d38495001212647a28b868933186c5c14495836200245d741a795e62bf457a81a706650e5e1cb8b448907346caa4447388e6120a23ec977165d01be00a806f061320e414c82a98d6a1614ab585990b1e1e6433a95b70d8904be2858af280df06c4037812f05520c22239c92906650c260cc802d0c36325a097c1b100de04bc2e884b3061101be004802d05fe11cc0378b8b172611a630a833280df12e42e8885510be1e043d296c9249606d46a8806f179106c600a81b108fa125424c893908d1126649e84990ace24e459944998b9e214c92c930f1655125626080090b0a24f424a85671765125680292370cc2128c20e447d898211f40d8446985520c121cbc1ff16310a8649c8b3684171a9415041b1841613040d8420b84161304184c02d16720fb4016885310be1e041cb8b1e85fb12e43f8420b89820bfc0d8c20b03610aa649483ec853f427c079808d2855005600a829f197d0a86194847a853f15b400a829f005a173c42a87a524ba0a846518b55189e0e6443b82fd013e130423d8c0713da07fc3a18e7722990a8600a82a9005a173c42a87a5054211a45a942a9802a173c42a87a5005a0aa4ae98c352e02027c01684c108f627b400a8c35053e12e43f442a98b9e215492e802d2a5e2cea150c2fd0611019692c88ab0c8e56d200ac2a9054201940cc8495188a0ed400a95d2892b1254b018c2b12464c3a24ad60318c220e414c89290ba212cc23c44918f8e0c12241c4890609019615080652c06120c24840158f461e9492c88550029124630e8cc68907120c1da826b1252496400ac0150ba1120eb0184830be231d2241c4c119a611f641c829908f31ad450882210c561e62032c2a1005a019464c446d8be20c12032c56d07260ed40328da288a3214c1998b48872f22ac1da8867161a0234079839716a10a865a582a10ada173a150c46d05410e5e1cb874e85530aa4228800908f22e346bb8bc288f3580c004802d08e72e146bb8ba488a30aa40048afd005a120c19942a9853e0aa420d800908a2580c5d844518012124220dc009005a15b45d342a989820024154845108350aa6004802d170a2bdc1c885cf10aa1e9492e9701013e03cc3a1808d285639dcb33429f805a157c154829f08e6173c42a87a508ad11ce14f82a916a6157c2e7885508d34974b7e445785fa313c184d5d318690bf66a896db19b60484650429f85520bf422b83b50abe0e3c1fc93550b9e21543d2881b036e11a4ae9927303920c24622829f06d511a62af85cf025f215492e812e88af157c2e7885524ba0ed40bb84571b4600041c980658b9e215492e87a500c9115e0168b3d26162c7217ec2a900120bf422b82a90012157c0168afd090612ec2e942fd805a2e145d28d7715ed0aa62af802d05fa13042e788550f4a497423482a92a5e2d52234cb3b186a) (ReplayFast.packedGroup 6 0x2fc0e6854f01f24bfc07780cf09662f7405a966521fa04345d283fd174d04360048003017e153c07c84b31a260024001854f017e03e425980ef019e599405a92c11761017e1c782eb2a65000e0048003011a25641af867910924dec68240038012000c06386b929c6017c596893915f5017e00480030276031c35c810d0976017c10c82eb21b1086649c8af0821b2cbc49c8afc818f07dca05938701b6035c34f815d03aa032c10c408b9e9e102202fc30515ea043458440038012022c00194e3001204ec02f80c704362d6c596878716a5086e150847d0f0e0ccc1828b0910be0d0c3e440c7a9c62bd457d8b0515e22bf426d83ef05d6086c1ca88b50ace1e0402a83d3018e0caa02fc0090276000ca71810107360b3402f8b5b165a12e41fb889b0ace08da02fc00300120404a71839b02760d9c16684b701622c3400481010686086c5a5809300be22cc45a881b0f02172c1e9856705d62cca1b3c00902022cdc58c80b105d60d0c5b3889f0126200c5b5881b08210b365978b6316a62c4426d82eb0686400209dc6a106160b4c46680c30982511497682cd02761614b6e40038012000c045c08d09f62564045835f0a0219e4167937b081a244a001c00329c62d1a001d4e3001213f41a58003071a12ec5a88d1306ce0ef4183966525ee033c35292b906da2d2c58683e70b0a00241a5829113ee0f0434495e72b8e0e240cf832126f60c5a1f3c58500120d2c14889f707821a2494495e70572571c05d83890e62088c094883d0ff90f0622c9629113a229445392ab1032206c2388d610b9610a404f84ab019e211a1c6cb5316222bf425c810d8686113c2e8400380120d2c5a48b3900120d2c5a881771e9e0d9c0db83bd169615b425d845906d6598c3d092f7283e0434aca868f01a613240014017897615b498083fd002e2154a5b84eb0a4d0dae25d930107fa345a1b3c00909fa2be21a5c6a106160b4c0619446865700240808af709222d1217ec56705f90c7612187ce863700141f3430d876a0f420cec0b50339051e003814686131d8c6de42f1800a100216bc55f12f10b4e51189ec853f0ed416b428f82ee1692114c5f71115082e1828c6e83970a7400441bd860e0a3a012c30700490156183805482b30c1c0ac41b182ee14220ccc17705e104160bb810482b706f436d41478016150a080c4fd009503c6075927e81bb55fc021965480df32d40ff8c1a8013538c004405b83123ab40a881112e3900de1a083e4802b55bc42940098012310430e8014805b2e8c5de86e90ac2523a00ac009006e32f2004c02d01e204042c0801500de002401b80dd072a12ec2e8885310be49643c092492bd205441a181891a262f7a016c0f102020e542c0806f076a002401b8015005a037402d8c38820300246238015001201bc0cc8395076a040409a85850ace056a080c1cb188903c60048037188501be004806e818f0d0c5ba405b8ada0ff44b9815a80131874004401789760ff42b6801710aa172a00bc815105a162a004c017006e005406e8037002e00245d7805b198e54bc2b680c7114d016e0168cab00b632c4abb846c80b714840bb805a81bb04d46b393b7008e23fa063c81b0be9005e30e8017006e031c24a40178c3a005400b8037001204d40168ba5018e2e6c51282e928ea1b841c48d1b26b5031e06383c7005a005400b813503a24edc1b8883908ee03a410540178c3a037401b8cc9006e05dc00b8cc681bb00dc004802d01ba0bfc5d940dd82022f12063c0c7006e051c06e8009002a254409a80370b0a03c49858693113a35cc92c83410d35056eaca83f902a2509a078c29f1999037600a8037001203c2063c03701ba031c0a3c61d1991031e30e80c6821b06dc2c940c782ee04340638cc6821b005c67840dd801200dc01680dd021a0ccc5e2410dae5a2ec2080cba503962f0a078c135276e027c3c58bae81bb215492e930b1b8a23145d240d989724c045e585ca802f072c00b40c7876a06dc1a540b18972344a01bc015001200b45ed8dbf024a02c401b8b89186a313ca97889d114e496440d930f0ba2309c2598132806f00545ed80b1001220341b8838d06da36fc0928111018e030401684c1141a00dc4f680cf0dce0374078810101b2301a080c6e92a5e227445192590fde07741b388cb03fe0c72078cb771a922e6206ecba319460c141dc87c72b2e32a42b082e3194902c600a880d06e236fc09280c701822f6c2db800901620ed406e80cf0dce598c25980f90102548407240dda5ce008c04080ee816300245c38009002a2f6c40683711b7e049408880c7018200b42608a0d006e27b4373965d174202c437480d916f502c6a3a831b076602c206cc1ff215902c6182834316e100de973880501e100560ad8009006e0b4c05881b1020200540168585021a55ac06c80dd078e1ad43f185990b1e051c154870b0a2e0a642418dfa82b7002401b82d3016206c400a80cf02b60ef40509662820302c401b82d3005a115c3d287ad10aa22a42e884b7119d02c61868037020202c411482b1016300dc169830d020202c400a803705a60c3408085b30982033c06c80dd028e33141de95b12b2e1ec42af87a51a8e027c9fb8407004613542a64101861a00dc16981b5002a033c01689ff02020c24b018c4f18fe0ee4987828d24b21edcafa836a8203))))) (q (q (q (ReplayFast.packedGroup 6 0xac41478aca805b02c4ab5858f24de166402f85a3056200b408ac12d2ae900b605085210ace17344298855105a04045dc8bbb07fa00b2080c1b7197a22b465f40b79302116425c84c707fa02dc654955b013e149a07ec981019b116426386932a3a1f6205bc4c708b21fe440f8837098e15841d184150e9214c2058c7670b4625f202fc5a3040a26fc02f80cc81230e5c59440018002130425c911680ef20341b68dbf018202da032d3431401017e06f8a1480130fd402f40038982030c350830b144609fc07c4001800201dc00180092c7200040cc85670389000e0048003000200140cc806515da024455b85a302d2577c53740918002000c0588065812200242d180090122000c0cc800100ca25bc5724065833203f403287a3048101960cc8065038903f6aef8a66812300040f580030002066456a8787155d00260008199159a0024048800103321ae451740918002066456680030332000404840b189120bc2048c489155d0026004800103322b52004c00103322b2c00081eb0012000403bc00503322b42004c003096e0ef40db85d10f421164429882524b214b4924400380020024000819901fa57cc00180010013066453e400380060024307858f1a6e04ba004c00103322b34058800300020014b2c819d0299000e0008199000629fc0048a790002066452e8a8100ee35dc53b4077800201dc35c8a8680ef0004012846914f50026000819914ba2a040128a7b07660b341994003800200940cc800900062afc5328ac100ee35dc54e4077804a07bc48386a5159212dc4c64003833200040018a9f14ce35dc5664003800206640f789070d4a0e6c0018ad711ae0c6c53484b70666116428688552b564aac3d2925d099a11ba001c199000601dc25b830915c901de00281990ba22634429885515ca2bb447792ab0f4a497422c8a43039249cc3a193ed0952024401781150d161a3c3728416800729cc001898c801300040cc8883001204040ac8077002a17420acc9751565040656b8aa11aee29a203bc10114cd002600080092816033c0ac80770966047e2de81f680ef06641cd85d100ee214c42a92ab0f4a497493981150202235c18d93ed0dca047c56b415983322acc53185030a190026000819902b21744001800906662b9456b899f1179056642988ab02b2136c56f810114e5056642f878110aa0e6c5588a63126a2aea0a6c0010332220c002814d156e2b9c7778aec829b00040cc8883025e00040028199012a02fc69b81110b1e14ac067814d05462b820a6c2a315d6226c55a412f8002066407ecacd016300040cc8005153e0bfc56840778332299a00bc0db27f6019c07b4015896e2b32004c4b71565000e25b8a6a8003538c00480170162005c00486b900ee0a440008015000602842e888552ba20db41d48949065101de0048017016203f200bc01700ee04ba00bc009002a075c09780c30d42130400b92ed12b211ec2308d4a825f000400a800301421744429885524b21e9407e930f05a903f600180010142174442a925d0f4a00242c283a127da1d0c6118d470dc21a24088809f12810366350941b002d000600a84b90006174442f8781263e0d0442a87a5249604444299259249205440e581770356157c1da82cd000101de4668008802f16cc06186a114464bb42d0888c802b002400a84fd016201dc5dc84b708b2000c0da80d91776344c1b580171d4a2e8a06cc009002a02c427e80771772000c7a78ba3066621543d2925d2c265c349f692df02221b841c440b18d42030c260834b12b219e4321847a80ef0054001800909fa1ae409785d110aa1e9492e924b00ee57449f683a901622e945d384eb12c102c6b0182cd076e2f3a03bc0030f4a492c088925d00121614b0993ed25be36d200ac00900ee0054350830b09822124a2282d307d651ca00ac00900ee031c00180b107d61e3c02a8159036a03f45dc8bbb08b2005406c40fd8766181411b40b180ee00240638003025e05345d183a101622eec49e8585177a159c20a80fd244e0d7c9f8937b083a196c18b8b76829b00240638003046e05345d04237825e17420a6cb9702030ecc1664077801201dc1d4810129ba0dfc4a988cc82030024183810109f605640018f4f029a2ee43bb8bc0829b07041c98a090e22245c3b58b7880ef00241678003001208dc0a68b9917722f0426d83ef0d56226c25b845909c622bc458855f019e2eec40a925d0efa35149f684a900ee1a2437084130852213404f80ef0576023496f85ec829b053404382a10b020d9a150c0a105de172c2b38cc0829b3884004800303820534150432b91d63312150c0a105de172c19596ff054225aa195c56719b90a8622c88b10efa22bc40a810d0ace033c21180ef0952027c214884c829b1604303959f2b46170c04982a10b22168426c836d06f2036c0a680cb2c5508de001838d06560c1411b8baa871b5c1c001800902020b341f643678c0e2a8cad1407797322f0403b8bbc865704bc50485d1059b0e6442a95fd10bd0a860b181a8846f19045d2407380e6200210cc4a501a6034441287750a5a1b5c267410d8956231c52140038012000c2a780bf104203e407784b3019e043410c9663077234d4638421b8e1a16044998c1684330434004800325822f7405a8d35174602c45dd410d8012000c1d6880d2582) (ReplayFast.packedGroup 6 0xc82025c3192e19007e3b3897d002a007cabb82b100960a3c19f404b803e0f1c0e484b32aee0ac4ab5858f0b321ae43b3801519ba31443498d6f16ae04549378ce300960ff46b487d8803f005402a805f003e005402a80a1000a393c60b84c100061a9449e8767175a3104638930f1bc21ec4173925d197e2fec43987d8814300543dd401f802a015400f805f8ece3252025c7671949007e3b3804b003e00546608c1705c61a941d8893d00be03645d68c7101aa4c3c3d887b50f4a1f6c050828d1bc20b44173863681432c84ae98c4e80bf005400f804b1982305c49e86a50e1a17042c08bad00be2d4c63e898f19b5017e25b8e170aa62cb43d182d480971d9c00a804b101a0db41718cc08097007c00a80550e6e017c2c085c10e1a15fc60b82e30096242c356836d26de155c0c48d3702b6074c61484d72c8e09dc03080810cea02843428be916ee19ec602405f802a3302025c2e306da17040af816504ee074c2c8821a803f005472787ba802b017ca71814300be538c00f80150096000c05b404b802a017ca71801f009613040828d7d02d204bc2b38d108097017c9a18159038a017c0258065002a072c0c58d5b068e1e8c42b8c0324b227220e5c18b0ad202ac0ab885682b3007c00a8158838b017ca718015112106c63b08b2905ce2cda025c04b002a017ca71801f0062224442b81b1037a1ef47128be6837b1d8458c41b182ae15a40ac86ff03171d8464f41598ec22d42018c35b0cf2506c36580310cc60712097c7611555012e00a805f29c6007c00b804b07ca4d0c11c80b705a604bc2b480990ec2300a097c9a7153e02640ff9724816f04144484015802a58e402f401580be0f0ca71801f002a0ac40e48105096602da00ac05f2686017ca71801f002a12cc2608105016f06f40974015816e171c290805f04520f0ca71801f02b20054169818b0362072c5f38e2517e1072e0ab85690452051438389190d4a1bfc182863f186506c65ba8569170e2e845cb81ff05ce0d1cb088903229a0be40e5418b8972062a0a2c1450361062e84f81d103164964429812e83a3220c53b81ff14e9005608281bd002a04ba04cc0990e524c720dec8550f4a09020acc22907861cdca7185c512e24c440fb833528164e1c98683e50136269438d81b11e1a342431a9608816f017ca71801f037a02dc0018158837b538c1588158816f017c9a1805f29c6007c05b85c902b213040de40b78452538c290823b02b20cd4169816f14ce2be40ab8b39016e2c341a3907120ea091483540b782ae2c3405b872903a207fc58f41d1a0d2419c128906e83971c9c39492f90e2d07265088479053219e423b41bd837a0f920e2d4910062268c1008224837b538c0de856914cd06f6a7183c3045244349dd87270e520dbc97c86cd028a05620d8c6c90d9a0666356877281231d8404841698ec229ca0acc10514cd05363f58123143d017e3b3805f12f9048e08c811d16a9017e02f801f029a1d9c09182b1168e2b2c2b481590d1a0c120acce2518e1048e082815915621ae4091415995ae159c1f0414d8ece007c02f814d037a056400183af175a000c4e54159803e017c0828aca829b26fc158828f0659040626385ac81fb12c44b8405f8ece017c07e82b10ace1a3463840d98982036446640fd803e017c15880fc80bf007c080805f0d6a08b43f187070d720f1c39b858507d60aa41d78299272a273c23b86dd13660fc2080c1010ece159c65e83e118e1048e09180a1025f159c2e6412390aa1e94091405f8ece0404050805e82031cdc00f812f078e26fc3f186b50d721c1c11681010b0a0fac15483af05324e5423b89cf0dba23ca097c767003e03f607e8bac821b4fc496c807101dd04063b3801f15f62ee45dd81b50ac2131c24b40fd8096031c18385a881631ac4365402d8dd2513a00fc0b1005a007c07e92a110fe15a42608521020201dc45f829f02ae1b4a080c02d003e06f407e84c10a42171c2c48521025e0bf207ec0b10362007c44840b7a0f641b4122825b20e6373478e401f8ece538c05885c7016e130450694250f560b4c07d897f003e225205bd4e3016203f41838d3103f60bdc45f81b7016d03f6a7180b10ace00b42e380fd2582161409a9575022a3ab405780b909aa03ec02b8023010206a4aa98f4281fb02c4a718567130200b429082f7098e0ff407e854f017e0eb407781cd019e044427b8611021903f6a7180b105ee25fc08088bf036e03f444a41018ace260428280b505ee225426383fd0dd21da2058c0b109820304080880d06de0db41b8812d0d0e07e497c8404825f1074a6d86030bee238a080c5210b8e04042c480b1005a06f4260880d1b7e0db444c812d256a0bf2080c0b1098216dc060929d141a509469b8767020104b638593f2820312e44eb8c4117f607fc64a40b18ece02c4147929d159502c63b3929d01624c449c3897128161a940a886fd019e0284080883b0efa105425741018ace14da058c0b1253a2ee42b384bb0b9a214c42a92ab102a20b41d186a502022eec0e8811506da16643ae4101898e0ff43139510816300b494e80a100be26ec94e80a10e6e06e402f92c10b6a07442c281352aea04541b68ead017216642d084d50eba1d6c94d821d04ee1ac4356823d010219d43428bfa80bf159c08082f2805b1d9c01680b10b46)) (q (ReplayFast.packedGroup 6 0x7660008c2083a3000460c41cb80022c5a0e1c001182506c60008c88832f0004648418f8002320a0c4c00119d905b60008bd2828f000467b413b8002324a09cc00118cd04ce00380131bb104a634f9618822f0edc3b18f508207061c1c382e081bb1ce439d806081a70e5417583490619031e1b6942e814b0de4149835080e7218c86e405d8b62363a016c4c70dd204840da855f005a13e202ac0b3004354a40a180012a522d3c000952919aa0004010952900120154705858500ba036403986b9000206c463c40738002312434980a904064cd460086e1028d0176000858501b2332c158800300ba012e000804a80bb00041a095cb0cf2017202ac0012a520154668800116060004aab84e717a2318c35c807280ab54a402a4073aba63d0464840558002332c15884c100060154046835f2a9219e4a0d8859091611ea02ac0012b962ed4025cc79031e3122010c009018e16a2004c04b00420294000952901ba00245b68cff19ee33f416781210dd2319c0698c2105a6250c17681ff22a240a438d8727032e454a004c0012a521d8c0e88073001254bc453877f0386027c08184c101f20c8c02a8c7882070004a948cca8013000460c8cef001213040998c8e81bb0004a948c9c81a7130427f40a5800254a466c9529009600843b1814300b601ccb01800119f22f346778a230396317a039c08d2a92256433c804fa7ae51cc489404b800254a4010804f0096572c66c814300b600043b183b702b201bcaab8da5020a0bac27e8c7880df0004668405b80022d3a025c0011606012c65d8b6d19fe139c67e404b80022c0c3b1805b0096580c668404b80022da40258b6480b700043b18b03072a276c5a18cb7175232cc22c84c72ade1fe43d1889d115e1ec440f8c231a8e3c1ca9a8db30f8a045c0698a04809f1194046954912b219e4a3b93d71225012e22c87852a5d008601085852a52012c037800119b21d8c0a1800100aa016c09d804f18f1016e000805b191101be00095290042012c0378cbb184233dc09d82d3038a319a037c0012a52594c010806f00961d8c03980dd014a2ed206ec001183a33cc1a1813b05a63d441188faf18c5029600081cb199604ec0824073800232dc6578ba90276072c61e406f8002012c5a18b6916da2d8458b8763059e0b4c0048b2700de2cd2025c0010b0a3ab40c4811102a2029402596532e3a01ca025c5851d5a04e40948189011a012c0b0864902d901ce0008073178d02960008b6100e7130406e4021800254a42c281d100421194025814300b633643b180550179016e1e280df0c1e0c8c27e836301de16642c78297127d015600481588097161402a40218002594c5da80010b0a137c0bb805b2b9601cc000876d000211641c981b509be4c7c50d8f5114661ffc40080a50dc220943d2925d0206308c525804b061e00842918cfe80e7000465d876300e5015604681892a9219e4a4e805483af033c6d940dd9d5a03740c441d1800254a45a741cb876e06d43b1826b24b222acada95b11a0e557c29688da8393023407695ea80df151417681ff00dd04ce789815d02650716176962c837b01c494941b1a61e116420a84b501aa4b3a039c3b507264c7c50d80730ffd06b6000950083270004ac5418b80021db20b4c48728f505964e082d702ca21f421f920c82cb112cb66415f8002314cb198ca682b7000447b40458d7a01120acc0011801051e1af82be8123131c048414380023272097c00119b104160008c4881b300045da40bd800231e205bd4e30165028600080a0805b131c2af802d08ce117a059c001198502864438c4881371164254407786da079a025c8ab24b20ef4ad895b52abe341c0f882188043161487090a106be012a002c02100ed000600280008133055406981d8812306dc460406f882a452a02ec7350e6655ec93a8ff527a61dbc0d6404b87320c1c0fe94312e52012a018c70d282d009e60b86ad0afe170433a8533043500961c783431c09007e9ab94a7039d005604d85aa800b007c9a1801f002a538c0028031004a009c0018701003e0054a718005098200941698031004e1ef402e85c907ca0d0495087650f8201bc05b96da80df00c400a801f29c60014950802505a6009c04880030f7a0f9404c87c10eca1304088811b00de15e40a394590b4d01be3b0806e812300943e087650142428408d85790ec232d202ed0cb025e427a013c0270b920242013c01f07ca0d0400a94e3000a4a84018805d037a269c6ad87a70aa21e8c92c81190982064c03d80f701f2033c05980bd04c6009c4db4091802a007ca71800525421304012803100ba06f44d38119203205242bc85732219017602e801f29c6009400a800505a613049508091068e356c08c80b78f4e154401280d9029215e405b81050b92432c097c96304b609143378f2f24f642da082c19300f6169a05bc025016d036680690192022096c2e48192816f427c2e480a1a14240342bc81488123007ca7180311121017600a801f29c60014260802505a64a8400180310122427c2e483e5212e428404c81b10e520efc02e86ca802b00c400a820e8063007c05083c31296005411484c1066a0ac469f814500061c1c01889190d4a31dc5ff8c47051a0b9c6ee8bb28143028400f929d020a007c4a5801515a10286a71801e80bf00d431d4055a5be) (q (ReplayFast.packedGroup 6 0x1fb400e80df1e26508c1158067078a037c789801d02ba19dc08192610b3a163c0dd82550756363c69881b30716081c137807504ae03dc0b0c6c11225019e50b820700cd05760ae94c102e209fa0aec01d1e26530406f832302ba058419b805482e35304059801d1e2605dc11594c10206037ca0583c5077605c43b1828f038207bc50a8281028e064c14e86931c0e196435187fd2c8905c6a60817701be502c13b812f01be502ca60801d02ee0a040828a1507760e541b583c51e26050c18b834b11f61a4c985806f2a32227417688ab02e20562081c3c501be3c4c00e940b2982040c0ba81f306aa2854140810901660dac233810508d2050c18b834b11f64c2c037889d115605c63a786a51c2a0b840b88371267d11a606f940b298204ba233c0df281653040c5435583e653040ba80df281609dc0c5c18b016509de02d827f01660dac7e8814283e70d5c08141758206007478994c101be05740b0835503e609dc02a4103a982119c1e280df24c2163c00e8f1306c211a412a8d8f1a6206cc103807504ae03dc36089670b120c82033c0df078a019c1ab87d51da2040c377817480cf3c4c0338323011d11a606f84670456508c3f69441142d119e06f83c52b3e0c8c78980ef02ba058413b805506b2044a232c6990d5a1b22231c57d11c90a0e386893b0aad067643289a305120f043664049817e06741418049057511863b196ac80231074301860125b2004400987b288bf055c5ff42a3a34e469421391a283d707ac1a48347053d07ae1008345043104860008251057e0484184400180020a8c0f5445788b23aaa1b4c3b706d111469bd83f4889f1164a8e8d3a889b0cb426d816c884719e429a42adaba64a5c3ec40798756165431881bb055a1cdc9c3940b079201b4988822b284601e2156c59504aa02cc18b8105025e0dac156439f872a0e7c11b406da70e01b4a0540a18142050a20dc2f1059a19ec1054297937e2192089c1fb09fa0c8c06f811301ee03bc1bf8371052e1304ae242db818e0b6a20bce2d028910063528ebc82f3036c2e181e502ce09dc46a80ef011205e206dc5c301b63bca0e0c17703820464440405780ae0b421fcc42112010cde13b80ee8603280c180833687ef1f9c21043f587ea0fe41fb84011f05104e96a92d688231bac664440981ba3612203c21d26ae00fc07c414d8cb65642091c14d02462cea202d3a50bb90f768f291ef085a3dba1ddc34502850e461c8818f077606221c8c3b7076604ea151c11b05450da61c8876307b902562e1836903c90126024809486870afc1a1822488030fe42188f9687f30fd41fb8447085e3e121fbc44b089229521fac9c32d22113421b921e87e71644a1b43f1a1be3f8425090dc87df1c649a98abe87db0fb4478894d123d072e08b81ca87db23c41f6843f084e3e121f6cf7b086647fa1b1c363031e0ee417743e78c924fd2164c081010e03b407588e705910f8644e88a724b21dfc6d9958f2d910f06075940a8093012400743af875e5cac7ae43af9626110c21b91b0869f3d7c1a791c1089a470a1a7c4370872474a140c60f0b1e34da098c2810b7e16c41a781310c923a6a080d68d125d015e02b8105163e0ebca76855f0afa160c5c7810117190ebea988b1f060e05dc0a48c45023205dc2b8901b0afa05bc3128c4680af041432a8177163e015c1d781050afa160c1e083e11a5618842be85bf1caa4d0c26180d704564dd4b4a43e1836a31446278f470cca3134456882a8783160c08c834520263c3439390230dd23aec63043af80ae0c1c0bb81490b06041202bcb1f02320c1c0bb901b0292015c2df94be80af2c7c08c901b060e015c11b911f075e272c0c94057860e05dc0a4934300ae08149a1806507ca1e447a183a3807a57349e1402d85ee1614016830481ab036406a80bc867b00841b0430184260cf215cc62f0c6a1b32153c4d92aca277c1b782b8839303b426c8087010255944ef836f03920af213ac36f25e507be0f8876303dd096638386ef1c5a0c04396836d0cf22712104c0c30d4255f20bec20922460f840be420982fa434c134825d04ce3cd485390e7034a01320bed11b02fa448c9bd8435220d05f688d90d3074644a41e08f35287e429c153825921ce4bbc9f0872504ea417c0149131204214a40be84f1041220fc18d43a38d86284c1d143e18e52434c873825904ca429ca1f8f348783446c21b937b220d0e8e88d8f350892444a000c0012c090e660008920821300040844397800238ca1c7c0012b950e36000965287130004b10436b800257ba1b3c0011dcd0d8e0008e0a86a30004700434b8002335219fc00113f50cd60008aa886670004617432d80022e72194c00115710c6e00085748633000467c43178002332a187c00117990c260008ae8860b000467242ff8002323a17ec00119f90be60008c6285ef000467442f3800233fa178c00117510bbe0008bbe85af000456e42d580022872169c00119bd0b460008c3c859b000465742bf80022b1a151c00119650a860008cb6853f0004653428f800232ea13fc00115a5098e0008aee84a30004538424180022e4211ec00118b508de0008c52845b000462f422580022a5a10dc001183908660008bf6841f00045f7420580022f8a101c00116fd08060008c0a83e300045ac41ef80022db20f5c0011685) (ReplayFast.packedGroup 6 0x47d21ddcf6b089647a21d7c43f21e50eae847843f210d0e661ca87631ff50e2e3948a2686bb0d7421384331efd0d767c4843f24050d569f794db0ebd0d3e73f84d280c7018c79743439e6210d47964337a1fa447c2218f3a866b43f46979116862b0c548da91cb087e3d72197cd831ccd037605f8d0f01b90cae101817303b21f1c107421784a2063c11b82e70401082610b8208864711444ac41878e3e1c9433a88bb030d0c768fa91e5085647ba0f8c2e7212d02a60f8845901510c6e6a894b901510c3e35a8eb886074c3c05e41078c12041c74e42e39f2a10b491142db95aa019e16d827e80274a04033801285b75534084420984120c2c09684c11092105ca1842c19eba10b48da42ab86c24312153c0a1212d009e01380b284eb1d64096870710f109861a3815884931d8c09d41ef85725b8a0f6cbfb26a632520c0d2e106da4ae2079c71505220b6a011d3ab004503867be84271f0d01fe9049221085a3e4a031d10f088a43ba027c289009e0a2a02cd3d703dd00fe01d803f04e9014620580f08073103c078402b86065c4c181830f212e00ac028865b25ae001cb5e8f570c5200e49bd8f4928c23c5c7b081ed0e3e3d9c02c87251ec9016627686530da20b04447880b102e1a2c20140518cb64b5c00396bd26f65184221871f20ee45d48dd82490ca601643e6884b05821c948dc402b8606196c96b805126f65184079830f09a2098438f890b005651bc39285148057018c26f8521212e0aec171802b0e4a0a9c0c0833506be0384102402ba12e00ac155917d225a41f4124818100fe4cc402c42e393e63ee47e08fa500b2060417187cc81e70c3c079844904c31c9499340f386065c4c187830304c203cca4586c884c3148473883150c5e0984023848d28c6103c20683e922ee137c24094610a8e2fb483c91cf063601643e88842862b0c54224843b1ead0c567ad844323650c3e18186c3062a3d6c21d8f572756196c18743158cb6112422191b327560c3e9b480f286070c0c36182f486070c0c21b82f5212e07b47b086230e3e1c947b38f691eca149432886d10d823d8c33e87490e050c0e17a86c3238a4724392873d238d0bd617a8f5b086e46fa17ac42f08923d62171c84106350b3e9f88e8701ed0a0688b90fd087a109c140912685931ec492c83150ffe1f8202bc05706690a9e83f908083371cd4399819b0d950a0e1d08745114e1dfc680806e85035c4c885422589b60bfa0f3c20103ce089212fc0bd09b604ba125d05d20c10916182830f14420c62111ca210695079e10d8a21040507261968a21032d071617e87630609069612f94bb26b9067e11b82d305ea063a054c0a90d2611d20cdc6d9135100569c3931112e2502c137801482670de4af580c681e303c48819119085243ca087d11f21fa110489340f181e210d422090ec81e3264488040cb833e06940cd80c90b7e079c1bb93f5010e03ac32483f3021d03261ae81c50102066c099854f01660d640108003010e152406580c926de1c7c3878709039217e44c9836d04460cbc36285bd01e21aea111c1bf0575072611183750d320aea064c1330102032c0d2819b0a9e02cc1ac80210192021c0ac8863296a1084acc85f70592088c1258e130576111c21d81c9059e22820e4d18f236e09148af41c5834a02040cd81330a9e02cc1ac80210192021c0ac819f03920714431884f0bee088c98e41c5833e04cc2a780b306b200840cd81c90102021c9b7870f038a578470f41c5860606fc153413381660d640a1815906b250ac0e2810482630eb4099412382461faa080d47b02010496092813080430f34010402585d60092002cbdb000909deb83832a84df152c26e42438486240a131c3c708ed037606e8de883e70d240e5c34517e105d638c83ef151d00c61d792f1069d000e00187930afa1c34a63817524ee242a001d5770005009e1dd827e8007098c0f9893d0b02072c386857f000609bc0138c1705c600c4395836d06f20fe4ae3869f0d7e4ebc0b241f39c9e036405e8e4f04c6072c2e0870d05c624f40018109261e1ec43d2925d03e60b3425a841a83e7356c037805b0fb202fc0f94263929602cc72781cb04c603640a1827f068a012a131c26304df0d7c41142638396252c13185811dea0e3c137825104ee0ccc107820b03fe240c2c0870d0afe009c1fc872b1a7a3cfa13bc26f04c6160477a870d0afe009c399872b07f234f4b47815884df252c05942638396252c1b0815903961704386857f0476305c17186ad06ee0c7433a806109ae22ec3918282839717044a5938308c6072c1a0857f2ad624f472788e5182e0b8c39486ad06da0de4030826304af095c0594263a9ba06fc4aa425780960362128c39906660bac10241f38d12031a0f7d47307d9072e171836d06ee305c9c1870d03961cb42bf88288397195c31689ee83830d7c9d041b38e12237a0bac5bb080905c61d682bc80470fb4a4586ca8027022404180228017002c009808e82d3032c4f440198032004c072415d8b4213644ea8022824705dc091411387ba3db47b5843323c5040e10081cb03b1038e16b8263022e094206fc1eb06860b5a03ac7fd01c5019e0a4810e80cb0ae4207401d80ca3c4c00e80df00ce527419180ef01ee0574081811300ea05a433c891280eb037c033815d078a2414930406782ba)))) (q (q (ReplayFast.packedGroup 6 0xff490d40198d12014c24581fd098603bc9b48e871f3a180c00c864901ae1c4c0b383830af20ddcab28111031602f405983952c52227445188ab0fde04740a486e9063d052626d828e828b063c0c482d30d9e0bba019c28f0ec60a7a00cc3cb003200ca087c4c1098603ac076810f074a178c1f2410f811204a420684210c02180c9f894b51d8a0fdc431808d00f64dec73e8141028a4dec29e80b3021e124c1244145821205143958579092604ac17f820b0dd243e20a2c3410df61c9cb2c937900b6054424995dd04150506142863b2c4a1cb209ec2fd07fa051a09bc0ed039904ae0d883fd05fd0466102820f0cd2076204dc11918461e8c95586c50d4a3aec1798147082a026a093c11918461e944008141055e05cc1758248824b0f5c1ec83b7068a0a3a056c589081e0c82017c4db115e497476f96290c3e22d43c087a5072606d43348c231a8e0f5c01784eb0ff2116c22e84590d2a09e4056411d844a0bf202ec35917ba0b140fd955b284a027c06c806f020a0d2c18b84c70d2612d47ea403786da579a000c001006e278400f84c12d8202cc02e8316817310749f7971307bd00de00f84c10002000c00a835906a60d5c2cb83970212162401b80b51e3a01f4100821b03a2070c6e48202816b15c42b58318806f293c9f8905520b210a4829401f800200dc05a801f04b21b2436686b10331007e00f80370682005412b8221016b02d4000803701724a3412c80cd015e04740a286b1035d0476b4680370166094418b806f07fa12d48d940d385ea0b0205cc0b5000200dc12c80cd1c3202e2066c67914221b2c01a89a3099502e600a800302de0e5c05a836720a102d60008037000600541ac835306ae165c1cb80b3209e0944057c2630d0211e200fce1900030004057929d006e000c00a80b505de0c1417b829f046e06dc26386e9089e0b4c1588a0d003d02d600a80d900de000c00080af006e02d205bc415234a365c8e440b5816a0d2c05b84c7036e050c08283170dd2113a05bc4c1141a593412882a6816b0ac43f186fd069606dc2638563082a14c441b87f908b20c5a057c001253a009c00a800302de0e5c057836120a102be000929d004e00dc00a82570cf2000c18782b10fc65a34a6d858901e100060018015015e09fc1cb816f000102be0018021016d024604680c880a30bac05940378d72014400180370122009c1b3858908fd024600a80030d720824028827f006e01e41b18397015e0244182839505d60912048c0d903b649643ff80d3012102be057801500061ae4104805104fe00dc03c8363072e01bc05a80d880f301e40c740b5816a024617b809105a502d643d805b1476047405a85f3043637240e140b58542372416640af80a209fc2b8806e80f3065c17f832d1b9206c2000c1490002401a01bc05104fe1ae400a800302de0e5c1e1929d1a7e08a401b933d00b60524000823b201606347c79009049e23d2028c05129c6000c104805506b20c5c080805d016501de23280678996256a02ec06f07fa281a028c003017e34dc2a788cd0b1e03e40778e87020205843ae8757018e1c1c38581be802b00541e4801d12e24e1c9e9805100ce567c093895900360152028d40b01ae25c49c3826f26221ab42e281bb0e6e01740bb80030036071c4b89387084a00740fb8679033a08ac786805080bb053c09b402584160ba41684015829e50542e281bb0e6e16e400a401b80360954012801b282a12fc06f87ab03960aaa015cf49212e3cfc1238f550e5200ac7ae40259e8e006e02e801b0b7e16c4092889707b602e405781d500ed006e02481cb00ba505400e80b50a0a07ec00d8def00f20334868812b047a08b4168833305f2131c0128781129d04ae3498316819b554484b818303ee0a5c33a931c80f308640e181d1040a033410d405d80ba064c02481cb00f101760c9805d025604f4318864907ce4b240b5419583e607b20c9c1ff021250540c9819503d60aaa0cac0bf26ae0074a0a819500f60d840d290c4832707fc05f81cb03c2064c0f441e183fe02fc13b807b0172072c05781e103264fd20f0c5b107b609f40f0816a839700740e5427783fe042405f801d032a072e12880b4832b02fc9ab801d282a16c40ca83611e5206960d281cb03d907fe0849415003a07fc02481eb016a094415541ff8b7e16c4a4f88971d360db406b827d007a548a0cac0e701da07a49fa819507b5064e074855a80f3505403c4183827200741c8825103060b4411681931065060e00e81ff04160e3c1cc4139827207640ff828e816b505411b8201003a063c173801f03f601e200fc201046e063c173829f02be425ca52801f296250aca5085b503061ba418240498f5602d408481590b2a0074b2c9415009207ac13b818b016602f41758da902861ba403744038d824fac87a912108564412171c2e324150c4e84b840306263d5421691a48807471c2168f6485830b048e043f99e5610cc87643f3a19a432c21790c887df0ff425a90ee829b0fbc0bb814d09860b3ca98864f0f96550c660882706690536a98864f0f9653b42d893fd07ca4d0ca66872911324f0c0a641bd8d9606f41f643efaa520fba0a6c4c30b6234dc07b83ed00e206f40a692b487df0424a98864e87bb0d245ff43c59e5610f479943bb878a0eec21f843d1ee10f168f28f6f088a) (q (ReplayFast.packedGroup 6 0x1e40038291006200b400984c3098203ac07680c9010e20e4047943f0092511ca2680090e690126076802d000e03ac047943f09824b7c1488839009a021c261801300d201e402d804909661a2435f869f056653ec95c93a111ba0ec433383a1060e03240bb937b01e200a40d083390dc21d140ac817d00a224343a490d904ce449a028c8a510320e840a3816d2a220ff4042404d800e00b402880eb01da0134047d60d0301014601884c300f21304084805b000e00b49bd8013011e0ea405a891325be014410082191d761ae40ec40b58026023c1b68007052200b4360865d1bf5029679487291e61023e01884c300f21304084805b000e0a44016937b044e004c4fb89130cd61b0c94495e724a2027c15281fd06ce351c08187a900fa1f4c1364079800e0a44016937b09820eb47088365104227dc361804d1225001e2608013000e00b2028c07d1e463ccc12e8f26800f4dec0034049805a4dec00984c1003a001a01ec18b04bd00c6016801309824deca7a8007a97608e46e689eb000e2284489402d8062533401883a5005a03b4009813307c500c6261802d01d603140098031009203241c7803c809300b400980310986037c07580c506c200f686290b11fc20b1c05e4031805a03ac0098031007a002c02492c706f249840f185c32591012601e84c3006200b41e080ed1a1e03ac0628013098210349b9808f03c601ac06386bf0d86124c0a4818f02761d8c885403d898600c401680ed1a1e0ea407580c50982021cad180a5081a4fc415e86bf0d863d3c0954031818a130c018807100320362018c4c30062016c01680ed01d6031400984c10966042401e80bd1a1e124c35f86ad0d62031c7168060807b05141958349007a06b43b1813b028e115c3528492807b0e4c1c883d50ffe22ac00c844c806300b4076837301d6031400984c309820eb409b801b0a9e596469b803d0a3e042404780010b22163c0358131064a34d402480b50b1200c2024cd370b1e16449c1855d07961c3c06e40318002155403c966d0d824df4198402d805a34d4024402d81e61304016810900fa004c261803101ca0c1c1a380d506c201447aa40d581ca130c26080c5005a00c402d81092be6035406c83b90f2e0772072c049299a130c0a14049898603cc01684c1021201f401880511e4d00c626180c5017900b626180c5017a130ca7180b3098600c407994e300260124016807187d60002024c4c305d601541c78399000604ba018c0f305d6012406280130982130c05f83ad148a2f740e6965901de0a4c08080e500e200c40d192d3181a0b9439183130285012626194e30166004c261804929c603cc08380d70216370c2f28055135a0854361968e821703cc17584c30026538c016838f073204ba016c4c301e6130401641078026130c02494e301e61304a0595a3005a0152079c4c300260562062c013098603cc062815881e703ac07680f2818b21a436186c125320b7c07480c6806f130ca7180b30986007406c84c329c600dc0c590d8806f130c410805b0982004c0ac82910216099412d8269018a041c498803706da0d647a786df023a436a083c4c3002605640858269020e449a085c4c329c61304009815910423cec1e78f2906b2002401b8f3310d24dec1a1403785221b0c01b8930820f538c0c540c585224b7c4fb90a306da24c2056c389071a0bba045c459021500b61ac8f4f0116094c08e8c0c8013016c2c0800905a600b414f4019817a04bc0c587c680274d0c00c86c10d7e13042618013011a55244ac84fb25be4dec33183210b0a160400080ad01de26bc02a829502e102b627d80bf00a9004e00c86c10d7e130c009800100061ad435686b103f2026c0fb83c113cd026e1cb816f04964192009c0190d821afc009809b26f6130408680190d821afc261828b05760d0404f80bf015a016a04dc0ed1471004e00c86bf1ce61b0426184c11cfa026c06280eb01da020c04493eb01e605741b981290576103429f827b020e0a5434182bd13aa0dbc1d680f10af216e429d8012820f0dd40a040c5813639f400c86c10d7e1304144828709e60d0496f820d018a06e405f83ad2cb234dc0e681310296031c083858f268e4fa447c40c589861b0402d8913291603bc04f80ad8166045c097409b9cfa130400c86c10d7e130c9f780ad01360434143409b8986016c00c84c102121b0435f86a5096603ac07680f30576031c13d80c5028a026c16682f108ae082a062c0eb00f6130408484c303c6009c0a895dd006643aa056c0bf2cb2031409482bb0b1202b413d88e88033006433c810f01da04a42608089081a0a7407581492192440c7d691071fca0b2c3228915216a09c484e412b829243b486491071fca0b2c0954149829210ac7f190f68293448c2538fe8827b05bc1cb905520b610ac829410f8cf2006426084c30966043c000800326221ae413a836d06f227dc1908585072e0c5c06c834b08b2035420a8380823b1d8c09e410f8986043c9a1818a821f130c9a1810f0cf202cc1b586c5072a1a24ad9410f8cf2006426083411226140496f885b0f360a2a086d2df122500669bd810f2c2a043c9bd834106b619e473e86c5050e13cc106848b0032000c08640198d8a1e0c26184c126f6006416f854526d2180c08e857903160cda08ec6fb028601bc37483170316) (ReplayFast.packedGroup 6 0x11247a14009800a02b2003d4bb004500160028d99002e002400380150e5219e40164017803a005a004c0090b0a001a00ecd990009005e0178009000200743669127002e436488b844b087a085c79d90fd0d422472017c0150315005e00086cb000a1bdc0038579002a00741ab937d0e59002600380050012005c02d863103f61622004c005299a001c00a87290cf20024016c367031643aa004c0010012005400294cd0fae062c140400980125af200bc017000a1f5c00082cf065e006e0048064802f005400e8005299a0e44097801705ae0ca41848763005d005e0378015000a533400e8d01005a1e8a003c0051b32001a004c0410011001e00a818b002a007401e8007002e006c02d83a1002a00741c88341116a1e04024401786ae0012003c0050002007400b80330422001c95883f501063fd496285f70c7200e2003c033002e001400082850426001a019c017002a0014000803300ea001a024c3d5016500ce00b801d0002008c0ac805f1125008e9588dcd07e9005e00e800524a619e4a5d801706ce262c1a580230ac625940ac4023800a494c00e94bb06ce005401190c321b2093410b829b03a1008e0e2829b124d005e011801721c1008e00090de802f10bc22480731e51005600280151a62016c1d083c91a9e000400e86f707d6047c001812d03ee053c4b880fd0cea0ae454586cd07da0d9c10b9497033e0d441e888010f4a308c08888c30a35001600b86790002008c00280f701f20a2427a828a800b008c00280db002e4d0c33c8001011a022401390e321be111c21e843121c2436c86e85792a3e50e2011c00501b6170c00b8049268600041a0835f004601ec02681e502f2025407a815102ce016c02b809f04e6038c18b95dd006635da026c017000a008c044827b009219e4000801d01ae039c1c1836d06f20adca0d89b509d2203403440238cf2000407b80f90046506a002c017268619e4000800500a2009c0264051800a005c9a18679011a0154282804e809b438c86f844b08623ca49f890dc800b013400b867900020b3c1978051081e1034002806927561b32034c05b002e4d0c1af83410092000407c827b0616015c7d380b3002e4d0c00e8391031608c2028c0890011013600b85f7009219e4000801d1369012633c8001003a000c0fb8971059e067415c872101e1005e00b804d2be6288c084801b00b6000400e811f0722012410c81270401012600b804d2be60074000811f0722288c08480490036016c05982eb024e082a026c01700360074a7180552b460564acf85c302c655841b683790b0206cc211886901ce04ca024c017003600740ac804929c60154ad1838f2b3e170c0b190c52ac20db41bc80cb0b0221a40d984228093005c511801b00b6000400e81092be60e3c1b091a7023e0e4402485ff016501261d0829f00660b3407f8124802f006c000801d002e085c02480550126370c203909702be04e40c187630231012600e8017042e0e3c1b081590142090a00bd4e30002101c00e80170472006c1f2805700920864105931d05ce4b6c025c72907e501260ac801d1a9202f2023d4fb2bca1b3201bc7d900dd00c61b583b5076602f44df80d8805b22ac01e4013898e15942ec400f86ba0b8a004c04701f1001e01a819a8003130c000805b0026130400380490012041405980bd0ef60c5a000c013098602cc00784c30982001c2598031009200040048003005a0ccc0d8832d0172065c22c8693082a365c01b881308ea027c9db9575022204242b58eb6806f06dc92c88252dda00da024c00f0026130c0c54037898a045408440318586004c00784c30982001c0c58003017200c417c84152192365c86e825106be0424025856b04823c348804031800e003c26084c30026062c00180b905d2432420a834a805b502c03680e90bd1004e01682c3002600c42618007299a4d0c10f8159014207c2016c4c3017a004c26184c10966168c18b802d00b500c62618007020a130c94e805b098212cc18b802d88b20c6a007c00f0027130c0038104801f130c0168007073e00c400984df098212cc01b82d305aa063c22c869326160a3444e88a524b222ac40c84db015211d40c48d31013e029c051829f276e55d409f8109001e0bbc0db83b903be1fdc412815702aa054c17d40378062130c05e82e921b100c626184c1062e130c00980070966041401b86932616016c45288190b6a12cc22c951108ea0fec04f93b703a61c141b6837101de0b8435f8402805b00c42618007096600b402d8037820a1164a56402d89864a742d18037005a04ba01bd41501b100b601884c3096600b405e40318986130418b402d877a022a009c4b3000e1304261810500de0c5c1fe930b0d2635a2004c0090cf2130400982990986007400386b5078e0004b1b875d01721b142cc858f2d321a8c2c286350279004e004867900120f1c35a82dd046a542420989370986000441c80eb003a58dc00981c1045d004e1cb816f1e2a416c21c90548013002428c8013078e04b2009c0090986007400982990002000c0fc809a8027130c14c82a90001002635a83c70986000400384c109d2260c3ae85990b1e004c14c83870c6618d428e82a90011004e1e386b51bf5002626094a9078e1ad400384c32c6e02e4361801d0279001e004804d000e1ae401b4009809a))) (q (ReplayFast.packedGroup 6 0x27c40014005832a05d2001c001001a007400280070006002407c80bb018604240128015125a500403e8f271e4a3cac797824d0876029200ac025000e21a4000800701f2002400e800d1852141c1f693ab0d8d0026003800101ed000e013801d0032000c03880088007009c00e8003003100260028027000200bc02a4007800e0014013800d0002002400f800308ca16f40fa80150dda578c1b7837706fe00fc3ac8047008a1214396833d016500562de8076800f001401380010012007c23285bd03ea1bc40334005804e007400c8007001a009c00e8217000200143a3801f00060fac1b382db073e02cc11180d8800f0034013801d042e00040028021005a1d1c001800701be0b6c01583950392005468d821d2856266ca5281bc802b0e54002909702b628840114007805a000c000801f00420034013801d042e01542c28bdb080e001c00b8014805b009c004402b8042009c00e800d0002063c11b829f080e3522010c00d004e007400282010406008407d802c80430034013820100620e7c00e821700021d1c00f8003043600842da802b0b0a2f6c09a81cf00660b3c05b81ef0622034a015c027001a001406f81e68043086402d80210bfe0b6a013d4e304fe533400e80bd004a00340a1802700b634d41d38d490209009e00e8d5b00721e8a012c00d02b1008e17c8d4905410076011801d29c609fa011c023003b000400e82210011008e011801d00021b3436483e5298a0dbc0c3402382ee000400e8221001a0014004839717ea168c0a1805b04c25774055807d0ad6086a00ec001001a02bc00494e3003a09fc002816f072e168c02d8bf50286098405595dd0a8a112421b908a803b000400680af0012168c02d8bf529c61a2401180250e4a1b2c01a86b3003900960118001001a02bc00483bf0d12014c01280270fca1b2c1bf83710cea19bc38f95e30811009e01180250af2000400680af0012168c5fa94e30cfe1af439583750572146c1d18164804b000400680af00122fd4a7185a30242016c3448c230f5a22a401b81428047000400680af07ca002200ec6e103f20a0c18482ad057d003602083cd0cf200740008005001a000c01586cb006a009403082b900461d4c3aa83550279008e00e8041079a00340008679006a00ac0128061057200f40118027003e07e40028003072e1b2c3a382db14221cac2af93ef07da01ec0c8879d0073496401c4025800200f400e8041079a003433c8035003e00ac0fc80490046009c002800302de0e5c365874705b6284439b87070e56578c1c293ef06de0ddc1bf93710b1e166c012884913ee0fb4041808904f605a2012c55f1306012c02d904f01560092025c0c12b12126a024c679019a1c1c3964023805619e45088357004609640664041a68602ca01ec001283500e6002830301b100ce0d58091035100ae33880b08013062c019803900320004059802b001236cc09780cf2caa03dc07a838f01020fdc04f803d0f46351c020403d91560e74801823f12d10026015801d006600e4059802b00120e3c01e804180b626ec02e403da4b209ac1648104806700e400080b3072a00ac004803301220f543ff80f724b2075a019c03900320004059839500120f543ff92591b66033c07b83f707e1006600c8038805b0814107832703b10076046801d0b0200b2017c0bf0a9e03e200ec001011a19e44ac801d2a9100b60008679064500ae059800d83160034016802b006600bc0ac403385da0bac0828e11017900be015812f001a0e540178105017e384476a80bd004e0df2017c12f001a0004004802f062e4c2c44e88ab0cf2069a017c02b025e0034000839504aa009c3488ec0805709fc02d8001072a00b40048fd100720f840a187410dc200ac3d187ff0bce308caf481050222358c1b3402b825e00e400c800100124964455802f1b661d3c06786a501ee0fdc4b4400d80020014344800d00b6062c6a283e101b100360c5827f006600b40158697020a003417480bc801b00b41768159025e0e54002809d04aa009c06c81431436246c404839700de08d4119800c805704bc019868900560024b14889d11561d3c35386a90e9a229440c9259062e116400280d9067e06dcb7681db1b6620941a585390132054c06886d7295654441ff806e8057009c01540338d121a8434c8033031604bcb148a29017900ce01987b124ba062cb144033852204241d68395001200140c5812f0e86227445488ab0f021d3437e80d92dda3ac41a5846120060ddc1a08367004e08d4180402d8002062c0168033072a0e6c1cf83a1053e17cc02d4033816604bc019800504fe0364004800500320f5c1a787ff24b222ac01790031b661d3c8d384a702fe46fc9f38f5a8067062c1a080b323a200b40048005072a0f4c01987ff02da22ac200874e8073001406c4033872a062c186802f0ffd00b60598159005a4aa41b38009072a062c1e987ff115647248e8849f0e9e04ba017c39d025d00b61b390c506c237c4017931d005a001436586cd133a0ad41e582d901e900be337884f009500b63668869292e4c72015c12f020a0da418b402386ae37ca00ec4510b0a016200bc081011a02440008017112606849e5886b07160e3c1514017a12e224ca018017003a10ec8d4824722f100761a691a6802f468c1239174802b0c5496f802b07d2) (q (ReplayFast.packedGroup 5 0x42400d800927ae4fc402792d300b1001e0008006804f107c00140138046000c00b80308017008c00597130005003e01e80028017006c00580010065002e001802327e1000e0008027003600d401f8001001a042400d80230012157c01d80030052002c009800f00f62d34016923f0cf24f12016c393005a05ec82283cf206100b63cf8cce802700240ab8bb100262be2005c029007600fc00681090016006c0118d910cf20f748f64029807600fc000800d0212008c014867907ba014486e4029801a04240048157001600dc5d8400b8036000401d800b001f044c00783cf0081002e01f800d00061c74391802707ca002433c800b005e396401483770a5e012400290dc80070004006810900460024016800302ae2ec401c83fd082100e601f8001005a003408480230822006c38e80230006010c088802d0012055c5d884c70cd6157c27b8831102200e403d84b508a9010e021852f23c605ec81f4043a3d605ec8214039822600e40bf852f08a500ee000800d02120f94011803b005a1e24001403b8002006c1f28023001200ec66e83ef19c500ee0068109004e000401f803b008e0f940048042808f1c8c00d83e5001a0024088817b0246044c0248377005d010e084855f12ba32fc5a384c70aed00ee006810907ca00242af804302ae2ec457d811b0075010e1f28023198100fe000801b065d00ee0ab8bb115f62ee42638d0107fa354a013c001007e008c103803f001a042400d83e50012010c023945300760e2c013804d0246106486e846b1b22014621390de809b40ec81b84272071010e01f80432196006c1f2800d00120cbc80c945300760cd41c5802700b5010e01f801b07ca0034004832f00a2514c01d83350716009c1e78123202e109c80a403b807619e49ba403f801a042400d80f901ee010c026803e80b70f3c091401b8002002400d40598066117c5ba40578ec62a3a01fc03f1e5d015620f832e806700cc1d5844508964212029c06308960eba010c0210031011e023831c8083000402096f280a3000486590c9084e431a026c61307f1011e0238427087a47c2025d0db084e4372024c33906760ea468f4047a3d210c48f14045a5261b2a020c041084e10fc7ac40419eae10cc8d8403fa032061486f403d80465c4a01cc07f01c210fc2199200806b415c01a9054806f0ff45d74035884e414a019cf1b1e3210f478f4031a71a0dec07b4003829a000a017c8fd000500b62ad800280573d1c0014027912e000a012c5d50005008e2be8002804316fc001401f897a000a00ec5e1000500662ef8002802f175c00140158b5e000a006c587000500262c18002800f) (ReplayFast.packedGroup 3 0x400e8023003600040018729000e00140358044800f000c394803e800b018c02983c48007000c00f8003000e008cb89871d0e46005400d83e5001a00642cc89e30cf2025c71880050096437a003c0230036001c1f693d700060f940068009009e4b4c02a800b05b62a3c36686cb072a015c01586890d4a3a5453a400b801e00ca003c01b00464fc419740038036008c00681090006009c0058007002e004c9f8800f877605fc1e28f2e800f000c01193f1001e009400380270016000c0068109004600240088df502fe342a007c021001e009c0118003001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38474 : (runProg 6 (evenMask 217) (s38474,get4 s38474 0) p38474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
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
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 15] [12] 0 0 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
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
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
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
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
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
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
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
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h36 h39 h46 h47 h62 h72 h80 h88 h91 h100 h103 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have good : Claims4 f s38474 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R Z7151 u128 128),(R u1 Z7 1)⟩,⟨Z904,(R (R Z4496 u27 27) u91 91),Z7739,Z904⟩,⟨Z1730,(R (R Z5358 u27 27) u91 91),Z1730,Z1730⟩,⟨(R u113 Z2511 113),(R (R Z6314 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u72 Z172 72),Z3823,(R (R Z7342 u88 88) u128 128),(R u72 Z172 72)⟩,⟨Z1035,Z4928,Z1035,Z1035⟩,⟨Z1957,Z5536,Z1957,Z1957⟩,⟨(R u113 Z2714 113),(R Z6486 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z420 1),Z4132,(R (R Z7454 u16 16) u80 80),(R u1 Z420 1)⟩,⟨(R u93 Z1287 93),Z5067,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2170,Z5954,Z2170,Z2170⟩,⟨Z3016,(R Z6712 u128 128),Z3016,Z3016⟩⟩,⟨⟨Z574,Z4328,(R (R Z7577 u88 88) u128 128),Z574⟩,⟨(R u93 Z1494 93),Z5207,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u124 Z2278 124),Z6130,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3339,Z6848,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3684,(R (R Z7198 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z932,Z4535,Z7774,Z932⟩,⟨(R (R Z1814 u100 100) u103 103),Z5411,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u49 Z2528 49),(R (R (R Z6348 u16 16) u80 80) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z256,Z3875,(R (R Z7404 u16 16) u80 80),Z256⟩,⟨Z1099,Z4955,Z1099,Z1099⟩,⟨(R u39 Z1984 39),Z5599,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2776 120),Z6542,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z478,Z4171,(R (R Z7474 u16 16) u80 80),Z478⟩,⟨Z1335,Z5091,Z1335,Z1335⟩,⟨Z2189,Z5996,Z2189,Z2189⟩,⟨(R u124 Z3088 124),(R Z6778 u128 128),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z606,(R (R Z4373 u27 27) u91 91),(R Z7631 u128 128),Z606⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5235 u27 27) u91 91),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u109 Z2322 109),Z6182,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3434,(R Z6882 u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3729,Z7249,(R u65 Z65 65)⟩,⟨(R Z988 u91 91),Z4620,(R Z7829 u128 128),(R Z988 u91 91)⟩,⟨(R u36 Z1832 36),(R (R Z5443 u27 27) u91 91),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2575,Z6406,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z288 72),Z4055,(R (R Z7421 u16 16) u80 80),(R u72 Z288 72)⟩,⟨(R Z1147 u88 88),Z4982,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u120 (R u72 Z2072 72) 120),(R (R Z5657 u27 27) u91 91),(R u120 (R u72 Z2072 72) 120),(R u120 (R u72 Z2072 72) 120)⟩,⟨(R u120 Z2872 120),Z6582,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z504,Z4234,Z7494,Z504⟩,⟨Z1413,Z5121,Z1413,Z1413⟩,⟨Z2223,Z6038,Z2223,Z2223⟩,⟨(R u62 (R (R Z3181 u46 46) u61 61) 62),Z6795,(R u62 (R (R Z3181 u46 46) u61 61) 62),(R u62 (R (R Z3181 u46 46) u61 61) 62)⟩⟩,⟨⟨Z671,(R (R Z4422 u27 27) u91 91),(R Z7653 u88 88),Z671⟩,⟨(R u93 Z1582 93),Z5267,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2420 109),Z6238,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3493,(R Z6980 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3765,(R (R Z7304 u16 16) u80 80),(R u1 Z102 1)⟩,⟨Z1004,Z4906,Z1004,Z1004⟩,⟨(R u109 Z1906 109),Z5493,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2613 113),Z6444,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,Z4088,(R (R Z7437 u16 16) u80 80),Z340⟩,⟨(R Z1198 u88 88),Z5022,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2138,Z5724,Z2138,Z2138⟩,⟨Z2946,Z6616,Z2946,Z2946⟩⟩,⟨⟨Z543,Z4292,(R Z7530 u128 128),Z543⟩,⟨(R Z1460 u91 91),Z5160,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨Z2243,Z6090,Z2243,Z2243⟩,⟨(R u62 Z3267 62),(R Z6824 u88 88),(R u62 Z3267 62),(R u62 Z3267 62)⟩⟩,⟨⟨Z767,Z4452,(R (R Z7687 u88 88) u128 128),Z767⟩,⟨(R (R Z1655 u80 80) u128 128),Z5321,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R Z2486 u80 80) u128 128),Z6280,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3545,(R (R Z7071 u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,Z7175,(R u65 Z20 65)⟩,⟨Z908,Z4518,Z7746,Z908⟩,⟨(R Z1759 u100 100),Z5367,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2515 113),(R (R Z6321 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3847,Z7357,(R u72 Z179 72)⟩,⟨(R Z1040 u88 88),Z4937,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1966,Z5554,Z1966,Z1966⟩,⟨Z2734,Z6498,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z441 65),Z4138,(R (R Z7459 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1310,Z5074,Z1310,Z1310⟩,⟨Z2176,Z5966,Z2176,Z2176⟩,⟨(R u124 Z3028 124),(R Z6747 u128 128),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z581,Z4342,Z7582,Z581⟩,⟨(R u93 Z1498 93),Z5211,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2290 u100 100),Z6138,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3357,(R Z6855 u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,(R Z7203 u88 88),(R u1 Z37 1)⟩,⟨(R Z957 u27 27),Z4552,(R Z7786 u128 128),(R Z957 u27 27)⟩,⟨(R u36 Z1820 36),Z5422,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2532 49),Z6362,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z267,Z3879,(R (R Z7408 u16 16) u80 80),Z267⟩,⟨Z1111,Z4961,Z1111,Z1111⟩,⟨(R (R u39 Z1998 39) u47 47),Z5607,(R (R u39 Z1998 39) u47 47),(R (R u39 Z1998 39) u47 47)⟩,⟨(R u39 Z2804 39),Z6550,(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨Z489,Z4194,(R (R Z7479 u16 16) u80 80),Z489⟩,⟨Z1345,Z5101,Z1345,Z1345⟩,⟨Z2199,Z6004,Z2199,Z2199⟩,⟨(R u124 Z3098 124),(R (R Z6782 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4379,(R Z7636 u88 88),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),Z5242,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z6196,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R (R (R Z6934 u16 16) u80 80) u88 88),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,(R Z7277 u128 128),(R u65 Z69 65)⟩,⟨Z992,Z4656,Z992,Z992⟩,⟨(R u36 Z1836 36),(R (R Z5449 u27 27) u91 91),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u49 Z2579 49),Z6414,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z292,Z4065,(R (R (R Z7425 u16 16) u80 80) u88 88),Z292⟩,⟨Z1155,Z4990,Z1155,Z1155⟩,⟨(R u45 Z2089 45),(R (R Z5674 u27 27) u91 91),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),Z6592,(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z508,Z4252,(R Z7501 u88 88),Z508⟩,⟨Z1430,(R (R Z5129 u27 27) u91 91),Z1430,Z1430⟩,⟨Z2230,(R Z6054 u88 88),Z2230,Z2230⟩,⟨Z3216,(R Z6806 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4428,(R (R Z7659 u88 88) u128 128),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1595 93),Z5284,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2452,(R Z6248 u88 88),Z2452,Z2452⟩,⟨Z3500,Z6994,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R Z7308 u88 88),(R u65 Z117 65)⟩,⟨Z1008,Z4910,Z1008,Z1008⟩,⟨Z1936,(R (R Z5509 u27 27) u91 91),Z1936,Z1936⟩,⟨(R u113 Z2617 113),(R Z6454 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u72 Z383 72),Z4100,(R (R Z7442 u16 16) u80 80),(R u72 Z383 72)⟩,⟨Z1203,Z5037,Z1203,Z1203⟩,⟨Z2145,Z5738,Z2145,Z2145⟩,⟨(R u62 Z2965 62),Z6632,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z556,Z4312,Z7546,Z556⟩,⟨(R u29 Z1475 29),Z5178,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2249,Z6106,Z2249,Z2249⟩,⟨Z3317,(R (R Z6828 u88 88) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4471 u27 27) u91 91),Z7691,(R Z774 u80 80)⟩,⟨Z1659,Z5329,Z1659,Z1659⟩,⟨(R u49 Z2494 49),(R (R Z6294 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3551,(R (R Z7076 u16 16) u80 80),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3656,(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z24 65)⟩,⟨Z923,Z4527,Z7750,Z923⟩,⟨Z1763,Z5384,Z1763,Z1763⟩,⟨(R u113 Z2519 113),(R (R Z6328 u16 16) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3854,(R Z7376 u128 128),(R u1 Z195 1)⟩,⟨(R u93 Z1070 93),Z4943,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1971,Z5572,Z1971,Z1971⟩,⟨(R u62 Z2752 62),Z6518,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z459,Z4148,(R (R Z7463 u16 16) u80 80),Z459⟩,⟨Z1321,Z5079,Z1321,Z1321⟩,⟨Z2180,Z5978,Z2180,Z2180⟩,⟨Z3037,Z6756,Z3037,Z3037⟩⟩,⟨⟨(R Z590 u16 16),Z4348,(R Z7596 u128 128),(R Z590 u16 16)⟩,⟨(R u29 Z1502 29),Z5217,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2314 109),Z6148,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3380,Z6860,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3712,(R Z7228 u88 88),(R u1 Z41 1)⟩,⟨(R Z962 u27 27),Z4597,Z7797,(R Z962 u27 27)⟩,⟨(R u36 Z1824 36),Z5430,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2552 113),Z6378,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3884,(R (R Z7412 u16 16) u80 80),(R u72 Z276 72)⟩,⟨Z1128,Z4968,Z1128,Z1128⟩,⟨(R (R u39 Z2003 39) u47 47),Z5624,(R (R u39 Z2003 39) u47 47),(R (R u39 Z2003 39) u47 47)⟩,⟨(R u120 Z2818 120),Z6562,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z496,(R (R Z4206 u27 27) u91 91),(R (R Z7483 u16 16) u80 80),Z496⟩,⟨Z1349,Z5108,Z1349,Z1349⟩,⟨(R Z2210 u47 47),Z6014,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u124 Z3102 124),(R (R Z6786 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z617 u80 80),Z4387,(R Z7643 u88 88),(R Z617 u80 80)⟩,⟨Z1553,(R (R Z5251 u27 27) u91 91),Z1553,Z1553⟩,⟨(R u109 Z2359 109),Z6204,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,(R (R Z6941 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3756,(R (R Z7296 u16 16) u80 80),Z88⟩,⟨Z996,Z4675,Z996,Z996⟩,⟨(R u36 Z1840 36),Z5458,(R u36 Z1840 36),(R u36 Z1840 36)⟩,⟨(R u49 Z2589 49),Z6424,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z315 39),Z4072,(R (R (R Z7429 u16 16) u80 80) u88 88),(R u39 Z315 39)⟩,⟨Z1174,(R (R Z4996 u27 27) u91 91),Z1174,Z1174⟩,⟨(R u109 Z2110 109),(R (R Z5688 u27 27) u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2895 49),(R Z6598 u128 128),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z512,Z4260,(R Z7509 u88 88),Z512⟩,⟨Z1451,(R (R Z5137 u27 27) u91 91),Z1451,Z1451⟩,⟨Z2235,Z6066,Z2235,Z2235⟩,⟨(R (R Z3237 u47 47) u61 61),Z6811,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z720 u80 80),Z4441,(R (R Z7666 u88 88) u128 128),(R Z720 u80 80)⟩,⟨(R Z1627 u16 16),Z5298,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u47 47),Z6258,(R (R (R Z2459 u16 16) u46 46) u47 47),(R (R (R Z2459 u16 16) u46 46) u47 47)⟩,⟨Z3506,(R Z7015 u128 128),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3795,Z7321,(R u65 Z127 65)⟩,⟨Z1018,Z4916,Z1018,Z1018⟩,⟨(R Z1945 u46 46),(R (R Z5521 u27 27) u91 91),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u120 Z2661 120),(R Z6462 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4118,(R (R Z7446 u16 16) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5057,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2152,Z5801,Z2152,Z2152⟩,⟨Z2982,Z6654,Z2982,Z2982⟩⟩,⟨⟨(R Z562 u91 91),Z4316,(R Z7565 u128 128),(R Z562 u91 91)⟩,⟨(R u93 Z1486 93),Z5194,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u36 Z2257 36),(R (R Z6112 u16 16) u80 80),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3323,Z6833,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4480 u27 27) u91 91),Z7699,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5340 u27 27) u91 91),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3581,(R Z7083 u88 88),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R (R Z7194 u16 16) u80 80),(R u65 Z28 65)⟩,⟨Z928,Z4531,(R Z7765 u128 128),Z928⟩,⟨(R u39 Z1783 39),Z5398,(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u49 Z2524 49),(R (R Z6340 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R (R Z7400 u16 16) u80 80),(R u65 Z232 65)⟩,⟨(R u93 Z1083 93),Z4951,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1975,(R (R Z5591 u27 27) u91 91),Z1975,Z1975⟩,⟨(R u120 Z2764 120),Z6534,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z471,Z4164,(R (R Z7468 u16 16) u80 80),Z471⟩,⟨Z1328,Z5087,Z1328,Z1328⟩,⟨Z2185,Z5986,Z2185,Z2185⟩,⟨(R u124 Z3081 124),Z6769,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z595,Z4366,Z7612,Z595⟩,⟨(R u29 Z1506 29),Z5224,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2318 109),Z6164,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3427,(R Z6868 u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,Z7239,(R u1 Z45 1)⟩,⟨(R Z983 u91 91),Z4603,(R Z7814 u128 128),(R Z983 u91 91)⟩,⟨(R u36 Z1828 36),Z5436,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2556 113),Z6394,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u72 Z284 72),Z4050,(R (R Z7416 u16 16) u80 80),(R u72 Z284 72)⟩,⟨(R Z1143 u88 88),Z4974,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 (R u36 Z2035 36) 39),Z5642,(R u39 (R u36 Z2035 36) 39),(R u39 (R u36 Z2035 36) 39)⟩,⟨Z2831,Z6574,Z2831,Z2831⟩⟩,⟨⟨Z500,Z4212,(R (R (R Z7487 u16 16) u80 80) u128 128),Z500⟩,⟨Z1356,(R (R Z5115 u27 27) u91 91),Z1356,Z1356⟩,⟨Z2217,Z6024,Z2217,Z2217⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6791 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4403,(R Z7649 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1567 29),Z5259,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2381 u126 126),Z6224,(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3467,(R Z6959 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3761,(R (R Z7300 u16 16) u80 80),(R u1 Z92 1)⟩,⟨Z1000,Z4692,Z1000,Z1000⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5475,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2603 113),Z6434,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u72 Z329 72),Z4078,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),(R u72 Z329 72)⟩,⟨Z1194,Z5005,Z1194,Z1194⟩,⟨(R u109 Z2122 109),(R (R Z5701 u27 27) u91 91),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),Z6606,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z525,Z4272,(R Z7521 u128 128),Z525⟩,⟨(R u124 Z1455 124),Z5143,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨Z2239,Z6076,Z2239,Z2239⟩,⟨(R Z3259 u128 128),(R Z6820 u88 88),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4447,(R (R Z7672 u88 88) u128 128),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1631 u16 16),(R (R Z5315 u27 27) u91 91),(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R Z2482 u128 128),Z6268,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3533,(R (R Z7038 u16 16) u80 80),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z139,Z3813,(R Z7335 u88 88),Z139⟩,⟨Z1025,Z4923,Z1025,Z1025⟩,⟨(R Z1950 u46 46),(R (R Z5527 u27 27) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6470 u88 88),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z4123,(R (R Z7450 u16 16) u80 80),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1254,(R (R Z5061 u27 27) u91 91),Z1254,Z1254⟩,⟨(R Z2159 u46 46),Z5838,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2992,Z6680,Z2992,Z2992⟩⟩,⟨⟨Z567,(R (R Z4322 u27 27) u91 91),(R Z7571 u88 88),Z567⟩,⟨(R u93 Z1490 93),Z5199,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u124 Z2271 124),(R Z6122 u88 88),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3331,Z6841,Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4491 u27 27) u91 91),Z7714,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5351,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2507 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3591,(R Z7107 u88 88),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3618,Z7154,(R u1 Z15 1)⟩,⟨Z905,(R (R Z4510 u27 27) u91 91),(R Z7740 u128 128),Z905⟩,⟨Z1737,(R (R Z5362 u27 27) u91 91),Z1737,Z1737⟩,⟨(R u113 Z2512 113),(R (R Z6316 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u72 Z173 72),Z3830,Z7353,(R u72 Z173 72)⟩,⟨(R Z1036 u88 88),Z4930,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1961,Z5537,Z1961,Z1961⟩,⟨(R u113 Z2719 113),(R (R Z6490 u88 88) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z421 1),Z4134,(R (R Z7455 u16 16) u80 80),(R u1 Z421 1)⟩,⟨(R u93 Z1299 93),Z5068,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,Z5958,Z2171,Z2171⟩,⟨(R Z3020 u60 60),(R Z6719 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z575,Z4333,Z7578,Z575⟩,⟨(R u93 Z1495 93),Z5208,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u124 Z2280 124),Z6132,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3351,Z6849,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R (R Z7199 u16 16) u80 80),(R u65 Z34 65)⟩,⟨Z933,Z4536,(R Z7775 u128 128),Z933⟩,⟨(R Z1815 u100 100),Z5418,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2529 49),Z6350,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z257,Z3876,(R (R Z7405 u16 16) u80 80),Z257⟩,⟨Z1105,Z4957,Z1105,Z1105⟩,⟨(R u39 Z1987 39),Z5601,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R Z2785 u126 126),Z6544,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z483,Z4186,(R (R Z7475 u16 16) u80 80),Z483⟩,⟨Z1336,Z5093,Z1336,Z1336⟩,⟨Z2193,Z5998,Z2193,Z2193⟩,⟨(R u124 Z3092 124),(R (R Z6779 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z607,(R (R Z4374 u27 27) u91 91),(R Z7633 u88 88),Z607⟩,⟨(R u93 Z1527 93),Z5236,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2323 109),Z6184,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3451,(R (R Z6902 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,Z7255,(R u65 Z66 65)⟩,⟨Z989,Z4651,(R Z7831 u128 128),Z989⟩,⟨(R u36 Z1833 36),(R (R Z5445 u27 27) u91 91),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u49 Z2576 49),Z6408,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u72 Z289 72),Z4058,(R (R (R Z7422 u16 16) u80 80) u128 128),(R u72 Z289 72)⟩,⟨Z1148,Z4984,Z1148,Z1148⟩,⟨(R u120 (R u72 Z2076 72) 120),(R (R Z5658 u27 27) u91 91),(R u120 (R u72 Z2076 72) 120),(R u120 (R u72 Z2076 72) 120)⟩,⟨(R u120 Z2878 120),Z6586,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z505,Z4235,Z7495,Z505⟩,⟨Z1424,Z5122,Z1424,Z1424⟩,⟨Z2224,(R (R Z6042 u16 16) u80 80),Z2224,Z2224⟩,⟨(R u62 (R (R Z3182 u46 46) u61 61) 62),Z6799,(R u62 (R (R Z3182 u46 46) u61 61) 62),(R u62 (R (R Z3182 u46 46) u61 61) 62)⟩⟩,⟨⟨(R Z692 u16 16),Z4425,(R Z7654 u88 88),(R Z692 u16 16)⟩,⟨(R u93 Z1583 93),Z5278,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2421 109),Z6242,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3495,Z6987,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3767,(R (R Z7305 u16 16) u80 80),(R u1 Z104 1)⟩,⟨Z1005,Z4907,Z1005,Z1005⟩,⟨(R Z1920 u103 103),Z5494,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2614 113),(R Z6448 u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z4094,(R (R Z7438 u16 16) u80 80),Z343⟩,⟨(R Z1199 u88 88),Z5023,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2139,Z5732,Z2139,Z2139⟩,⟨(R u62 Z2952 62),Z6618,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z545,Z4294,Z7532,Z545⟩,⟨(R u29 Z1468 29),Z5164,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u36 Z2244 36),Z6094,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u62 Z3268 62),(R Z6825 u88 88),(R u62 Z3268 62),(R u62 Z3268 62)⟩⟩,⟨⟨(R Z771 u80 80),Z4466,Z7688,(R Z771 u80 80)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5322,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R (R Z2487 u80 80) u128 128),Z6284,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3546,(R (R Z7072 u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7176 u88 88),(R u65 Z21 65)⟩,⟨Z920,Z4519,(R Z7747 u128 128),Z920⟩,⟨(R Z1760 u100 100),Z5368,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u113 Z2516 113),(R (R Z6322 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z181,Z3849,Z7362,Z181⟩,⟨(R Z1041 u88 88),Z4938,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1967,Z5558,Z1967,Z1967⟩,⟨(R u62 Z2742 62),Z6500,(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4142 u27 27) u91 91),(R (R (R Z7460 u16 16) u80 80) u128 128),(R u65 Z446 65)⟩,⟨Z1311,Z5075,Z1311,Z1311⟩,⟨Z2177,(R (R Z5970 u16 16) u80 80),Z2177,Z2177⟩,⟨(R u124 Z3030 124),(R (R Z6749 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z585,Z4343,(R Z7587 u128 128),Z585⟩,⟨(R u93 Z1499 93),Z5213,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2306 45),Z6142,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3373,Z6856,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3707,Z7213,(R u1 Z38 1)⟩,⟨(R Z958 u27 27),Z4594,(R Z7790 u128 128),(R Z958 u27 27)⟩,⟨(R u36 Z1821 36),Z5424,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2549 113),Z6366,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3880,(R (R Z7409 u16 16) u80 80),(R Z268 u8 8)⟩,⟨Z1114,Z4965,Z1114,Z1114⟩,⟨(R (R u39 Z1999 39) u47 47),Z5618,(R (R u39 Z1999 39) u47 47),(R (R u39 Z1999 39) u47 47)⟩,⟨(R u39 Z2807 39),Z6552,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z491,Z4195,(R (R Z7480 u16 16) u80 80),Z491⟩,⟨Z1346,(R (R Z5103 u27 27) u91 91),Z1346,Z1346⟩,⟨Z2203,Z6006,Z2203,Z2203⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z6783 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z614 u80 80),Z4380,(R Z7637 u88 88),(R Z614 u80 80)⟩,⟨(R u93 Z1532 93),Z5246,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2328 109),Z6198,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3456,(R (R Z6936 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z7281,(R u65 Z70 65)⟩,⟨Z993,Z4670,Z993,Z993⟩,⟨(R u36 Z1837 36),(R (R Z5453 u27 27) u91 91),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u49 Z2586 49),Z6416,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z293,Z4066,(R (R (R Z7426 u16 16) u80 80) u88 88),Z293⟩,⟨Z1158,(R (R Z4991 u27 27) u91 91),Z1158,Z1158⟩,⟨(R u45 Z2095 45),(R (R Z5675 u27 27) u91 91),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),Z6594,(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z509,Z4254,(R Z7503 u88 88),Z509⟩,⟨(R (R Z1437 u27 27) u60 60),(R (R Z5131 u27 27) u91 91),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨Z2231,Z6058,Z2231,Z2231⟩,⟨(R (R Z3232 u47 47) u61 61),Z6807,(R (R Z3232 u47 47) u61 61),(R (R Z3232 u47 47) u61 61)⟩⟩,⟨⟨Z714,Z4433,(R Z7660 u88 88),Z714⟩,⟨(R Z1604 u91 91),Z5292,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2456 u46 46) u47 47),Z6252,(R (R Z2456 u46 46) u47 47),(R (R Z2456 u46 46) u47 47)⟩,⟨Z3501,Z7002,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3774,Z7309,(R u65 Z118 65)⟩,⟨Z1009,Z4912,Z1009,Z1009⟩,⟨Z1937,Z5510,Z1937,Z1937⟩,⟨Z2628,(R Z6456 u88 88),Z2628,Z2628⟩⟩,⟨⟨(R u72 Z386 72),Z4102,(R (R (R Z7443 u16 16) u80 80) u128 128),(R u72 Z386 72)⟩,⟨Z1206,Z5041,Z1206,Z1206⟩,⟨Z2146,Z5742,Z2146,Z2146⟩,⟨(R Z2970 u60 60),Z6636,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z559 u91 91),Z4313,Z7548,(R Z559 u91 91)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5182,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u36 Z2251 36),Z6108,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3318,Z6829,Z3318,Z3318⟩⟩,⟨⟨Z776,(R (R Z4472 u27 27) u91 91),Z7695,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5331,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2495 49),(R (R Z6298 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3555,(R (R Z7078 u16 16) u80 80),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3671,(R (R Z7191 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z924,Z4528,(R Z7753 u128 128),Z924⟩,⟨Z1765,Z5385,Z1765,Z1765⟩,⟨(R u113 Z2520 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3855,(R Z7382 u128 128),(R u1 Z201 1)⟩,⟨(R u93 Z1076 93),Z4945,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1972,Z5580,Z1972,Z1972⟩,⟨(R u62 Z2754 62),Z6520,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z460,Z4155,(R (R Z7464 u16 16) u80 80),Z460⟩,⟨Z1322,Z5081,Z1322,Z1322⟩,⟨Z2182,Z5980,Z2182,Z2182⟩,⟨Z3042,(R Z6763 u128 128),Z3042,Z3042⟩⟩,⟨⟨(R Z591 u16 16),Z4350,(R Z7604 u128 128),(R Z591 u16 16)⟩,⟨(R u29 Z1503 29),Z5221,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2315 109),Z6150,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,Z6861,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3715,(R Z7231 u88 88),(R u1 Z42 1)⟩,⟨Z968,Z4599,Z7799,Z968⟩,⟨(R u36 Z1825 36),(R (R Z5431 u27 27) u91 91),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2553 113),Z6382,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3885,(R (R Z7413 u16 16) u80 80),(R u72 Z277 72)⟩,⟨Z1139,Z4970,Z1139,Z1139⟩,⟨Z2030,Z5633,Z2030,Z2030⟩,⟨(R u120 Z2820 120),(R Z6566 u128 128),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z497,(R (R Z4207 u27 27) u91 91),(R (R Z7484 u16 16) u80 80),Z497⟩,⟨Z1353,Z5109,Z1353,Z1353⟩,⟨(R Z2211 u47 47),Z6016,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R u124 Z3103 124) u128 128),(R (R Z6787 u16 16) u80 80),(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z618,Z4388,(R Z7644 u88 88),Z618⟩,⟨(R u29 Z1555 29),(R (R Z5252 u27 27) u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2360 109),Z6206,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R (R Z6944 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3758,(R (R Z7297 u16 16) u80 80),(R u1 Z89 1)⟩,⟨Z997,Z4676,Z997,Z997⟩,⟨(R u36 Z1842 36),Z5459,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨(R u49 Z2590 49),Z6426,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z4074 u27 27) u91 91),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u39 Z318 39)⟩,⟨Z1187,(R (R Z4997 u27 27) u91 91),Z1187,Z1187⟩,⟨(R u109 Z2115 109),(R (R Z5692 u27 27) u91 91),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2901 49),(R Z6600 u128 128),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z513,Z4262,(R Z7510 u88 88),Z513⟩,⟨(R u124 Z1452 124),Z5139,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2236,Z6068,Z2236,Z2236⟩,⟨Z3254,(R Z6817 u128 128),Z3254,Z3254⟩⟩,⟨⟨(R Z721 u80 80),Z4442,(R Z7667 u88 88),(R Z721 u80 80)⟩,⟨Z1628,Z5306,Z1628,Z1628⟩,⟨(R (R Z2461 u16 16) u46 46),Z6260,(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩,⟨Z3512,Z7016,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,Z7325,(R u65 Z128 65)⟩,⟨Z1019,Z4920,Z1019,Z1019⟩,⟨(R Z1946 u46 46),(R (R Z5523 u27 27) u91 91),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u124 Z2663 124),(R Z6464 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4119,(R (R Z7447 u16 16) u80 80),(R (R u72 Z402 72) u88 88)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5058,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2156,Z5802,Z2156,Z2156⟩,⟨(R u124 Z2986 124),Z6658,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z563 u91 91),Z4318,(R Z7567 u88 88),(R Z563 u91 91)⟩,⟨(R u93 Z1487 93),Z5195,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u36 Z2260 36),Z6114,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3325,(R Z6838 u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4486 u27 27) u91 91),Z7705,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5343,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2503 49),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3582,Z7088,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,(R (R Z7195 u16 16) u80 80),(R u65 Z29 65)⟩,⟨Z929,Z4532,(R Z7767 u128 128),Z929⟩,⟨Z1811,Z5402,Z1811,Z1811⟩,⟨(R u49 Z2525 49),(R (R Z6342 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R (R Z7401 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1091,Z4952,Z1091,Z1091⟩,⟨Z1976,(R (R Z5592 u27 27) u91 91),Z1976,Z1976⟩,⟨Z2770,Z6536,Z2770,Z2770⟩⟩,⟨⟨Z472,Z4166,(R (R Z7470 u16 16) u80 80),Z472⟩,⟨Z1330,Z5088,Z1330,Z1330⟩,⟨Z2186,Z5990,Z2186,Z2186⟩,⟨(R u124 Z3082 124),Z6771,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z599,Z4367,Z7614,Z599⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5226,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 Z2319 109),Z6172,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3430,(R Z6873 u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,Z7240,(R u65 Z62 65)⟩,⟨(R Z984 u91 91),Z4604,(R Z7816 u128 128),(R Z984 u91 91)⟩,⟨(R u36 Z1829 36),Z5437,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2557 113),(R Z6398 u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u72 Z285 72),Z4051,(R (R Z7417 u16 16) u80 80),(R u72 Z285 72)⟩,⟨(R Z1144 u88 88),Z4978,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u36 Z2041 36),Z5646,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R Z2839 u103 103),Z6576,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z501,Z4219,(R (R (R Z7488 u16 16) u80 80) u128 128),Z501⟩,⟨Z1357,Z5116,Z1357,Z1357⟩,⟨Z2219,(R Z6026 u128 128),Z2219,Z2219⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6792 u16 16) u80 80) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4417,(R Z7650 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1568 29),Z5261,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2409 109),Z6228,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3488,(R Z6971 u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3762,(R (R Z7301 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1001,Z4706,Z1001,Z1001⟩,⟨(R u45 (R u39 Z1885 39) 45),Z5476,(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2604 113),Z6436,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u72 Z331 72),Z4080,(R (R Z7434 u16 16) u80 80),(R u72 Z331 72)⟩,⟨(R Z1195 u88 88),Z5006,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),Z5718,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2933 113),Z6608,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z536 u27 27),Z4278,Z7522,(R Z536 u27 27)⟩,⟨(R u124 Z1457 124),Z5147,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2240,Z6078,Z2240,Z2240⟩,⟨(R Z3260 u128 128),(R Z6821 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4449,(R Z7675 u88 88),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1632 u16 16),Z5316,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R Z2483 u80 80),Z6270,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3540,(R (R Z7068 u16 16) u80 80),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,Z3814,(R Z7336 u88 88),Z141⟩,⟨Z1029,Z4924,Z1029,Z1029⟩,⟨Z1951,(R (R Z5531 u27 27) u91 91),Z1951,Z1951⟩,⟨Z2681,(R Z6474 u88 88),Z2681,Z2681⟩⟩,⟨⟨Z406,Z4124,(R (R Z7451 u16 16) u80 80),Z406⟩,⟨(R u29 Z1261 29),Z5062,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2161 u46 46),Z5842,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2997 u126 126),Z6696,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z568,Z4325,(R Z7572 u88 88),Z568⟩,⟨(R u93 Z1491 93),Z5201,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2272,(R Z6124 u88 88),Z2272,Z2272⟩,⟨Z3333,Z6842,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4493 u27 27) u91 91),Z7733,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1712,(R (R Z5352 u27 27) u91 91),Z1712,Z1712⟩,⟨(R u113 Z2508 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3595,(R Z7111 u88 88),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R Z7157 u128 128),(R u1 Z18 1)⟩,⟨Z906,(R (R Z4511 u27 27) u91 91),Z7741,Z906⟩,⟨Z1755,Z5364,Z1755,Z1755⟩,⟨(R u113 Z2513 113),(R (R Z6318 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3842,Z7354,Z175⟩,⟨(R Z1037 u88 88),Z4931,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1962,Z5541,Z1962,Z1962⟩,⟨(R u113 Z2720 113),Z6494,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4136,(R (R Z7456 u16 16) u80 80),(R u65 Z434 65)⟩,⟨(R Z1304 u91 91),Z5072,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2173,Z5960,Z2173,Z2173⟩,⟨(R (R Z3023 u27 27) u60 60),(R Z6730 u128 128),(R (R Z3023 u27 27) u60 60),(R (R Z3023 u27 27) u60 60)⟩⟩,⟨⟨Z579,Z4334,Z7580,Z579⟩,⟨(R u93 Z1496 93),Z5209,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u124 Z2284 124),Z6134,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3352,Z6850,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3697,(R (R Z7200 u16 16) u80 80),Z35⟩,⟨Z934,Z4550,Z7776,Z934⟩,⟨(R Z1817 u103 103),(R (R Z5419 u27 27) u91 91),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2530 49),(R Z6354 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z265,Z3877,(R (R Z7406 u16 16) u80 80),Z265⟩,⟨Z1107,Z4959,Z1107,Z1107⟩,⟨(R u39 Z1993 39),Z5602,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2787,Z6546,Z2787,Z2787⟩⟩,⟨⟨Z486,Z4187,(R (R Z7477 u16 16) u80 80),Z486⟩,⟨Z1341,Z5096,Z1341,Z1341⟩,⟨Z2197,Z6000,Z2197,Z2197⟩,⟨(R u124 Z3093 124),(R (R Z6780 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z611,Z4377,(R Z7634 u88 88),Z611⟩,⟨(R u93 Z1528 93),Z5238,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2324 109),Z6192,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3452,(R Z6920 u88 88),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,(R Z7256 u128 128),(R u65 Z67 65)⟩,⟨Z990,Z4652,(R Z7847 u128 128),Z990⟩,⟨(R u36 Z1834 36),(R (R Z5447 u27 27) u91 91),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u49 Z2577 49),Z6410,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z290,Z4062,(R (R (R Z7423 u16 16) u80 80) u88 88),Z290⟩,⟨Z1149,Z4985,Z1149,Z1149⟩,⟨Z2083,(R (R Z5662 u27 27) u91 91),Z2083,Z2083⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),Z6588,(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z506,Z4250,Z7498,Z506⟩,⟨Z1425,Z5126,Z1425,Z1425⟩,⟨Z2225,Z6046,Z2225,Z2225⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),Z6803,(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),Z4426,(R Z7655 u88 88),(R (R Z693 u16 16) u46 46)⟩,⟨(R u93 Z1593 93),Z5279,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2424 109),Z6244,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3496,(R Z6991 u128 128),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3769,(R (R (R Z7306 u16 16) u80 80) u128 128),(R u65 Z115 65)⟩,⟨Z1006,Z4908,Z1006,Z1006⟩,⟨Z1924,Z5498,Z1924,Z1924⟩,⟨(R u113 Z2615 113),(R Z6450 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4095,(R (R Z7439 u16 16) u80 80),(R Z352 u103 103)⟩,⟨Z1200,Z5028,Z1200,Z1200⟩,⟨Z2140,Z5733,Z2140,Z2140⟩,⟨(R u62 Z2953 62),Z6620,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z547,Z4296,Z7533,Z547⟩,⟨(R u29 Z1471 29),Z5173,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2246,(R Z6098 u128 128),Z2246,Z2246⟩,⟨Z3274,(R Z6826 u88 88),Z3274,Z3274⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4469 u27 27) u91 91),Z7689,(R Z772 u80 80)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5326,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2490 49),Z6288,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3547,(R (R Z7073 u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R (R Z7188 u16 16) u80 80),(R u65 Z22 65)⟩,⟨Z921,Z4520,Z7748,Z921⟩,⟨(R Z1761 u100 100),Z5372,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2517 113),(R (R Z6324 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z184 72),Z3850,Z7364,(R u72 Z184 72)⟩,⟨(R u29 Z1044 29),(R (R Z4940 u27 27) u91 91),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1968,Z5566,Z1968,Z1968⟩,⟨(R u62 Z2743 62),Z6504,(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4143 u27 27) u91 91),(R (R Z7461 u16 16) u80 80),(R u65 Z447 65)⟩,⟨Z1316,(R (R Z5076 u27 27) u91 91),Z1316,Z1316⟩,⟨Z2178,(R (R Z5972 u16 16) u80 80),Z2178,Z2178⟩,⟨(R u124 Z3031 124),Z6754,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4344,Z7590,(R Z586 u16 16)⟩,⟨Z1500,Z5215,Z1500,Z1500⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),Z6144,(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3375,Z6857,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3708,Z7225,(R u1 Z39 1)⟩,⟨Z959,Z4595,(R Z7793 u128 128),Z959⟩,⟨(R u36 Z1822 36),Z5425,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2550 113),Z6368,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3881,(R (R (R Z7410 u16 16) u80 80) u128 128),(R Z270 u8 8)⟩,⟨Z1119,Z4966,Z1119,Z1119⟩,⟨(R (R u39 Z2001 39) u47 47),Z5619,(R (R u39 Z2001 39) u47 47),(R (R u39 Z2001 39) u47 47)⟩,⟨(R u120 Z2815 120),Z6554,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z492,Z4196,(R (R Z7481 u16 16) u80 80),Z492⟩,⟨Z1347,Z5104,Z1347,Z1347⟩,⟨Z2205,Z6010,Z2205,Z2205⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R Z6784 u16 16) u80 80),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z615,Z4385,(R Z7640 u88 88),Z615⟩,⟨(R u93 Z1534 93),(R (R Z5247 u27 27) u91 91),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2356 109),Z6200,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3458,(R (R Z6937 u16 16) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R Z7291 u128 128),(R u65 Z71 65)⟩,⟨Z994,Z4671,Z994,Z994⟩,⟨(R u36 Z1838 36),Z5455,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u49 Z2587 49),Z6418,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z298,Z4070,(R (R (R Z7427 u16 16) u80 80) u88 88),Z298⟩,⟨Z1167,(R (R Z4993 u27 27) u91 91),Z1167,Z1167⟩,⟨(R u45 Z2096 45),(R (R Z5679 u27 27) u91 91),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),Z6596,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z510,Z4256,(R Z7505 u88 88),Z510⟩,⟨(R Z1439 u60 60),(R (R Z5132 u27 27) u91 91),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨Z2232,Z6062,Z2232,Z2232⟩,⟨(R (R Z3234 u47 47) u61 61),Z6808,(R (R Z3234 u47 47) u61 61),(R (R Z3234 u47 47) u61 61)⟩⟩,⟨⟨(R Z718 u80 80),Z4434,(R Z7661 u88 88),(R Z718 u80 80)⟩,⟨Z1606,Z5293,Z1606,Z1606⟩,⟨(R (R (R Z2457 u16 16) u46 46) u47 47),Z6254,(R (R (R Z2457 u16 16) u46 46) u47 47),(R (R (R Z2457 u16 16) u46 46) u47 47)⟩,⟨Z3503,(R Z7008 u128 128),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3793,Z7313,(R u65 Z125 65)⟩,⟨Z1013,Z4914,Z1013,Z1013⟩,⟨Z1940,Z5512,Z1940,Z1940⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6458 u88 88),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u72 Z392 72),Z4104,(R (R Z7444 u16 16) u80 80),(R u72 Z392 72)⟩,⟨Z1212,Z5046,Z1212,Z1212⟩,⟨Z2150,Z5746,Z2150,Z2150⟩,⟨(R u124 Z2975 124),Z6640,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z560,Z4314,(R Z7551 u128 128),Z560⟩,⟨(R u93 Z1484 93),Z5186,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u36 Z2253 36),(R (R Z6109 u16 16) u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3319,Z6830,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4477 u27 27) u91 91),(R Z7696 u128 128),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5334,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2496 49),(R (R Z6300 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3559,(R (R Z7080 u16 16) u80 80),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3672,(R (R Z7192 u16 16) u80 80),(R u65 Z26 65)⟩,⟨Z926,Z4529,(R Z7758 u128 128),Z926⟩,⟨(R u39 (R u36 Z1770 36) 39),Z5389,(R u39 (R u36 Z1770 36) 39),(R u39 (R u36 Z1770 36) 39)⟩,⟨(R u113 Z2521 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3857,(R (R Z7398 u16 16) u80 80),(R u65 Z221 65)⟩,⟨(R u93 Z1077 93),Z4946,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1973,(R (R Z5587 u27 27) u91 91),Z1973,Z1973⟩,⟨(R Z2757 u56 56),Z6524,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z465,Z4156,(R (R Z7466 u16 16) u80 80),Z465⟩,⟨Z1323,Z5082,Z1323,Z1323⟩,⟨Z2183,(R Z5982 u88 88),Z2183,Z2183⟩,⟨(R Z3051 u91 91),(R (R Z6764 u16 16) u80 80),(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z593,Z4351,Z7605,Z593⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5222,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2316 109),Z6154,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3417,(R Z6862 u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R (R Z7237 u88 88) u128 128),(R u1 Z43 1)⟩,⟨Z969,Z4600,Z7800,Z969⟩,⟨(R u36 Z1826 36),Z5432,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2554 113),Z6386,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z281,Z3886,(R (R Z7414 u16 16) u80 80),Z281⟩,⟨Z1140,Z4972,Z1140,Z1140⟩,⟨(R u39 (R u36 Z2031 36) 39),Z5637,(R u39 (R u36 Z2031 36) 39),(R u39 (R u36 Z2031 36) 39)⟩,⟨(R u120 Z2822 120),Z6570,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z498,Z4210,(R (R (R Z7485 u16 16) u80 80) u128 128),Z498⟩,⟨Z1354,Z5110,Z1354,Z1354⟩,⟨(R Z2212 u47 47),Z6020,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R u124 Z3104 124) u128 128),(R (R Z6789 u16 16) u80 80),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4399,(R Z7645 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),(R (R Z5253 u27 27) u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2362 109),Z6210,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3464,(R (R (R Z6945 u16 16) u80 80) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3759,(R (R Z7298 u16 16) u80 80),(R u1 Z90 1)⟩,⟨Z998,Z4690,Z998,Z998⟩,⟨(R u36 Z1844 36),Z5463,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u49 Z2591 49),Z6428,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4075 u27 27) u91 91),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u39 Z320 39)⟩,⟨Z1190,(R (R Z5001 u27 27) u91 91),Z1190,Z1190⟩,⟨(R u109 Z2116 109),(R (R Z5693 u27 27) u91 91),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2902 49),Z6602,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z517,(R (R Z4266 u27 27) u91 91),(R (R Z7511 u88 88) u128 128),Z517⟩,⟨Z1453,Z5141,Z1453,Z1453⟩,⟨Z2237,Z6070,Z2237,Z2237⟩,⟨Z3255,(R Z6818 u88 88),Z3255,Z3255⟩⟩,⟨⟨Z722,Z4443,(R Z7668 u88 88),Z722⟩,⟨(R Z1629 u16 16),Z5313,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2466,Z6262,Z2466,Z2466⟩,⟨Z3525,Z7017,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R Z7332 u88 88),(R u65 Z129 65)⟩,⟨Z1023,Z4921,Z1023,Z1023⟩,⟨(R Z1948 u46 46),(R (R Z5525 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6466 u88 88),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z4120,(R (R Z7448 u16 16) u80 80),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R (R Z1226 u8 8) u56 56),Z5059,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2157 u46 46),Z5806,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u124 Z2987 124),Z6662,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z564 u91 91),Z4319,(R Z7568 u88 88),(R Z564 u91 91)⟩,⟨(R u93 Z1488 93),(R (R Z5196 u27 27) u91 91),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2265 u60 60),Z6118,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3327,Z6839,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4487 u27 27) u91 91),Z7706,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5345,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2505 49),(R (R Z6306 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3585,(R Z7095 u88 88),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3680,(R (R Z7196 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z930,Z4533,Z7769,Z930⟩,⟨(R (R Z1812 u100 100) u103 103),Z5403,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u49 Z2526 49),(R (R Z6344 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z244,Z3873,(R (R Z7402 u16 16) u80 80),Z244⟩,⟨Z1095,Z4953,Z1095,Z1095⟩,⟨(R u39 Z1980 39),(R (R Z5593 u27 27) u91 91),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2772 120),Z6538,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z475,Z4167,(R (R Z7472 u16 16) u80 80),Z475⟩,⟨Z1332,Z5089,Z1332,Z1332⟩,⟨Z2187,Z5992,Z2187,Z2187⟩,⟨(R u124 Z3086 124),Z6772,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z600,Z4368,(R Z7617 u128 128),Z600⟩,⟨(R u29 Z1508 29),Z5230,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2320 109),(R (R Z6173 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3432,(R Z6877 u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,Z7245,(R u65 Z63 65)⟩,⟨Z985,Z4618,Z7818,Z985⟩,⟨(R u36 Z1830 36),Z5438,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2558 113),(R Z6402 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u72 Z286 72),Z4053,(R (R Z7419 u16 16) u80 80),(R u72 Z286 72)⟩,⟨(R Z1145 u88 88),(R (R Z4979 u27 27) u91 91),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u120 Z2070 120),(R (R Z5654 u27 27) u91 91),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2867 120),Z6578,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z502,Z4227,(R Z7489 u88 88),Z502⟩,⟨Z1358,Z5118,Z1358,Z1358⟩,⟨Z2220,Z6030,Z2220,Z2220⟩,⟨(R u62 Z3169 62),Z6793,(R u62 Z3169 62),(R u62 Z3169 62)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4418,(R (R Z7651 u88 88) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1569 29),Z5262,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2411 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3489,(R Z6975 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R (R Z7302 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z1002,Z4904,Z1002,Z1002⟩,⟨(R u45 (R u39 Z1886 39) 45),Z5480,(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2605 113),Z6438,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u72 Z332 72),Z4086,(R (R Z7435 u16 16) u80 80),(R u72 Z332 72)⟩,⟨(R Z1196 u88 88),Z5007,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2133,Z5719,Z2133,Z2133⟩,⟨(R u113 Z2934 113),Z6610,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,Z4280,Z7524,Z539⟩,⟨(R u124 Z1458 124),Z5158,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨Z2241,Z6082,Z2241,Z2241⟩,⟨(R Z3261 u128 128),(R Z6822 u88 88),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4450,(R (R Z7677 u88 88) u128 128),(R (R Z748 u16 16) u47 47)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5318,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6272,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3542,(R (R Z7069 u16 16) u80 80),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3816,(R Z7338 u88 88),(R u36 Z161 36)⟩,⟨Z1030,(R (R Z4925 u27 27) u91 91),Z1030,Z1030⟩,⟨Z1954,Z5533,Z1954,Z1954⟩,⟨(R u49 Z2682 49),(R Z6478 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4130,(R (R (R Z7452 u16 16) u80 80) u128 128),(R u1 Z408 1)⟩,⟨(R Z1278 u27 27),Z5064,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2164,Z5846,Z2164,Z2164⟩,⟨Z2999,Z6704,Z2999,Z2999⟩⟩,⟨⟨Z569,Z4326,(R Z7573 u88 88),Z569⟩,⟨(R u93 Z1492 93),Z5202,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u124 Z2274 124),Z6126,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3335,Z6846,Z3335,Z3335⟩⟩,⟨⟨Z883,(R (R Z4494 u27 27) u91 91),Z7734,Z883⟩,⟨(R u36 Z1723 36),(R (R Z5354 u27 27) u91 91),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u113 Z2509 113),(R (R Z6312 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3613,(R Z7136 u128 128),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R (R Z7173 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z907,(R (R Z4512 u27 27) u91 91),Z7742,Z907⟩,⟨Z1756,Z5366,Z1756,Z1756⟩,⟨(R u113 Z2514 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u72 Z178 72),Z3843,Z7356,(R u72 Z178 72)⟩,⟨(R Z1038 u88 88),Z4936,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1963,Z5552,Z1963,Z1963⟩,⟨Z2731,Z6496,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z440 65),Z4137,(R (R Z7457 u16 16) u80 80),(R u65 Z440 65)⟩,⟨Z1307,Z5073,Z1307,Z1307⟩,⟨Z2175,Z5962,Z2175,Z2175⟩,⟨(R u124 Z3026 124),(R Z6736 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z580,Z4336,Z7581,Z580⟩,⟨(R u93 Z1497 93),(R (R Z5210 u27 27) u91 91),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u124 Z2287 124),Z6136,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3355,Z6854,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3704,(R (R (R Z7201 u16 16) u80 80) u128 128),(R u1 Z36 1)⟩,⟨Z936,Z4551,(R Z7781 u128 128),Z936⟩,⟨(R u36 Z1819 36),Z5420,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u49 Z2531 49),Z6358,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z266,Z3878,(R (R Z7407 u16 16) u80 80),Z266⟩,⟨Z1108,Z4960,Z1108,Z1108⟩,⟨(R u39 Z1996 39),Z5603,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u39 Z2801 39),Z6548,(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z488,Z4190,(R (R (R Z7478 u16 16) u80 80) u128 128),Z488⟩,⟨Z1344,Z5097,Z1344,Z1344⟩,⟨Z2198,Z6002,Z2198,Z2198⟩,⟨(R u124 Z3094 124),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4378,(R Z7635 u88 88),(R Z612 u80 80)⟩,⟨(R u93 Z1529 93),Z5240,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2325 109),Z6194,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3454,(R (R Z6932 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7257,(R u65 Z68 65)⟩,⟨Z991,Z4655,Z991,Z991⟩,⟨(R u36 Z1835 36),(R (R Z5448 u27 27) u91 91),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u49 Z2578 49),Z6412,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z291,Z4064,(R (R (R Z7424 u16 16) u80 80) u88 88),Z291⟩,⟨Z1154,Z4986,Z1154,Z1154⟩,⟨(R u45 Z2084 45),(R (R Z5673 u27 27) u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6590,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z507,Z4251,(R Z7500 u128 128),Z507⟩,⟨Z1427,(R (R Z5127 u27 27) u91 91),Z1427,Z1427⟩,⟨Z2229,Z6050,Z2229,Z2229⟩,⟨Z3211,(R Z6805 u128 128),Z3211,Z3211⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4427,(R Z7657 u88 88),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1594 93),Z5280,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2435,(R Z6246 u88 88),Z2435,Z2435⟩,⟨Z3498,Z6992,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,Z7307,(R u65 Z116 65)⟩,⟨Z1007,(R (R Z4909 u27 27) u91 91),Z1007,Z1007⟩,⟨Z1934,Z5502,Z1934,Z1934⟩,⟨(R u113 Z2616 113),(R Z6452 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u72 Z380 72),Z4099,(R (R Z7440 u16 16) u80 80),(R u72 Z380 72)⟩,⟨Z1202,Z5036,Z1202,Z1202⟩,⟨Z2144,Z5737,Z2144,Z2144⟩,⟨(R u62 Z2963 62),Z6630,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z551,Z4310,(R Z7538 u128 128),Z551⟩,⟨(R u29 Z1473 29),Z5177,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u36 Z2247 36),Z6102,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u62 Z3280 62),(R Z6827 u88 88),(R u62 Z3280 62),(R u62 Z3280 62)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4470 u27 27) u91 91),Z7690,(R Z773 u80 80)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z5328 u27 27) u91 91),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2493 49),(R (R Z6293 u16 16) u80 80),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3550,(R (R Z7074 u16 16) u80 80),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R (R Z7189 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z922,Z4526,Z7749,Z922⟩,⟨(R Z1762 u100 100),Z5383,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2518 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z191 u100 100),Z3852,Z7371,(R Z191 u100 100)⟩,⟨Z1065,Z4941,Z1065,Z1065⟩,⟨Z1969,Z5567,Z1969,Z1969⟩,⟨(R u62 Z2751 62),Z6508,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨Z455,Z4146,(R (R Z7462 u16 16) u80 80),Z455⟩,⟨Z1317,Z5077,Z1317,Z1317⟩,⟨Z2179,Z5974,Z2179,Z2179⟩,⟨(R u124 Z3033 124),Z6755,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4347,Z7591,(R Z588 u16 16)⟩,⟨(R u29 Z1501 29),Z5216,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2313 109),Z6146,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3378,Z6858,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3710,(R Z7227 u88 88),(R u1 Z40 1)⟩,⟨(R Z960 u27 27),Z4596,(R Z7795 u128 128),(R Z960 u27 27)⟩,⟨(R u36 Z1823 36),Z5426,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2551 113),Z6374,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3882,(R (R (R Z7411 u16 16) u80 80) u88 88),(R u72 Z275 72)⟩,⟨Z1120,(R (R Z4967 u27 27) u91 91),Z1120,Z1120⟩,⟨(R (R u39 Z2002 39) u47 47),Z5620,(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,⟨(R u120 Z2817 120),Z6560,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z495,Z4203,(R (R (R Z7482 u16 16) u80 80) u128 128),Z495⟩,⟨Z1348,Z5106,Z1348,Z1348⟩,⟨Z2209,Z6012,Z2209,Z2209⟩,⟨(R (R u124 Z3101 124) u128 128),(R (R Z6785 u16 16) u80 80),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z616 u80 80),Z4386,(R (R Z7642 u88 88) u128 128),(R Z616 u80 80)⟩,⟨(R Z1552 u126 126),(R (R Z5249 u27 27) u91 91),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2357 109),Z6202,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3460,(R (R Z6938 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z87,Z3741,(R (R (R Z7295 u16 16) u80 80) u88 88),Z87⟩,⟨Z995,Z4672,Z995,Z995⟩,⟨(R u36 Z1839 36),Z5457,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u49 Z2588 49),Z6420,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z300,Z4071,(R (R (R Z7428 u16 16) u80 80) u88 88),Z300⟩,⟨Z1172,(R (R Z4995 u27 27) u91 91),Z1172,Z1172⟩,⟨Z2107,(R (R Z5687 u27 27) u91 91),Z2107,Z2107⟩,⟨Z2893,(R Z6597 u128 128),Z2893,Z2893⟩⟩,⟨⟨Z511,Z4258,(R Z7506 u88 88),Z511⟩,⟨Z1450,(R (R Z5133 u27 27) u91 91),Z1450,Z1450⟩,⟨Z2233,Z6064,Z2233,Z2233⟩,⟨(R (R Z3235 u47 47) u61 61),Z6810,(R (R Z3235 u47 47) u61 61),(R (R Z3235 u47 47) u61 61)⟩⟩,⟨⟨(R Z719 u80 80),Z4435,(R Z7665 u88 88),(R Z719 u80 80)⟩,⟨Z1624,Z5297,Z1624,Z1624⟩,⟨(R (R (R Z2458 u16 16) u46 46) u47 47),Z6256,(R (R (R Z2458 u16 16) u46 46) u47 47),(R (R (R Z2458 u16 16) u46 46) u47 47)⟩,⟨Z3505,Z7009,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,Z7314,(R u65 Z126 65)⟩,⟨Z1017,Z4915,Z1017,Z1017⟩,⟨Z1943,Z5516,Z1943,Z1943⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6460 u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4117,(R (R Z7445 u16 16) u80 80),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨(R Z1223 u56 56),Z5050,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2151,Z5797,Z2151,Z2151⟩,⟨(R u124 Z2976 124),Z6648,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z561 u91 91),Z4315,(R Z7556 u128 128),(R Z561 u91 91)⟩,⟨(R u93 Z1485 93),Z5193,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2255,(R (R Z6110 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3320,Z6831,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4479 u27 27) u91 91),Z7697,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5335,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2497 49),(R (R (R Z6301 u16 16) u80 80) u88 88),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3566,(R (R (R Z7081 u16 16) u80 80) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3674,(R (R Z7193 u16 16) u80 80),(R u65 Z27 65)⟩,⟨Z927,Z4530,(R Z7762 u128 128),Z927⟩,⟨(R u39 Z1782 39),Z5397,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u49 Z2523 49),(R (R Z6336 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R (R (R Z7399 u16 16) u80 80) u88 88),(R u65 Z227 65)⟩,⟨(R u93 Z1082 93),Z4947,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1974,(R (R Z5589 u27 27) u91 91),Z1974,Z1974⟩,⟨(R u120 Z2763 120),Z6528,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z466,Z4162,(R (R (R Z7467 u16 16) u80 80) u128 128),Z466⟩,⟨Z1327,Z5083,Z1327,Z1327⟩,⟨Z2184,(R Z5984 u88 88),Z2184,Z2184⟩,⟨(R u124 Z3080 124),(R Z6767 u88 88),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z594,Z4352,(R Z7611 u128 128),Z594⟩,⟨(R u29 Z1505 29),(R (R Z5223 u27 27) u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2317 109),Z6156,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3420,Z6863,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3718,Z7238,(R u1 Z44 1)⟩,⟨Z981,Z4602,(R Z7802 u128 128),Z981⟩,⟨(R u36 Z1827 36),Z5434,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2555 113),Z6390,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z282,Z3954,(R (R Z7415 u16 16) u80 80),Z282⟩,⟨(R Z1142 u88 88),Z4973,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z2032 39),Z5638,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2828,Z6572,Z2828,Z2828⟩⟩,⟨⟨Z499,Z4211,(R (R Z7486 u16 16) u80 80),Z499⟩,⟨Z1355,Z5114,Z1355,Z1355⟩,⟨(R Z2214 u47 47),Z6022,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6790 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4402,(R Z7646 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1557 29),(R (R Z5257 u27 27) u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2364 109),Z6222,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3465,(R Z6947 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3760,(R (R Z7299 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z999,Z4691,Z999,Z999⟩,⟨Z1871,Z5474,Z1871,Z1871⟩,⟨(R u113 Z2602 113),Z6430,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u72 Z328 72),Z4077,(R (R (R Z7432 u16 16) u80 80) u88 88),(R u72 Z328 72)⟩,⟨Z1193,Z5003,Z1193,Z1193⟩,⟨(R u109 Z2121 109),(R (R Z5697 u27 27) u91 91),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2907 49),Z6604,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z519,(R (R Z4268 u27 27) u91 91),Z7516,Z519⟩,⟨(R u124 Z1454 124),Z5142,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2238,Z6074,Z2238,Z2238⟩,⟨(R Z3258 u128 128),(R Z6819 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z724,Z4445,(R Z7669 u88 88),Z724⟩,⟨(R Z1630 u16 16),Z5314,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨Z2472,Z6264,Z2472,Z2472⟩,⟨Z3531,(R Z7021 u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R Z7333 u88 88),(R u65 Z130 65)⟩,⟨Z1024,Z4922,Z1024,Z1024⟩,⟨(R Z1949 u46 46),(R (R Z5526 u27 27) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2667 120),(R Z6468 u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z4122,(R (R Z7449 u16 16) u80 80),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5060,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R Z2158 u46 46),Z5810,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u124 Z2988 124),Z6674,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z565,Z4320,(R Z7570 u88 88),Z565⟩,⟨(R u93 Z1489 93),Z5197,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2269,Z6120,Z2269,Z2269⟩,⟨Z3328,Z6840,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4490 u27 27) u91 91),(R Z7711 u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5347,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3589,Z7100,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3682,(R (R Z7197 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z931,Z4534,Z7770,Z931⟩,⟨(R (R Z1813 u100 100) u103 103),Z5407,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u49 Z2527 49),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z247,Z3874,(R (R Z7403 u16 16) u80 80),Z247⟩,⟨Z1098,(R (R Z4954 u27 27) u91 91),Z1098,Z1098⟩,⟨(R u39 Z1983 39),(R (R Z5597 u27 27) u91 91),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2773 120),Z6540,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z477,Z4168,(R (R (R Z7473 u16 16) u80 80) u128 128),Z477⟩,⟨Z1333,(R (R Z5090 u27 27) u91 91),Z1333,Z1333⟩,⟨Z2188,Z5994,Z2188,Z2188⟩,⟨(R u124 Z3087 124),Z6773,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z605,Z4369,(R Z7622 u128 128),Z605⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5234,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u109 Z2321 109),Z6178,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3433,(R Z6880 u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3726,Z7248,(R u65 Z64 65)⟩,⟨(R Z986 u91 91),Z4619,(R Z7826 u128 128),(R Z986 u91 91)⟩,⟨(R u36 Z1831 36),Z5442,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2574,(R Z6404 u88 88),Z2574,Z2574⟩⟩,⟨⟨(R u72 Z287 72),Z4054,(R (R Z7420 u16 16) u80 80),(R u72 Z287 72)⟩,⟨Z1146,Z4980,Z1146,Z1146⟩,⟨(R u72 Z2071 72),(R (R Z5656 u27 27) u91 91),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u120 Z2869 120),Z6580,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z503,Z4231,Z7490,Z503⟩,⟨Z1359,Z5120,Z1359,Z1359⟩,⟨Z2222,Z6034,Z2222,Z2222⟩,⟨(R u62 (R (R Z3179 u46 46) u61 61) 62),(R Z6794 u88 88),(R u62 (R (R Z3179 u46 46) u61 61) 62),(R u62 (R (R Z3179 u46 46) u61 61) 62)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4419,(R Z7652 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5263,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2412 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3491,(R Z6977 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3764,(R (R Z7303 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1003,Z4905,Z1003,Z1003⟩,⟨(R u109 Z1905 109),Z5489,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2612 113),Z6440,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z334 72),Z4087,(R (R Z7436 u16 16) u80 80),(R u72 Z334 72)⟩,⟨(R Z1197 u88 88),Z5011,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨Z2942,Z6614,Z2942,Z2942⟩⟩,⟨⟨Z542,Z4286,Z7525,Z542⟩,⟨(R u124 Z1459 124),Z5159,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨Z2242,Z6086,Z2242,Z2242⟩,⟨Z3263,(R Z6823 u88 88),Z3263,Z3263⟩⟩,⟨⟨(R Z750 u47 47),Z4451,(R (R Z7686 u88 88) u128 128),(R Z750 u47 47)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5320,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R (R Z2485 u80 80) u128 128),Z6278,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3543,(R (R (R Z7070 u16 16) u80 80) u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3817,(R Z7340 u88 88),(R Z162 u8 8)⟩,⟨Z1031,Z4926,Z1031,Z1031⟩,⟨Z1956,Z5535,Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R Z6482 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4131,(R (R Z7453 u16 16) u80 80),(R u1 Z415 1)⟩,⟨(R u93 Z1286 93),Z5066,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2166,Z5856,Z2166,Z2166⟩,⟨Z3011,(R Z6710 u128 128),Z3011,Z3011⟩⟩,⟨⟨Z573,Z4327,(R Z7575 u88 88),Z573⟩,⟨(R u93 Z1493 93),Z5203,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2275,Z6128,Z2275,Z2275⟩,⟨Z3337,(R Z6847 u128 128),Z3337,Z3337⟩⟩,⟨⟨Z894,(R (R Z4495 u27 27) u91 91),Z7735,Z894⟩,⟨Z1729,(R (R Z5357 u27 27) u91 91),Z1729,Z1729⟩,⟨(R u113 Z2510 113),(R (R Z6313 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3614,Z7145,Z3614,Z3614⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38474 ok38474)
