import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s32407 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819744752043212816) (lf 9003056034351061729318) (lf 57349)) (node (lf 1368103) (lf 9298167898639304491024) (lf 1368103) (lf 1368103)) (node (lf 130855844003982) (lf 105565330604086) (lf 130855844003982) (lf 130855844003982)) (node (lf 134705544077493) (lf 1098986071620747332) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 747680011046158471) (lf 116559507521571) (lf 140753863868486) (lf 747680011046158471)) (node (lf 1071961176664260750) (lf 17046929534) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 2056403) (lf 9372062998708729348180) (lf 2056403) (lf 2056403)) (node (lf 141304224719085) (lf 140754334679156) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745353871) (lf 14362632268) (lf 11745353871) (lf 11745353871)) (node (lf 499739) (lf 1144009974139043886) (lf 499739) (lf 499739)) (node (lf 1990819) (lf 1130537656284774412) (lf 1990819) (lf 1990819)) (node (lf 3490079) (lf 936826793187803150) (lf 3490079) (lf 3490079))) (node (node (lf 118209782145171) (lf 900812294115098640) (lf 118209782145171) (lf 118209782145171)) (node (lf 117111478853765) (lf 11543347244) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906726059) (lf 1130511269615927332) (lf 15906726059) (lf 15906726059)) (node (lf 3539291) (lf 882787996242837526) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1138823) (lf 13087604892) (lf 1062963868517138488) (lf 1138823)) (node (lf 8486285992611741450374) (lf 100066833694774) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14430150867) (lf 9150485886046581620800) (lf 14430150867) (lf 14430150867)) (node (lf 140204444672183) (lf 134150821412934) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 110510650499205) (lf 107213927055404) (lf 9076861061328427384936) (lf 110510650499205)) (node (lf 12282388627) (lf 6641611579735509680158) (lf 12282388627) (lf 12282388627)) (node (lf 14832803997) (lf 738675560167014408) (lf 14832803997) (lf 14832803997)) (node (lf 9445881521099733975230) (lf 140746615619592) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 114908697059465) (lf 1144030866671910996) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362575925) (lf 109962437689416) (lf 4362575925) (lf 4362575925)) (node (lf 15638241445) (lf 1130531059349127182) (lf 15638241445) (lf 15638241445)) (node (lf 3211569) (lf 7674584206371291693076) (lf 3211569) (lf 3211569))) (node (node (lf 14832345229) (lf 7084333429808762830864) (lf 14832345229) (lf 14832345229)) (node (lf 40136939708425) (lf 9150395804158429397038) (lf 40136939708425) (lf 40136939708425)) (node (lf 1135037413930598572) (lf 140754334023716) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3342697) (lf 1153055655092715542) (lf 3342697) (lf 3342697)))) (node (node (node (lf 4630618117) (lf 107213659291678) (lf 1098986069003124804) (lf 4630618117)) (node (lf 11611234443) (lf 117659422392366) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269653364884) (lf 139650862661696) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9372058511608756486326) (lf 1130537660848177232) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 13624270987) (lf 98961147322420) (lf 13624270987) (lf 13624270987)) (node (lf 134152566751380) (lf 105563719991326) (lf 134152566751380) (lf 134152566751380)) (node (lf 1843297) (lf 1062934733338279944) (lf 1843297) (lf 1843297)) (node (lf 1157563659344150720) (lf 1044909887320686600) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1243022085866012676) (lf 17046683715) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 12953575607) (lf 15033761888) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 81372115566612) (lf 7986798631) (lf 7986798631)) (node (lf 3440961) (lf 1044916484390305812) (lf 3440961) (lf 3440961))) (node (node (lf 1286289) (lf 963870385479532560) (lf 1286289) (lf 1286289)) (node (lf 57730333745161) (lf 1135002771931103278) (lf 57730333745161) (lf 57730333745161)) (node (lf 111830139851395719213236274) (lf 1130538757541249062) (lf 111830139851395719213236274) (lf 111830139851395719213236274)) (node (lf 3252619) (lf 140748494782500) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 13087522846) (lf 1153051260133146692) (lf 1006706695)) (node (lf 95119165653132) (lf 954873082634993736) (lf 95119165653132) (lf 95119165653132)) (node (lf 1549304248486494280) (lf 1117009263874179148) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 140754200477940) (lf 1099005862830047336) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 774704907479523466) (lf 13087801408) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 135801968320663) (lf 138549069316126) (lf 135801968320663) (lf 135801968320663)) (node (lf 843811) (lf 747682759690207244) (lf 843811) (lf 843811)) (node (lf 3227913) (lf 140746884055052) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 756691608480759824) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 128108608430249) (lf 1130511268676403222) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162443) (lf 738672808166719510) (lf 3162443) (lf 3162443))) (node (node (lf 10773132750418740527108) (lf 109960827043856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 59928820162635) (lf 105565196386356) (lf 59928820162635) (lf 59928820162635)) (node (lf 112434528969722038816768052) (lf 138005219033144) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3408255) (lf 1098969576328593446) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 90119) (lf 954870333050617872) (lf 107756837699640) (lf 90119)) (node (lf 10847144912192639614982) (lf 139647641436176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1712209) (lf 963880283634466870) (lf 1712209) (lf 1712209)) (node (lf 9150688575524852891828) (lf 140750642962500) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 9740205138888510980100) (lf 1376419) (lf 1098992666073038928) (lf 9740205138888510980100)) (node (lf 4362461201) (lf 783718704742776862) (lf 4362461201) (lf 4362461201)) (node (lf 9224371956932425629850) (lf 17047404670) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153060609606975724) (lf 1152998479547695112) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1140973581) (lf 622659) (lf 1140973581) (lf 1140973581)) (node (lf 94905178124558540946620442) (lf 98967321411636) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 7852597349) (lf 698139315632504846) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 936826793724870670) (lf 3227941) (lf 3227941))) (node (node (lf 1237141) (lf 1116985076229275664) (lf 1237141) (lf 1237141)) (node (lf 1026930679425286276) (lf 9150539918246993887276) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1941613) (lf 137999715860516) (lf 1941613) (lf 1941613)) (node (lf 3440993) (lf 1062931982679851030) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204363) (lf 107214061928494) (lf 129749620555832) (lf 1204363)) (node (lf 128104447402149) (lf 14362673308) (lf 128104447402149) (lf 128104447402149)) (node (lf 1744981) (lf 1116998268757835840) (lf 1744981) (lf 1744981)) (node (lf 140204310421719) (lf 17180442651) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 11342585993) (lf 1144021519279570988) (lf 9076897092324469669996) (lf 11342585993)) (node (lf 1482805) (lf 9150368773764572102686) (lf 1482805) (lf 1482805)) (node (lf 8523620447) (lf 85221278416904) (lf 8523620447) (lf 8523620447)) (node (lf 141304359002337) (lf 8560172030501967134728) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14026940557) (lf 1753283) (lf 14026940557) (lf 14026940557)) (node (lf 8389107765) (lf 1117002670025932872) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 1098963530759962638) (lf 16443547845) (lf 16443547845)) (node (lf 3391797) (lf 747678907909849108) (lf 3391797) (lf 3391797))) (node (node (lf 10551960965571011592206) (lf 6715425569931664982032) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57730333745223) (lf 100067235512366) (lf 57730333745223) (lf 57730333745223)) (node (lf 1648378493627318318) (lf 91269867552806) (lf 1648378493627318318) (lf 1648378493627318318)) (node (lf 3162479) (lf 90164651556900) (lf 3162479) (lf 3162479)))) (node (node (node (lf 9463472261) (lf 819741998096760862) (lf 8560226106682844512324) (lf 9463472261)) (node (lf 15771984011) (lf 864791194482769974) (lf 15771984011) (lf 15771984011)) (node (lf 135804116164759) (lf 954873077803089992) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440295513) (lf 138004279394392) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 9887652990688889487364) (lf 900827140072210486) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 31339772796951) (lf 954849988058906654) (lf 31339772796951) (lf 31339772796951)) (node (lf 1585320401457315920) (lf 1130537656016338952) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3219847) (lf 1153051256106614792) (lf 3219847) (lf 3219847))) (node (node (lf 14295408787) (lf 1144052852273938499) (lf 14295408787) (lf 14295408787)) (node (lf 12819292335) (lf 17047027838) (lf 12819292335) (lf 12819292335)) (node (lf 15638257831) (lf 1062934734143586324) (lf 15638257831) (lf 15638257831)) (node (lf 3178821) (lf 9002947938064399990804) (lf 3178821) (lf 3178821))) (node (node (lf 1843345) (lf 9297978747454954586128) (lf 1843345) (lf 1843345)) (node (lf 128107132035209) (lf 9371900848231422787630) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577880243) (lf 138001863180344) (lf 16577880243) (lf 16577880243)) (node (lf 3424633) (lf 9002947946860493013028) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1543626759) (lf 1135014319085289502) (lf 1098992666072973382) (lf 1543626759)) (node (lf 129753983254668) (lf 1144024266984898632) (lf 129753983254668) (lf 129753983254668)) (node (lf 778315) (lf 15033172044) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 140754334580840) (lf 1024123) (lf 1024123))) (node (node (lf 17043571204103) (lf 109964249628744) (lf 17043571204103) (lf 17043571204103)) (node (lf 1107986125593821334) (lf 783720904437121068) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1925349) (lf 1130511268005314572) (lf 1925349) (lf 1925349)) (node (lf 3195149) (lf 936825694213242892) (lf 3195149) (lf 3195149))) (node (node (lf 1252017190627065862) (lf 7379409277394614468624) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1614019) (lf 9150404810258172526636) (lf 1614019) (lf 1614019)) (node (lf 136904835670185) (lf 1044920335768289302) (lf 136904835670185) (lf 136904835670185)) (node (lf 3178833) (lf 747680005273993238) (lf 3178833) (lf 3178833))) (node (node (lf 88255274414894044026257412) (lf 954842291477512208) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551661581) (lf 9150485879449511854132) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104664576213) (lf 107762541969476) (lf 139104664576213) (lf 139104664576213)) (node (lf 89620667826192) (lf 882796792335859750) (lf 89620667826192) (lf 89620667826192))))) (node (node (node (node (lf 286739) (lf 10939924496) (lf 140750642249784) (lf 286739)) (node (lf 100616656707719) (lf 92369581211678) (lf 100616656707719) (lf 100616656707719)) (node (lf 53331750363153) (lf 14362787894) (lf 53331750363153) (lf 53331750363153)) (node (lf 69827109511223) (lf 10402594886) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1188989885118226436) (lf 139651064332414) (lf 1153049061915164752) (lf 1188989885118226436)) (node (lf 167130062749712) (lf 954855490583167006) (lf 167130062749712) (lf 167130062749712)) (node (lf 8389402717) (lf 138555109113976) (lf 8389402717) (lf 8389402717)) (node (lf 2089087) (lf 6124994647185017716744) (lf 2089087) (lf 2089087))) (node (node (lf 1140957193) (lf 139646433067075) (lf 1140957193) (lf 1140957193)) (node (lf 2056383) (lf 900819992307105846) (lf 2056383) (lf 2056383)) (node (lf 7315693637) (lf 85221681070094) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 9076861011850404134926) (lf 3162407) (lf 3162407))) (node (node (lf 10067542152) (lf 6641602564839673528336) (lf 10067542152) (lf 10067542152)) (node (lf 1468213065706651654) (lf 1117010366875762732) (lf 1468213065706651654) (lf 1468213065706651654)) (node (lf 13429720636300764741676) (lf 1130533259848810532) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3539297) (lf 1044917583902081046) (lf 3539297) (lf 3539297)))) (node (node (node (lf 7158066364012550996100) (lf 13087506508) (lf 140753058463800) (lf 7158066364012550996100)) (node (lf 127554691580068) (lf 139649252294782) (lf 127554691580068) (lf 127554691580068)) (node (lf 64327403610133) (lf 9150539929242110165056) (lf 64327403610133) (lf 64327403610133)) (node (lf 140204310323383) (lf 138002668650576) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7379454313395251101828) (lf 11678277678) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325255864341) (lf 7822230222052832739358) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843423) (lf 85221278531592) (lf 1843423) (lf 1843423)) (node (lf 141304358772929) (lf 74772696842248) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1543675923) (lf 15033720928) (lf 1543675923) (lf 1543675923)) (node (lf 4362592303) (lf 123156577386572) (lf 4362592303) (lf 4362592303)) (node (lf 7449944167) (lf 1130493676355878932) (lf 7449944167) (lf 7449944167)) (node (lf 3178809) (lf 81369766494228) (lf 3178809) (lf 3178809))) (node (node (lf 12819095703) (lf 8264952072126085890064) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874309) (lf 105564793733166) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943791) (lf 137999850078246) (lf 16040943791) (lf 16040943791)) (node (lf 3285391) (lf 882795691616272420) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 107212987531294) (lf 1044942872669519940) (lf 10000375941)) (node (lf 59926403964965) (lf 1116992773615976502) (lf 59926403964965) (lf 59926403964965)) (node (lf 135254360342678) (lf 116561655005256) (lf 135254360342678) (lf 135254360342678)) (node (lf 66528306077753) (lf 138004682096728) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 95118293049483) (lf 1135007169977540662) (lf 95118293049483) (lf 95118293049483)) (node (lf 65424633258007) (lf 116558836432926) (lf 65424633258007) (lf 65424633258007)) (node (lf 17248821457) (lf 140747891343368) (lf 17248821457) (lf 17248821457)) (node (lf 3326211) (lf 666609716570521612) (lf 3326211) (lf 3326211))) (node (node (lf 12147990677) (lf 810733704497758224) (lf 12147990677) (lf 12147990677)) (node (lf 17114325167) (lf 783720898263105580) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 1130538756333289492) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 1071938082557329428) (lf 3293509) (lf 3293509))) (node (node (lf 319523) (lf 8265006115321614434320) (lf 319523) (lf 319523)) (node (lf 127556839309448) (lf 139649654702126) (lf 127556839309448) (lf 127556839309448)) (node (lf 68727329415253) (lf 16845045816) (lf 68727329415253) (lf 68727329415253)) (node (lf 3375485) (lf 1062939679261392932) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4764917767) (lf 94569274826796) (lf 134148203937862) (lf 4764917767)) (node (lf 7449468967) (lf 14228357204) (lf 7449468967) (lf 7449468967)) (node (lf 1810635) (lf 1144050653250650188) (lf 1810635) (lf 1810635)) (node (lf 2089211) (lf 1130537662727225452) (lf 2089211) (lf 2089211))) (node (node (lf 9731956875) (lf 13423370312) (lf 9731956875) (lf 9731956875)) (node (lf 66524816023607) (lf 954857690277511212) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925351) (lf 85221547114508) (lf 1925351) (lf 1925351)) (node (lf 3195157) (lf 1153035863212032012) (lf 3195157) (lf 3195157))) (node (node (lf 12282159251) (lf 86871082516496) (lf 12282159251) (lf 12282159251)) (node (lf 46734412161093) (lf 9150449846254446313516) (lf 46734412161093) (lf 46734412161093)) (node (lf 9150634525732254580904) (lf 1130537656955863062) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3178841) (lf 8707610882799672016918) (lf 3178841) (lf 3178841))) (node (node (lf 99517145063557) (lf 1143993478645645328) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027415695) (lf 1135006070465986612) (lf 14027415695) (lf 14027415695)) (node (lf 139104933028053) (lf 1130517868833275972) (lf 139104933028053) (lf 139104933028053)) (node (lf 92368640958480) (lf 140748629000230) (lf 92368640958480) (lf 92368640958480))))) (node (node (node (node (lf 1138821) (lf 1143993478645571600) (lf 134148203790392) (lf 1138821)) (node (lf 127005875364007) (lf 10604478494) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027399313) (lf 138550679928886) (lf 14027399313) (lf 14027399313)) (node (lf 136905775538391) (lf 129752774836294) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 11342520455) (lf 810742495423397932) (lf 1108015258624950360) (lf 11342520455)) (node (lf 92487031301390908245950482) (lf 7379472335485979164702) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101305045) (lf 698136016694919176) (lf 15101305045) (lf 15101305045)) (node (lf 141304358953151) (lf 1153011673687425032) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 79724190736521) (lf 1008922871206674499) (lf 79724190736521) (lf 79724190736521)) (node (lf 1400987) (lf 1116992774421282870) (lf 1400987) (lf 1400987)) (node (lf 6778560549) (lf 137998239318030) (lf 6778560549) (lf 6778560549)) (node (lf 3309863) (lf 675621311724306452) (lf 3309863) (lf 3309863))) (node (node (lf 1269907) (lf 7822194185559232315408) (lf 1269907) (lf 1269907)) (node (lf 1646665) (lf 139649520484396) (lf 1646665) (lf 1646665)) (node (lf 138554371817700) (lf 1130537657895387172) (lf 138554371817700) (lf 138554371817700)) (node (lf 3178857) (lf 140747555405846) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2483101701) (lf 1278019) (lf 140753863868472) (lf 2483101701)) (node (lf 127554691563656) (lf 94568469594156) (lf 127554691563656) (lf 127554691563656)) (node (lf 121510330671253) (lf 1117010368217940032) (lf 121510330671253) (lf 121510330671253)) (node (lf 9372063017957968363702) (lf 1130533262801600592) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 9597722763) (lf 1144009971319988270) (lf 9597722763) (lf 9597722763)) (node (lf 134702322573477) (lf 819741998700740638) (lf 134702322573477) (lf 134702322573477)) (node (lf 14967038111) (lf 85221278679048) (lf 14967038111) (lf 14967038111)) (node (lf 1157564759124410560) (lf 936823495189987336) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 14161191059) (lf 16643981379) (lf 14161191059) (lf 14161191059)) (node (lf 8523341879) (lf 14228455508) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 1130511268542185492) (lf 7986864231) (lf 7986864231)) (node (lf 3391803) (lf 7674728321559367811092) (lf 3391803) (lf 3391803))) (node (node (lf 12953313437) (lf 9371756716550672252944) (lf 12953313437) (lf 12953313437)) (node (lf 57729259970569) (lf 9371846805035894243374) (lf 57729259970569) (lf 57729259970569)) (node (lf 17114718383) (lf 1130533259983028262) (lf 17114718383) (lf 17114718383)) (node (lf 3359091) (lf 936838887815823396) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 117658347921438) (lf 1107993268392230980) (lf 13221666949)) (node (lf 59926403915789) (lf 1116998271174115392) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526963769429) (lf 123158724870216) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956300021) (lf 1062977065811017832) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 95118293049477) (lf 117660629622848) (lf 95118293049477) (lf 95118293049477)) (node (lf 93696104730988573316399126) (lf 14362591262) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 942181) (lf 698139315498287116) (lf 942181) (lf 942181)) (node (lf 3547567) (lf 1153012773467504652) (lf 3547567) (lf 3547567))) (node (node (lf 99516339626117) (lf 1008892088102420496) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362575929) (lf 8264952087519248678956) (lf 4362575929) (lf 4362575929)) (node (lf 1621361843598311496) (lf 1130493676490096662) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3227975) (lf 9076861015148939018260) (lf 3227975) (lf 3227975))) (node (node (lf 1368227) (lf 9371810759746200797200) (lf 1368227) (lf 1368227)) (node (lf 12175328511995280900106) (lf 963870387895451700) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 66528305913909) (lf 130852286480440) (lf 66528305913909) (lf 66528305913909)) (node (lf 3506557) (lf 1153051257985663012) (lf 3506557) (lf 3506557)))) (node (node (node (lf 11208302727) (lf 107214598897718) (lf 140753058463814) (lf 11208302727)) (node (lf 131403384938639) (lf 138552827674748) (lf 131403384938639) (lf 131403384938639)) (node (lf 1827019) (lf 123159530176596) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347548) (lf 1099009161364930670) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671480971) (lf 116553870311459) (lf 10671480971) (lf 10671480971)) (node (lf 1405189058732695606) (lf 819750800967778350) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1990891) (lf 1062934733606715404) (lf 1990891) (lf 1990891)) (node (lf 3277079) (lf 1153052355886694412) (lf 3277079) (lf 3277079))) (node (node (lf 12282159239) (lf 774711504548495376) (lf 12282159239) (lf 12282159239)) (node (lf 97926681115943860034904130) (lf 963880282963378220) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7449976939) (lf 1130494776941264932) (lf 7449976939) (lf 7449976939)) (node (lf 3342681) (lf 1044917583901818902) (lf 3342681) (lf 3342681))) (node (node (lf 8412526040113757855906) (lf 9298113855443775946768) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16040681615) (lf 123157382692916) (lf 16040681615) (lf 16040681615)) (node (lf 136905641074869) (lf 1130531062973005892) (lf 136905641074869) (lf 136905641074869)) (node (lf 878296495001272336) (lf 1044926379995103270) (lf 878296495001272336) (lf 878296495001272336)))))) (node (node (node (node (node (lf 90117) (lf 819734301515366416) (lf 9076861025044543668262) (lf 90117)) (node (lf 10846928735012479320070) (lf 9371954874934276915216) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1071978771065159822) (lf 9150449851752004452406) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 9298276040563618513108) (lf 1130537660042870852) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1122313) (lf 116561320149076) (lf 140753998102598) (lf 1122313)) (node (lf 1071961176664227982) (lf 1135043456009207928) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728667) (lf 15034138720) (lf 1728667) (lf 1728667)) (node (lf 141304224653533) (lf 140754334695542) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6420178585566483398790) (lf 14361919555) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1007677) (lf 819754099502661684) (lf 1007677) (lf 1007677)) (node (lf 8929278100447367282850) (lf 1107970729880502284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 140747018272782) (lf 3522847) (lf 3522847))) (node (node (lf 118208171532423) (lf 954855489643642896) (lf 118208171532423) (lf 118208171532423)) (node (lf 125907571875973) (lf 1116987273641558060) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040943819) (lf 90170355925028) (lf 16040943819) (lf 16040943819)) (node (lf 3318163) (lf 1153029266813255702) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 94568940011564) (lf 1098992666072973368) (lf 1204359)) (node (lf 8486322021408760414342) (lf 105564391833664) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 16309215443) (lf 9371846814931498893376) (lf 16309215443) (lf 16309215443)) (node (lf 136905775440087) (lf 138005084799046) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 11342520453) (lf 11544059948) (lf 1153055660595642472) (lf 11342520453)) (node (lf 16308953267) (lf 783713201681711134) (lf 16308953267) (lf 16308953267)) (node (lf 16980353181) (lf 1130493675550572552) (lf 16980353181) (lf 16980353181)) (node (lf 9445881521099197104318) (lf 882780298453483528) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14026940559) (lf 123159664394307) (lf 14026940559) (lf 14026940559)) (node (lf 4362575917) (lf 954873083440300104) (lf 4362575917) (lf 4362575917)) (node (lf 16443613413) (lf 1062934733740933134) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 738671708655091732) (lf 3244337) (lf 3244337))) (node (node (lf 121506572181645) (lf 95667175669776) (lf 121506572181645) (lf 121506572181645)) (node (lf 48933703852103) (lf 7084369475098456277038) (lf 48933703852103) (lf 48933703852103)) (node (lf 138554371768492) (lf 137999849816102) (lf 138554371768492) (lf 138554371768492)) (node (lf 3178861) (lf 747687702794911780) (lf 3178861) (lf 3178861)))) (node (node (node (lf 2483200005) (lf 878296495940796446) (lf 1107993268392083524) (lf 2483200005)) (node (lf 15772000427) (lf 11678220334) (lf 15772000427) (lf 15772000427)) (node (lf 1098995421161226388) (lf 9298276011418640646208) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2039929) (lf 1130538760359821392) (lf 2039929) (lf 2039929))) (node (node (lf 7453250302387237781643) (lf 12080144436) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098977826827436180) (lf 9150449838557864919070) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12986944728738600517712) (lf 1130533257969762312) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162371) (lf 140746615881736) (lf 3162371) (lf 3162371))) (node (node (lf 10182981059645083369476) (lf 17047249022) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953575599) (lf 1117015864165466208) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 137998642118676) (lf 6912794663) (lf 6912794663)) (node (lf 3506497) (lf 1098959680724058132) (lf 3506497) (lf 3506497))) (node (node (lf 1581213) (lf 8264961079325340647440) (lf 1581213) (lf 1581213)) (node (lf 128107132035269) (lf 1144009971320061998) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577896691) (lf 140748629696550) (lf 16577896691) (lf 16577896691)) (node (lf 3277175) (lf 936838888352776228) (lf 3277175) (lf 3277175)))) (node (node (node (lf 1543577607) (lf 1116979577060089886) (lf 1153055658179723332) (lf 1543577607)) (node (lf 129753983303844) (lf 13423050824) (lf 129753983303844) (lf 129753983303844)) (node (lf 1549304248956297288) (lf 1135023662652096588) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 136905708437736) (lf 1130537662458789992) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 774704907278172292) (lf 1116998268757762112) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 855784546461073558) (lf 139648580960286) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 942187) (lf 85221546852364) (lf 942187) (lf 942187)) (node (lf 3260681) (lf 7674728317161321299980) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 6641539514444890226704) (lf 1237015) (lf 1237015)) (node (lf 581699) (lf 7379517379178834346028) (lf 581699) (lf 581699)) (node (lf 136904835899593) (lf 85222218055702) (lf 136904835899593) (lf 136904835899593)) (node (lf 3391821) (lf 8560027923010472411158) (lf 3391821) (lf 3391821))) (node (node (lf 10773348927599370608674) (lf 9150485859658302554128) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 59928820162629) (lf 9150449850652492824628) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104933028083) (lf 17181139000) (lf 139104933028083) (lf 139104933028083)) (node (lf 3441023) (lf 140748628885542) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 155655) (lf 117657408397328) (lf 936856480001851448) (lf 155655)) (node (lf 100617059377319) (lf 9298275985030361579536) (lf 100617059377319) (lf 100617059377319)) (node (lf 53331750395977) (lf 954863182198439990) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298262528114529304756) (lf 140754334285892) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 9740205138888510980100) (lf 1597608) (lf 140751447720016) (lf 9740205138888510980100)) (node (lf 4362444817) (lf 819747501761806366) (lf 4362444817) (lf 4362444817)) (node (lf 1810525) (lf 136354475212896) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 7674485120582419595272) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1140973577) (lf 1597516) (lf 1140973577) (lf 1140973577)) (node (lf 1564851) (lf 954862088324022324) (lf 1564851) (lf 1564851)) (node (lf 7047258181) (lf 698140415144149006) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 8560226076996030562318) (lf 3260709) (lf 3260709))) (node (node (lf 10134659209) (lf 1134999474738790416) (lf 10134659209) (lf 10134659209)) (node (lf 8412670170696942895236) (lf 9298113870836938735660) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 68726792478797) (lf 1044925283906158628) (lf 68726792478797) (lf 68726792478797)) (node (lf 3473761) (lf 140747555258390) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335435) (lf 107214464581684) (lf 130849266401336) (lf 1335435)) (node (lf 128104447402121) (lf 1376412) (lf 128104447402121) (lf 128104447402121)) (node (lf 64327403610195) (lf 1135012667535753280) (lf 64327403610195) (lf 64327403610195)) (node (lf 140204310421687) (lf 17181139014) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 13490069641) (lf 900827139535339566) (lf 1153055660864077932) (lf 13490069641)) (node (lf 64325255864371) (lf 9297942726354516951070) (lf 64325255864371) (lf 64325255864371)) (node (lf 6510338079) (lf 137997836550152) (lf 6510338079) (lf 6510338079)) (node (lf 141304359002305) (lf 9002893888271801679880) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 14026940553) (lf 136353804124227) (lf 14026940553) (lf 14026940553)) (node (lf 8389107757) (lf 1135017068535447624) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 140747891392526) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 8560036929110215540756) (lf 3359031) (lf 3359031))) (node (node (lf 10551960982613777399830) (lf 7084360451406527102992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 48933166964745) (lf 9150404811357684154414) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503584176538450182190) (lf 137999849930790) (lf 13503584176538450182190) (lf 13503584176538450182190)) (node (lf 3211631) (lf 936838887815708708) (lf 3211631) (lf 3211631)))) (node (node (node (lf 10000343173) (lf 864777994370547742) (lf 8707800059272789360708) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 954863187030343734) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 135254830145746) (lf 13422395464) (lf 135254830145746) (lf 135254830145746)) (node (lf 66528440295481) (lf 129752774836312) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 81000834017446539126980612) (lf 117660831891510) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 31339772698647) (lf 10603823134) (lf 31339772698647) (lf 31339772698647)) (node (lf 1585320401323098192) (lf 1107970729612066824) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260675) (lf 1153055654153191432) (lf 3260675) (lf 3260675))) (node (node (lf 99516339626131) (lf 1144052856904466556) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819292319) (lf 1135043456814514296) (lf 12819292319) (lf 12819292319)) (node (lf 16577847527) (lf 1130533258775068692) (lf 16577847527) (lf 16577847527)) (node (lf 3195205) (lf 1153035863748902932) (lf 3195205) (lf 3195205))) (node (node (lf 1843393) (lf 7379562399781945344016) (lf 1843393) (lf 1843393)) (node (lf 127557309112516) (lf 14362722350) (lf 127557309112516) (lf 127557309112516)) (node (lf 16309182643) (lf 10402447416) (lf 16309182643) (lf 16309182643)) (node (lf 3449251) (lf 9076734923155465437220) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2617368583) (lf 1144001175226966046) (lf 140751447654470) (lf 2617368583)) (node (lf 1433647) (lf 116558702215244) (lf 1433647) (lf 1433647)) (node (lf 104576584825608356753915930) (lf 16643981388) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1040507) (lf 1071986464089030764) (lf 1040507) (lf 1040507))) (node (node (lf 25840603766799) (lf 954873085252239432) (lf 25840603766799) (lf 25840603766799)) (node (lf 1107989974220062870) (lf 810742502201393196) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1990885) (lf 85221546967052) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 8560226075896518934540) (lf 3244301) (lf 3244301))) (node (node (lf 1252030385236402194) (lf 711647911062257680) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 1663171) (lf 7379562415175108132908) (lf 1663171) (lf 1663171)) (node (lf 1117020816129425608) (lf 1130531059885998102) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3211601) (lf 747680006213517334) (lf 3211601) (lf 3211601))) (node (node (lf 99517413531813) (lf 1008885487811264528) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344237589254090412032012) (lf 954862082686812212) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664576181) (lf 107760394485828) (lf 139104664576181) (lf 139104664576181)) (node (lf 711647910458277904) (lf 1153029267886997542) (lf 711647910458277904) (lf 711647910458277904))))) (node (node (node (node (lf 548883) (lf 9664225296) (lf 5906153528) (lf 548883)) (node (lf 127005875314855) (lf 819742004069449758) (lf 127005875314855) (lf 127005875314855)) (node (lf 1513254010118275088) (lf 1117010367546851382) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 113039213253971786519593014) (lf 16845045830) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 9731907719) (lf 783720904101576748) (lf 9076861048134287851600) (lf 9731907719)) (node (lf 1466419) (lf 11275583518) (lf 1466419) (lf 1466419)) (node (lf 6241820749) (lf 139654620758136) (lf 6241820749) (lf 6241820749)) (node (lf 14093884496544902398014) (lf 675614715594063880) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 44531361882121) (lf 139651063988300) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466539) (lf 100066833039414) (lf 1466539) (lf 1466539)) (node (lf 7315693605) (lf 137998239203342) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 1153051256509267982) (lf 3211559) (lf 3211559))) (node (node (lf 253979) (lf 7084324422609508073488) (lf 253979) (lf 253979)) (node (lf 12027736542807803314182) (lf 123156845821996) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 13429788191944845393964) (lf 1071946881670430756) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3162467) (lf 1062931982679998486) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1089541) (lf 116561320050772) (lf 1108015258624950328) (lf 1089541)) (node (lf 1044928033423917192) (lf 819749700650844204) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 64327135043605) (lf 9298113881832055013440) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204310192311) (lf 1044949473161969744) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (node (lf 64324987297813) (lf 98966650126366) (lf 64324987297813) (lf 64324987297813)) (node (lf 17114603743) (lf 137997836664840) (lf 17114603743) (lf 17114603743)) (node (lf 141304224751841) (lf 1044909887320539144) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 3422740499) (lf 15033172035) (lf 3422740499) (lf 3422740499)) (node (lf 4362592287) (lf 1376332) (lf 4362592287) (lf 4362592287)) (node (lf 7986815079) (lf 1130494775867523092) (lf 7986815079) (lf 7986815079)) (node (lf 3211577) (lf 1044916484390191124) (lf 3211577) (lf 3211577))) (node (node (lf 8191210140077751713934) (lf 98965710602256) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 44535120437257) (lf 9150449847353957941294) (lf 44535120437257) (lf 44535120437257)) (node (lf 17114718439) (lf 1044926383417786406) (lf 17114718439) (lf 17114718439)) (node (lf 3309935) (lf 7674728330355460833316) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074117765) (lf 954849988058832926) (lf 1062957271447437380) (lf 11074117765)) (node (lf 3020201997) (lf 900825489059938368) (lf 3020201997) (lf 3020201997)) (node (lf 135254830145686) (lf 9298113886230101524552) (lf 135254830145686) (lf 135254830145686)) (node (lf 66528305946681) (lf 138005084799064) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 86321394720901) (lf 1144014369366499382) (lf 86321394720901) (lf 86321394720901)) (node (lf 65424633159703) (lf 9150539910550412492830) (lf 65424633159703) (lf 65424633159703)) (node (lf 1153045214564942032) (lf 140746616168456) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3350935) (lf 7674584201973245181964) (lf 3350935) (lf 3350935))) (node (node (lf 14295474325) (lf 864776900026302480) (lf 14295474325) (lf 14295474325)) (node (lf 17114325151) (lf 95669054717996) (lf 17114325151) (lf 17114325151)) (node (lf 1621361843598311524) (lf 140747891441684) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3342661) (lf 1098959680724205588) (lf 3342661) (lf 3342661))) (node (node (lf 352291) (lf 105562780467216) (lf 352291) (lf 352291)) (node (lf 127557309112456) (lf 9372062977818008420398) (lf 127557309112456) (lf 127557309112456)) (node (lf 68727329415221) (lf 138004279394360) (lf 68727329415221) (lf 68727329415221)) (node (lf 3391869) (lf 140748494929956) (lf 3391869) (lf 3391869)))) (node (node (node (lf 4765048839) (lf 107213927809068) (lf 135247849783366) (lf 4765048839)) (node (lf 7449468943) (lf 1117009266290393172) (lf 7449468943) (lf 7449468943)) (node (lf 2056413) (lf 1144052852273938508) (lf 2056413) (lf 2056413)) (node (lf 2056435) (lf 1108015261108060268) (lf 2056435) (lf 2056435))) (node (node (lf 96216999387271) (lf 1117002671837872200) (lf 96216999387271) (lf 96216999387271)) (node (lf 66524816023605) (lf 11544100908) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 137998105247756) (lf 1990887) (lf 1990887)) (node (lf 3277077) (lf 1062926485121859596) (lf 3277077) (lf 3277077))) (node (node (lf 14429642899) (lf 9150296708473952649232) (lf 14429642899) (lf 14429642899)) (node (lf 42336097181701) (lf 9371810775139363586092) (lf 42336097181701) (lf 42336097181701)) (node (lf 1117020816129196200) (lf 1130538756467507222) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3211609) (lf 1153012774138593302) (lf 3211609) (lf 3211609))) (node (node (lf 125906229469349) (lf 8265096187314162008080) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040845521) (lf 9150539922645040398388) (lf 16040845521) (lf 16040845521)) (node (lf 139104933028021) (lf 107762542116932) (lf 139104933028021) (lf 139104933028021)) (node (lf 107213659176976) (lf 936839987864404006) (lf 107213659176976) (lf 107213659176976))))) (node (node (node (node (lf 1204357) (lf 89620802142238) (lf 17180442680) (lf 1204357)) (node (lf 127005338427527) (lf 1116979579476443166) (lf 127005338427527) (lf 127005338427527)) (node (lf 15101206673) (lf 139650191573046) (lf 15101206673) (lf 15101206673)) (node (lf 136905775538359) (lf 138004547862598) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 13490004103) (lf 819749701120606252) (lf 140753326932056) (lf 13490004103)) (node (lf 12282405043) (lf 774706002426953758) (lf 12282405043) (lf 12282405043)) (node (lf 16980386013) (lf 698139315229851656) (lf 16980386013) (lf 16980386013)) (node (lf 141304358887647) (lf 747672309632122888) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 9731956877) (lf 14228676692) (lf 9731956877) (lf 9731956877)) (node (lf 2056363) (lf 1144014372185554998) (lf 2056363) (lf 2056363)) (node (lf 15906709733) (lf 936833944174329870) (lf 15906709733) (lf 15906709733)) (node (lf 3326247) (lf 675621313871790100) (lf 3326247) (lf 3326247))) (node (node (lf 1269899) (lf 94567664025616) (lf 1269899) (lf 1269899)) (node (lf 44535120453701) (lf 9372062976718496792620) (lf 44535120453701) (lf 44535120453701)) (node (lf 1135037413930598572) (lf 1107975678689460260) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3211625) (lf 9003056025554968707094) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4630585349) (lf 1597596) (lf 936856480001867844) (lf 4630585349)) (node (lf 3154485291) (lf 11544002604) (lf 3154485291) (lf 3154485291)) (node (lf 134704470204565) (lf 123158187999296) (lf 134704470204565) (lf 134704470204565)) (node (lf 9372063017957968232630) (lf 1071971070926241872) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 11476770955) (lf 878307492533633076) (lf 11476770955) (lf 11476770955)) (node (lf 134702322458773) (lf 100066161770526) (lf 134702322458773) (lf 134702322458773)) (node (lf 2089183) (lf 137997836812296) (lf 2089183) (lf 2089183)) (node (lf 9482770506747171569856) (lf 8560226073697495678984) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 12013723795) (lf 16644595832) (lf 12013723795) (lf 12013723795)) (node (lf 4228243487) (lf 1135023665605214292) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 85222083837972) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 882786896731209748) (lf 3350935) (lf 3350935))) (node (node (lf 1302673) (lf 7084369458605781860368) (lf 1302673) (lf 1302673)) (node (lf 57730333810761) (lf 954858784151928878) (lf 57730333810761) (lf 57730333810761)) (node (lf 1144045712696983726) (lf 1071947981182058534) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3195253) (lf 90165859631140) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13221798021) (lf 117660831694878) (lf 140750642413636) (lf 13221798021)) (node (lf 95119232770189) (lf 1135012669683630144) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769417) (lf 136352864600136) (lf 66526963769417) (lf 66526963769417)) (node (lf 136905775554793) (lf 1130533264412213352) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 6346382602072256233604) (lf 1008911876090257472) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 135801968418983) (lf 1144031963700510750) (lf 135801968418983) (lf 135801968418983)) (node (lf 827459) (lf 698140415009931276) (lf 827459) (lf 827459)) (node (lf 3383707) (lf 882782497342423052) (lf 3383707) (lf 3383707))) (node (node (lf 117108525670533) (lf 10470162448) (lf 117108525670533) (lf 117108525670533)) (node (lf 1441187619047702584) (lf 98967589650476) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1621361843598295112) (lf 747682760361295894) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3260743) (lf 1153051256911921172) (lf 3260743) (lf 3260743))) (node (node (lf 1400995) (lf 900799095412162576) (lf 1400995) (lf 1400995)) (node (lf 1925323) (lf 100067638165556) (lf 1925323) (lf 1925323)) (node (lf 68727329300533) (lf 138004682096696) (lf 68727329300533) (lf 68727329300533)) (node (lf 3539325) (lf 91264163184678) (lf 3539325) (lf 3539325)))) (node (node (node (lf 10134610055) (lf 109962438402120) (lf 1108015258624950342) (lf 10134610055)) (node (lf 855780147877691534) (lf 15033663584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 2056415) (lf 136353669906516) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347516) (lf 1108016360619688046) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745222795) (lf 116559171977292) (lf 11745222795) (lf 11745222795)) (node (lf 1405189058732695604) (lf 900815594260594734) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1925315) (lf 1130533258238197772) (lf 1925315) (lf 1925315)) (node (lf 3326231) (lf 7674584203072756809742) (lf 3326231) (lf 3326231))) (node (node (lf 14429642887) (lf 783718703803252752) (lf 14429642887) (lf 14429642887)) (node (lf 97926090784102505085681668) (lf 109962706092076) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315742795) (lf 90170355810340) (lf 7315742795) (lf 7315742795)) (node (lf 3359067) (lf 1098960780235571222) (lf 3359067) (lf 3359067))) (node (node (lf 8412490009117514285188) (lf 9371900831738748370960) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040845455) (lf 139650057355316) (lf 16040845455) (lf 16040845455)) (node (lf 139104664461525) (lf 1062957274601717828) (lf 139104664461525) (lf 139104664461525)) (node (lf 783715955024183312) (lf 1062940778773020710) (lf 783715955024183312) (lf 783715955024183312)))))) (node (node (node (node (node (lf 155653) (lf 900799095143424016) (lf 1153051258119880742) (lf 155653)) (node (lf 10847144912193109418018) (lf 136349106503696) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130856783577230) (lf 9298023804341949300790) (lf 130856783577230) (lf 130856783577230)) (node (lf 9298276040563618513076) (lf 1107993270875504708) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 40133315338245) (lf 14362894504) (lf 1044949469739286608) (lf 40133315338245)) (node (lf 4362461229) (lf 1144052854287220860) (lf 4362461229) (lf 4362461229)) (node (lf 2056395) (lf 16644751480) (lf 2056395) (lf 2056395)) (node (lf 139104664527069) (lf 5239505895649074839560) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1187857) (lf 123151745384515) (lf 1187857) (lf 1187857)) (node (lf 516123) (lf 864790095776448564) (lf 516123) (lf 516123)) (node (lf 1876069) (lf 140747891376140) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 7674728318260832927758) (lf 3178789) (lf 3178789))) (node (node (lf 118209782210711) (lf 117659019640848) (lf 118209782210711) (lf 118209782210711)) (node (lf 1026937276696404162) (lf 963886880033243180) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040943787) (lf 137999715713060) (lf 16040943787) (lf 16040943787)) (node (lf 3375457) (lf 82469278236694) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335431) (lf 107213927710764) (lf 140751447654456) (lf 1335431)) (node (lf 8486322024707295297670) (lf 109962438344776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134419) (lf 954868679756578880) (lf 14430134419) (lf 14430134419)) (node (lf 136905775440055) (lf 135250333057094) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 13490004101) (lf 13087637548) (lf 9076870070726705397868) (lf 13490004101)) (node (lf 16308920467) (lf 7822203200455068467230) (lf 16308920467) (lf 16308920467)) (node (lf 1135030266232471708) (lf 747682759421771784) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 9408965512754617893054) (lf 7674728314962298044424) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 9731940489) (lf 123159665205344) (lf 9731940489) (lf 9731940489)) (node (lf 8389140541) (lf 117661167321160) (lf 8389140541) (lf 8389140541)) (node (lf 15906676933) (lf 1071941932995690510) (lf 15906676933) (lf 15906676933)) (node (lf 3309873) (lf 8560027921910960783380) (lf 3309873) (lf 3309873))) (node (node (lf 990878240020267148) (lf 9150368766067990708240) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874311) (lf 7822239238048180518958) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 882796796832153638) (lf 1957999) (lf 1957999)) (node (lf 3195245) (lf 7674593222366639472676) (lf 3195245) (lf 3195245)))) (node (node (node (lf 4630683653) (lf 810734798842003486) (lf 140750642266180) (lf 4630683653)) (node (lf 11745452171) (lf 98966516105268) (lf 11745452171) (lf 11745452171)) (node (lf 9003002017000365523092) (lf 9372062987713613070400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440393817) (lf 140754334384208) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1155085) (lf 13087703092) (lf 1155085) (lf 1155085)) (node (lf 134152566636692) (lf 9371810767442782191646) (lf 134152566636692) (lf 134152566636692)) (node (lf 1585320401457348696) (lf 1071941932593037320) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3187075) (lf 1153049057083326472) (lf 3187075) (lf 3187075))) (node (node (lf 10537312403) (lf 1135043453861691459) (lf 10537312403) (lf 10537312403)) (node (lf 12953575583) (lf 16644374648) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 1044920335634071572) (lf 16040927463) (lf 16040927463)) (node (lf 3522881) (lf 140747421040660) (lf 3522881) (lf 3522881))) (node (node (lf 1843357) (lf 100065222246416) (lf 1843357) (lf 1843357)) (node (lf 114912455598217) (lf 963886880167460910) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443662547) (lf 140754334040102) (lf 16443662547) (lf 16443662547)) (node (lf 3309943) (lf 8560226089090658467876) (lf 3309943) (lf 3309943)))) (node (node (node (lf 2617319431) (lf 1116999920575774750) (lf 114355115524166) (lf 2617319431)) (node (lf 129753983303820) (lf 1117002669220626504) (lf 129753983303820) (lf 129753983303820)) (node (lf 778333) (lf 1144030862041055308) (lf 778333) (lf 778333)) (node (lf 140754200477928) (lf 1108013062084804712) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 774704907479523460) (lf 1135012667535679552) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1107989974220161190) (lf 9298275992726942973982) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 106994141370981130044981282) (lf 137998104985612) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293449) (lf 882782498684698636) (lf 3293449) (lf 3293449))) (node (node (lf 30238650327059) (lf 6715326490739862650896) (lf 30238650327059) (lf 30238650327059)) (node (lf 614467) (lf 7822239236948668891180) (lf 614467) (lf 614467)) (node (lf 136904835899561) (lf 137998776188950) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457357) (lf 9002749780780306956310) (lf 3457357) (lf 3457357))) (node (node (lf 10773348923200854310916) (lf 9298059812248247402512) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535388872717) (lf 9298023803242437673012) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905641320661) (lf 17181925432) (lf 136905641320661) (lf 136905641320661)) (node (lf 3506559) (lf 882796791127900198) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548871) (lf 117660831580176) (lf 107758045659192) (lf 548871)) (node (lf 96218610196615) (lf 9372062961325334003728) (lf 96218610196615) (lf 96218610196615)) (node (lf 44535388905489) (lf 12214435894) (lf 44535388905489) (lf 44535388905489)) (node (lf 9298276040562678857908) (lf 114359611818054) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1188989884648439812) (lf 139649252352126) (lf 8707908152260916215888) (lf 1188989884648439812)) (node (lf 1369129474180087824) (lf 864783498035593246) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 6510321749) (lf 138553498501216) (lf 6510321749) (lf 6510321749)) (node (lf 1153060609606910172) (lf 1152999579059339272) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 44531361898505) (lf 136347495530563) (lf 44531361898505) (lf 44531361898505)) (node (lf 1564843) (lf 12080971828) (lf 1564843) (lf 1564843)) (node (lf 7047258149) (lf 738675560569667598) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1153035863346249742) (lf 3309861) (lf 3309861))) (node (node (lf 1237129) (lf 1144006673993547792) (lf 1237129) (lf 1237129)) (node (lf 1026937276495052932) (lf 9371900847131911159852) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 68726792429645) (lf 1130531060825522212) (lf 68726792429645) (lf 68726792429645)) (node (lf 3490145) (lf 936831191771381782) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597579) (lf 107214598799414) (lf 17180590136) (lf 1597579)) (node (lf 128104447385737) (lf 136350717411448) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327403610181) (lf 963886881375420480) (lf 64327403610181) (lf 64327403610181)) (node (lf 135805995245751) (lf 17181925446) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 110512261177481) (lf 107214061273134) (lf 1153056760375722092) (lf 110512261177481)) (node (lf 31339638464533) (lf 9371729702649489375262) (lf 31339638464533) (lf 31339638464533)) (node (lf 8523603999) (lf 882790748243132424) (lf 8523603999) (lf 8523603999)) (node (lf 141304358969569) (lf 1153029265873731592) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 936828446616682632) (lf 136353804738680) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1564735) (lf 116559507521612) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 1130485979774369812) (lf 15369543845) (lf 15369543845)) (node (lf 3408183) (lf 81368558534676) (lf 3408183) (lf 3408183))) (node (node (lf 10551960982613777399822) (lf 7379508356586416799760) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729259986953) (lf 7379562416274619760686) (lf 57729259986953) (lf 57729259986953)) (node (lf 17114718443) (lf 936839992360697894) (lf 17114718443) (lf 17114718443)) (node (lf 3244399) (lf 1044925280483213348) (lf 3244399) (lf 3244399)))) (node (node (node (lf 11074084997) (lf 900827138461597726) (lf 9002947964452679057476) (lf 11074084997)) (node (lf 1417261) (lf 117659959263286) (lf 1417261) (lf 1417261)) (node (lf 122060220809366) (lf 1117002666804346952) (lf 122060220809366) (lf 122060220809366)) (node (lf 66528440164409) (lf 138004547862616) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 86321394720907) (lf 12215148598) (lf 86321394720907) (lf 86321394720907)) (node (lf 65424767508519) (lf 1116979577060163614) (lf 65424767508519) (lf 65424767508519)) (node (lf 15101321425) (lf 1130538755527983112) (lf 15101321425) (lf 15101321425)) (node (lf 3285391) (lf 7674485122781442850828) (lf 3285391) (lf 3285391))) (node (node (lf 117110136283283) (lf 92369446895632) (lf 117110136283283) (lf 117110136283283)) (node (lf 17114325175) (lf 1144050656069271672) (lf 17114325175) (lf 17114325175)) (node (lf 16040911015) (lf 1071941933398343700) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 1044916484390453268) (lf 3227973) (lf 3227973))) (node (node (lf 1008911880251736208) (lf 864770298393133072) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 114362699776136) (lf 123156980039726) (lf 114362699776136) (lf 114362699776136)) (node (lf 9224480056519836713138) (lf 16844898360) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3187075) (lf 1153035864822644772) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 1144021518340046878) (lf 127550328864838) (lf 4764852231)) (node (lf 3154468879) (lf 1278028) (lf 3154468879) (lf 3154468879)) (node (lf 1827037) (lf 16912449612) (lf 1827037) (lf 1827037)) (node (lf 1007731) (lf 1130534364192292972) (lf 1007731) (lf 1007731))) (node (node (lf 9961448974183116652550) (lf 117661167542344) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 35737953558581) (lf 900814494748966956) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876163) (lf 137998105100300) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 8707800028486463782924) (lf 3162383) (lf 3162383))) (node (node (lf 1252030384766599174) (lf 7822131135164449013776) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 1728707) (lf 7822284272944942678060) (lf 1728707) (lf 1728707)) (node (lf 1117020816129425576) (lf 1062934734277804054) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244369) (lf 747680007421476886) (lf 3244369) (lf 3244369))) (node (node (lf 95119098552453) (lf 9664299024) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939109294114947084) (lf 12080218164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 134706483601589) (lf 138001863196740) (lf 134706483601589) (lf 134706483601589)) (node (lf 92368640696336) (lf 91265371258918) (lf 92368640696336) (lf 92368640696336))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13087408144) (lf 127550328717368) (lf 77978150488493595035746308)) (node (lf 127004935774343) (lf 900806797362266142) (lf 127004935774343) (lf 127004935774343)) (node (lf 1513262256791060496) (lf 123157516910646) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 13798705064518622167094) (lf 127553751547974) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 92918464454791) (lf 878297596391964716) (lf 1153055658985029712) (lf 92918464454791)) (node (lf 3691421747) (lf 1116985077168799774) (lf 3691421747) (lf 3691421747)) (node (lf 8389369941) (lf 698134917183275016) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544365527102) (lf 1153003977105915912) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 5435957261) (lf 117661971939395) (lf 5435957261) (lf 5435957261)) (node (lf 1466523) (lf 117659959361590) (lf 1466523) (lf 1466523)) (node (lf 7852564549) (lf 882790748645785614) (lf 7852564549) (lf 7852564549)) (node (lf 3227943) (lf 6051207677487115059220) (lf 3227943) (lf 3227943))) (node (node (lf 1286299) (lf 7379472327789397770256) (lf 1286299) (lf 1286299)) (node (lf 12027736542807803314182) (lf 136350985551916) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104127639725) (lf 1130534359360454692) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195235) (lf 1071939182068957206) (lf 3195235) (lf 3195235)))) (node (node (node (lf 872488965) (lf 14362894492) (lf 140753326932024) (lf 872488965)) (node (lf 1044928033423917192) (lf 864785696924631084) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102762974726248130400632852) (lf 9371900858127027437632) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 135805189939383) (lf 1130531063778312272) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1006739467) (lf 13087653934) (lf 1006739467) (lf 1006739467)) (node (lf 93091568025198314593337380) (lf 9150395795362336374814) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1827031) (lf 936833943771676680) (lf 1827031) (lf 1827031)) (node (lf 141304224751809) (lf 1098953083654291464) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 8523358271) (lf 138549740404812) (lf 8523358271) (lf 8523358271)) (node (lf 7047274567) (lf 137998641856532) (lf 7047274567) (lf 7047274567)) (node (lf 3277113) (lf 1098959680723943444) (lf 3277113) (lf 3277113))) (node (node (lf 1302685) (lf 9150395787665754980368) (lf 1302685) (lf 1302685)) (node (lf 57730333745221) (lf 7822320302841473335342) (lf 57730333745221) (lf 57730333745221)) (node (lf 140203773452463) (lf 1130531060959739942) (lf 140203773452463) (lf 140203773452463)) (node (lf 3342703) (lf 882795692824231972) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221601413) (lf 954870333990141982) (lf 1071964470836396100) (lf 13221601413)) (node (lf 7315234853) (lf 954868684588482624) (lf 7315234853) (lf 7315234853)) (node (lf 1108007568553951382) (lf 1117010368754810952) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66527500640313) (lf 138005219033176) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 95117487743109) (lf 954868679756505152) (lf 95117487743109) (lf 95117487743109)) (node (lf 93696104730989123407855654) (lf 9298113863140357341214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 843877) (lf 140754333794312) (lf 843877) (lf 843877)) (node (lf 3416479) (lf 738667310608580620) (lf 3416479) (lf 3416479))) (node (node (lf 12147925125) (lf 900805697045331984) (lf 12147925125) (lf 12147925125)) (node (lf 9371810785588483047582) (lf 7379508371979579588652) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1621353597059760200) (lf 140754333892628) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3162439) (lf 140747421188116) (lf 3162439) (lf 3162439))) (node (node (lf 417827) (lf 9150449830861283524624) (lf 417827) (lf 417827)) (node (lf 1044949476249731208) (lf 9372080992216517935150) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727597867093) (lf 129752774836280) (lf 68727597867093) (lf 68727597867093)) (node (lf 3416479) (lf 9003056033251550101540) (lf 3416479) (lf 3416479)))) (node (node (node (lf 9597689991) (lf 95668787241006) (lf 17180590150) (lf 9597689991)) (node (lf 96218744414351) (lf 1135023664799907924) (lf 96218744414351) (lf 96218744414351)) (node (lf 1810587) (lf 14363033684) (lf 1810587) (lf 1810587)) (node (lf 2056427) (lf 1130538762238869612) (lf 2056427) (lf 2056427))) (node (node (lf 9731956871) (lf 1135017065582231619) (lf 9731956871) (lf 9731956871)) (node (lf 1405158271937331252) (lf 1116987276863143980) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 1892547) (lf 1044920335097200652) (lf 1892547) (lf 1892547)) (node (lf 3162391) (lf 140746884317196) (lf 3162391) (lf 3162391))) (node (node (lf 12282224791) (lf 9297870661063897497616) (lf 12282224791) (lf 12282224791)) (node (lf 55531042086981) (lf 900814488574951468) (lf 55531042086981) (lf 55531042086981)) (node (lf 1117020815994978472) (lf 140754333909014) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3277145) (lf 82468070162454) (lf 3277145) (lf 3277145))) (node (node (lf 99517413499013) (lf 116557896908816) (lf 99517413499013) (lf 99517413499013)) (node (lf 14966988943) (lf 9298113875234985246772) (lf 14966988943) (lf 14966988943)) (node (lf 136905641205973) (lf 138001863344196) (lf 136905641205973) (lf 136905641205973)) (node (lf 774708755769425936) (lf 8560226090190170095654) (lf 774708755769425936) (lf 774708755769425936))))) (node (node (node (node (lf 1335429) (lf 107212988186654) (lf 114355115524152) (lf 1335429)) (node (lf 6715398561535624495238) (lf 94569275555884) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 123159329702032) (lf 7822320312737077985344) (lf 123159329702032) (lf 123159329702032)) (node (lf 140204444672231) (lf 130852286480454) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9731907717) (lf 900827139401121836) (lf 140753461166168) (lf 9731907717)) (node (lf 12148170899) (lf 94568603549726) (lf 12148170899) (lf 12148170899)) (node (lf 15101304989) (lf 1130484879457419272) (lf 15101304989) (lf 15101304989)) (node (lf 140204310388927) (lf 74771488768008) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 114908697059469) (lf 1135023662652096579) (lf 114908697059469) (lf 114908697059469)) (node (lf 2056347) (lf 12886278208) (lf 2056347) (lf 2056347)) (node (lf 16443580645) (lf 85221681332238) (lf 16443580645) (lf 16443580645)) (node (lf 3162411) (lf 9002686729286012026900) (lf 3162411) (lf 3162411))) (node (node (lf 10537312397) (lf 9150359758868735950864) (lf 10537312397) (lf 10537312397)) (node (lf 48933166964805) (lf 9372080991117006307372) (lf 48933166964805) (lf 48933166964805)) (node (lf 130307833233580) (lf 1130538757407031332) (lf 130307833233580) (lf 130307833233580)) (node (lf 3260777) (lf 9076861016248450646038) (lf 3260777) (lf 3260777)))) (node (node (node (lf 1409392645) (lf 136352529350776) (lf 107758045675588) (lf 1409392645)) (node (lf 90068884478223274941366282) (lf 1135001674567352364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098999269653364932) (lf 136352327729216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9150697582724241866934) (lf 1130534362313244752) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 13624254603) (lf 900818892459933748) (lf 13624254603) (lf 13624254603)) (node (lf 99517749035156) (lf 9150404802561591132190) (lf 99517749035156) (lf 99517749035156)) (node (lf 1826975) (lf 1044920334828765192) (lf 1826975) (lf 1826975)) (node (lf 1157564759124213952) (lf 9002947931467330224136) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 7748434236364146507923) (lf 16912449603) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523341871) (lf 1753256) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 137998641971220) (lf 7449927719) (lf 7449927719)) (node (lf 3375425) (lf 1153029266679037972) (lf 3375425) (lf 3375425))) (node (node (lf 1581215) (lf 7379517363785671557136) (lf 1581215) (lf 1581215)) (node (lf 48933703852041) (lf 11677564974) (lf 48933703852041) (lf 48933703852041)) (node (lf 1990771) (lf 1130537658029604902) (lf 1990771) (lf 1990771)) (node (lf 3277173) (lf 1044925280483328036) (lf 3277173) (lf 3277173)))) (node (node (node (lf 7231862348606289805445) (lf 10940039198) (lf 1153049061109858372) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 1144019868938387520) (lf 130303739125925) (lf 130303739125925)) (node (lf 1549291054346960968) (lf 9298276015816687157320) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 141303956300009) (lf 1071984265065775208) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 702640716170477700) (lf 12886237248) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 135801968418967) (lf 123155906297886) (lf 135801968418967) (lf 135801968418967)) (node (lf 827427) (lf 738675560435449868) (lf 827427) (lf 827427)) (node (lf 3178761) (lf 936825693676175372) (lf 3178761) (lf 3178761))) (node (node (lf 117110136348821) (lf 1116978479159509008) (lf 117110136348821) (lf 117110136348821)) (node (lf 17248559295) (lf 9150395803058917769260) (lf 17248559295) (lf 17248559295)) (node (lf 136904835915977) (lf 1130494776001740822) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293511) (lf 1153055654958497812) (lf 3293511) (lf 3293511))) (node (node (lf 1466531) (lf 7822320286348798918672) (lf 1466531) (lf 1466531)) (node (lf 1663115) (lf 9297978767246163886132) (lf 1663115) (lf 1663115)) (node (lf 68727329169461) (lf 134150821412920) (lf 68727329169461) (lf 68727329169461)) (node (lf 3359103) (lf 91265371144230) (lf 3359103) (lf 3359103)))) (node (node (node (lf 11208351879) (lf 109964250382408) (lf 140753326932038) (lf 11208351879)) (node (lf 1071961176664260774) (lf 16644276344) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1826971) (lf 138552693194836) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675216444) (lf 1130538762373087342) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10671480967) (lf 116553870311491) (lf 10671480967) (lf 10671480967)) (node (lf 516157) (lf 11678318638) (lf 516157) (lf 516157)) (node (lf 1925283) (lf 1071941932861472780) (lf 1925283) (lf 1925283)) (node (lf 3359007) (lf 1153011674090078222) (lf 3359007) (lf 3359007))) (node (node (lf 14429905047) (lf 819747500822282256) (lf 14429905047) (lf 14429905047)) (node (lf 97926681079912863791333380) (lf 9150485875051465343020) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040960235) (lf 137999715598372) (lf 16040960235) (lf 16040960235)) (node (lf 3391835) (lf 140747555143702) (lf 3391835) (lf 3391835))) (node (node (lf 8412526037914533249156) (lf 14362476560) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130856783577290) (lf 9372062981116543303732) (lf 130856783577290) (lf 130856783577290)) (node (lf 139104664461493) (lf 1130533261996294212) (lf 139104664461493) (lf 139104664461493)) (node (lf 878297594512916496) (lf 140748629147686) (lf 878297594512916496) (lf 878297594512916496)))))) (node (node (node (node (node (lf 548869) (lf 107212048007184) (lf 1153055656166457382) (lf 548869)) (node (lf 10847144907794593103878) (lf 138548129792016) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130856783528078) (lf 9371810780636921724982) (lf 130856783528078) (lf 130856783528078)) (node (lf 9298276040563618382004) (lf 1130538759554515012) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1188959098322862084) (lf 123158389915744) (lf 1062963868517204048) (lf 1188959098322862084)) (node (lf 3154485265) (lf 774711505488019486) (lf 3154485265) (lf 3154485265)) (node (lf 1663131) (lf 16913186940) (lf 1663131) (lf 1663131)) (node (lf 9445872513900345131228) (lf 7674476113383164837896) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 9346855575561) (lf 1335372) (lf 9346855575561) (lf 9346855575561)) (node (lf 1007679) (lf 900818892795478068) (lf 1007679) (lf 1007679)) (node (lf 7315726437) (lf 140754333827084) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 140747018387470) (lf 3195173) (lf 3195173))) (node (node (lf 7896026205551422750854) (lf 11275468816) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 954873085387358340) (lf 116559775957036) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9224444023324234301610) (lf 90170356072484) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408225) (lf 1044917583901933590) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597575) (lf 95668451639342) (lf 127550328864824) (lf 1597575)) (node (lf 92919941079177) (lf 116559508111444) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929188018558074372242) (lf 12885524544) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905775308983) (lf 138005219033158) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 110512261111941) (lf 1144008874291871788) (lf 1153052362329145452) (lf 110512261111941)) (node (lf 8929043885775664726162) (lf 95668115193886) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1826911) (lf 1130494775062216712) (lf 1826911) (lf 1826911)) (node (lf 141304359002361) (lf 882780299661443080) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 114908697043081) (lf 1753155) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094074925) (lf 13423149128) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 1130534357884059662) (lf 15906676901) (lf 15906676901)) (node (lf 3195187) (lf 747678906701889556) (lf 3195187) (lf 3195187))) (node (node (lf 1302559) (lf 9297942718657935556624) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 963870387492798510) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826438291503) (lf 1130511269750145062) (lf 69826438291503) (lf 69826438291503)) (node (lf 3244397) (lf 1153012775078117412) (lf 3244397) (lf 3244397)))) (node (node (node (lf 4630814725) (lf 878300893987373086) (lf 936856480538820676) (lf 4630814725)) (node (lf 15772016811) (lf 12080873524) (lf 15772016811) (lf 15772016811)) (node (lf 1098999269653250196) (lf 9372081002112122585152) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 66528440393785) (lf 127553751547992) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 42334217707533) (lf 900819991971561526) (lf 42334217707533) (lf 42334217707533)) (node (lf 1499191) (lf 963880282023854110) (lf 1499191) (lf 1499191)) (node (lf 1585320401457348688) (lf 1098963530357309448) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3195139) (lf 9076861008551869251592) (lf 3195139) (lf 3195139))) (node (node (lf 12147925139) (lf 1144050657881211000) (lf 12147925139) (lf 12147925139)) (node (lf 17114341567) (lf 16912810108) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 1130531059751780372) (lf 16577798375) (lf 16577798375)) (node (lf 3547567) (lf 936830092259754004) (lf 3547567) (lf 3547567))) (node (node (lf 1581201) (lf 9150404794865009737744) (lf 1581201) (lf 1581201)) (node (lf 128106595131529) (lf 116559910174766) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443662515) (lf 107762541953080) (lf 16443662515) (lf 16443662515)) (node (lf 3342711) (lf 8781587017975575740452) (lf 3342711) (lf 3342711)))) (node (node (node (lf 4764803079) (lf 1134993975838007326) (lf 1044949469739221062) (lf 4764803079)) (node (lf 1062944631225090188) (lf 1135017067730141256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 761931) (lf 1753164) (lf 761931) (lf 761931)) (node (lf 140754200461544) (lf 1130538761970434152) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 1171471) (lf 1135014321366990912) (lf 1171471) (lf 1171471)) (node (lf 1107989974220161174) (lf 9372062969021915398174) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892581) (lf 882790748511567884) (lf 1892581) (lf 1892581)) (node (lf 3326217) (lf 140746884169740) (lf 3326217) (lf 3326217))) (node (node (lf 10256632915856606773254) (lf 7084261372214724771856) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 680003) (lf 100067101294636) (lf 680003) (lf 680003)) (node (lf 128108474212521) (lf 137998776336406) (lf 128108474212521) (lf 128108474212521)) (node (lf 3539277) (lf 1153011674626949142) (lf 3539277) (lf 3539277))) (node (node (lf 10773348927598900822020) (lf 9371846788543219826704) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162573) (lf 963880283500249140) (lf 59928820162573) (lf 59928820162573)) (node (lf 136905641320629) (lf 107756837699611) (lf 136905641320629) (lf 136905641320629)) (node (lf 3539327) (lf 7674728331454972461094) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 155659) (lf 1008885487811190800) (lf 1062957271447273528) (lf 155659)) (node (lf 127005338443943) (lf 9372080975723843518480) (lf 127005338443943) (lf 127005338443943)) (node (lf 53331750395921) (lf 116560447045686) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023543) (lf 138002668585030) (lf 2023543) (lf 2023543))) (node (node (lf 1188989885118226438) (lf 139649252048963) (lf 9003056057440805912656) (lf 1188989885118226438)) (node (lf 167128854790160) (lf 92369580556318) (lf 167128854790160) (lf 167128854790160)) (node (lf 6510321741) (lf 139653010145376) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703836) (lf 1153002877594271752) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5435957263) (lf 138551552344140) (lf 5435957263) (lf 5435957263)) (node (lf 1564827) (lf 1116991674909655092) (lf 1564827) (lf 1564827)) (node (lf 7852630117) (lf 747682759824424974) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 140747018534926) (lf 3326245) (lf 3326245))) (node (node (lf 1220745) (lf 6420241635954756255760) (lf 1220745) (lf 1220745)) (node (lf 1468229558448218178) (lf 14362705964) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 68726792233005) (lf 1062939682415673380) (lf 68726792233005) (lf 68726792233005)) (node (lf 3514795) (lf 1153035863883120662) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597587) (lf 109964250284104) (lf 1099005860212703288) (lf 1597587)) (node (lf 92919873962120) (lf 138549740667004) (lf 92919873962120) (lf 92919873962120)) (node (lf 48933972254741) (lf 116561118134336) (lf 48933972254741) (lf 48933972254741)) (node (lf 140204310323415) (lf 114359611883600) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 13490266249) (lf 954870335063883822) (lf 13490266249) (lf 13490266249)) (node (lf 64325255864357) (lf 6715425577628246376478) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101321431) (lf 1130511267736879112) (lf 15101321431) (lf 15101321431)) (node (lf 141304358969537) (lf 936823494653034504) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1204243) (lf 138552827412547) (lf 1204243) (lf 1204243)) (node (lf 4362592311) (lf 14362673228) (lf 4362592311) (lf 4362592311)) (node (lf 1892455) (lf 738675560972320788) (lf 1892455) (lf 1892455)) (node (lf 3424567) (lf 936830091722686484) (lf 3424567) (lf 3424567))) (node (node (lf 10671546511) (lf 7822230214356251344912) (lf 10671546511) (lf 10671546511)) (node (lf 48933703852101) (lf 7822284274044454305838) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773485231) (lf 1130517866820010022) (lf 140203773485231) (lf 140203773485231)) (node (lf 3260783) (lf 140748494667812) (lf 3260783) (lf 3260783)))) (node (node (node (lf 13221568645) (lf 86866519416862) (lf 1153035866970128452) (lf 13221568645)) (node (lf 7315234859) (lf 12215091254) (lf 7315234859) (lf 7315234859)) (node (lf 1108007568553951382) (lf 963886881912291400) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077785) (lf 130852286480472) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 95117487743115) (lf 13087719478) (lf 95117487743115) (lf 95117487743115)) (node (lf 65424767508503) (lf 1134993975838081054) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305041) (lf 140746615382024) (lf 15101305041) (lf 15101305041)) (node (lf 3293443) (lf 1152999579327774732) (lf 3293443) (lf 3293443))) (node (node (lf 10537312389) (lf 774704907478728720) (lf 10537312389) (lf 10537312389)) (node (lf 12819226783) (lf 6641611587432091074604) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 1130537656821645332) (lf 16577781927) (lf 16577781927)) (node (lf 3260741) (lf 1062930883168370708) (lf 3260741) (lf 3260741))) (node (node (lf 303139) (lf 7822284257551779889168) (lf 303139) (lf 303139)) (node (lf 1044949476249731208) (lf 136351119769646) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 2007157) (lf 138002668585016) (lf 2007157) (lf 2007157)) (node (lf 3219847) (lf 1044925280483475492) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617434119) (lf 94569275613228) (lf 130849266401350) (lf 2617434119)) (node (lf 3154436111) (lf 138548935098444) (lf 3154436111) (lf 3154436111)) (node (lf 1810643) (lf 17046683724) (lf 1810643) (lf 1810643)) (node (lf 2072827) (lf 1099008061853302892) (lf 2072827) (lf 2072827))) (node (node (lf 96216999387275) (lf 1008916280780783688) (lf 96216999387275) (lf 96216999387275)) (node (lf 66524279136309) (lf 94569274900524) (lf 66524279136309) (lf 66524279136309)) (node (lf 1876131) (lf 936833944040112140) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 9002947933666353479692) (lf 3244303) (lf 3244303))) (node (node (lf 1252030385236402182) (lf 8264852992934283558928) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 1613893) (lf 105564659515436) (lf 1613893) (lf 1613893)) (node (lf 1049465172316979368) (lf 1130534358420930582) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3375445) (lf 8560036930209727168534) (lf 3375445) (lf 3375445))) (node (node (lf 125905692598437) (lf 1134986279256686608) (lf 125905692598437) (lf 125905692598437)) (node (lf 16040730827) (lf 1116991671688069172) (lf 16040730827) (lf 16040730827)) (node (lf 139104933028069) (lf 936856485035114564) (lf 139104933028069) (lf 139104933028069)) (node (lf 92369916657680) (lf 1044926379994955814) (lf 92369916657680) (lf 92369916657680))))) (node (node (node (node (lf 1106053) (lf 1144003925214478352) (lf 129749620408376) (lf 1106053)) (node (lf 100617059360903) (lf 86871888199710) (lf 100617059360903) (lf 100617059360903)) (node (lf 15101206729) (lf 136351656640566) (lf 15101206729) (lf 15101206729)) (node (lf 140204444672243) (lf 138004279394374) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 110510650499207) (lf 810742501865848876) (lf 140753058463832) (lf 110510650499207)) (node (lf 3691405331) (lf 1144006674933071902) (lf 3691405331) (lf 3691405331)) (node (lf 8389369933) (lf 1130480481410842632) (lf 8389369933) (lf 8389369933)) (node (lf 141304358953199) (lf 7674584199774221926408) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 5435957257) (lf 117661972848724) (lf 5435957257) (lf 5435957257)) (node (lf 2056371) (lf 12215189558) (lf 2056371) (lf 2056371)) (node (lf 7852564517) (lf 85221681184782) (lf 7852564517) (lf 7852564517)) (node (lf 3260711) (lf 6124994653782087483412) (lf 3260711) (lf 3260711))) (node (node (lf 1302683) (lf 774698305845559312) (lf 1302683) (lf 1302683)) (node (lf 1468229558381068294) (lf 138550008840236) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 139104127590573) (lf 1098968479434702884) (lf 139104127590573) (lf 139104127590573)) (node (lf 3228003) (lf 1098960780235833366) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1409359877) (lf 1335452) (lf 140753461166136) (lf 1409359877)) (node (lf 127554691580040) (lf 900814493943660588) (lf 127554691580040) (lf 127554691580040)) (node (lf 117112149942421) (lf 14362869824) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372063017957968363734) (lf 1062963871671484496) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 5033287691) (lf 1144009973803499566) (lf 5033287691) (lf 5033287691)) (node (lf 99517816152213) (lf 9297969747952281223198) (lf 99517816152213) (lf 99517816152213)) (node (lf 17114587351) (lf 1130517864806744072) (lf 17114587351) (lf 17114587351)) (node (lf 1157564759124410592) (lf 140746615734280) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 12013707411) (lf 1144037459110920259) (lf 12013707411) (lf 12013707411)) (node (lf 4228309023) (lf 117661972627540) (lf 4228309023) (lf 4228309023)) (node (lf 7047274535) (lf 882790749048438804) (lf 7047274535) (lf 7047274535)) (node (lf 3359035) (lf 140747420925972) (lf 3359035) (lf 3359035))) (node (node (lf 10671595665) (lf 9297969740255699828752) (lf 10671595665) (lf 10671595665)) (node (lf 48933166948361) (lf 963880283097595950) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911023) (lf 1062940781927301158) (lf 16040911023) (lf 16040911023)) (node (lf 3482023) (lf 1153029267752779812) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 117658347659294) (lf 1098986069003272260) (lf 11074183301)) (node (lf 7315234829) (lf 12886179904) (lf 7315234829) (lf 7315234829)) (node (lf 53332287332425) (lf 1135024767264325704) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872496543863466033208) (lf 17181925464) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 95118293082253) (lf 954870336271843392) (lf 95118293082253) (lf 95118293082253)) (node (lf 93696104730989123407855638) (lf 9371900839435329765406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 698136016963354636) (lf 876645) (lf 876645)) (node (lf 3449251) (lf 1153011673955860492) (lf 3449251) (lf 3449251))) (node (node (lf 14295670933) (lf 954848892573876240) (lf 14295670933) (lf 14295670933)) (node (lf 1581121) (lf 7822230229749414133804) (lf 1581121) (lf 1581121)) (node (lf 13282196222757368004680) (lf 738675561106538518) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3211591) (lf 9003056024455457079316) (lf 3211591) (lf 3211591))) (node (node (lf 1351843) (lf 9298023783451228373008) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 7822239241346715402292) (lf 1663051) (lf 1663051)) (node (lf 68727597867061) (lf 138004547862584) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473789) (lf 9076861023945032040484) (lf 3473789) (lf 3473789)))) (node (node (node (lf 10134560903) (lf 107214464679988) (lf 1099005860212703302) (lf 10134560903)) (node (lf 131403384971407) (lf 1753244) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827027) (lf 1117010369560117332) (lf 1827027) (lf 1827027)) (node (lf 2072701) (lf 140754334613612) (lf 2072701) (lf 2072701))) (node (node (lf 11745239183) (lf 1144024269602144328) (lf 11745239183) (lf 11745239183)) (node (lf 1405189058262908980) (lf 1135001675372658732) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 1892515) (lf 1130531059214909452) (lf 1892515) (lf 1892515)) (node (lf 3211543) (lf 9076861010750892507148) (lf 3211543) (lf 3211543))) (node (node (lf 14429708439) (lf 9371657637358869921808) (lf 14429708439) (lf 14429708439)) (node (lf 46734412128261) (lf 7822320301741961707564) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925227) (lf 747687708499165220) (lf 1925227) (lf 1925227)) (node (lf 3293529) (lf 82469278122006) (lf 3293529) (lf 3293529))) (node (node (lf 125906229502117) (lf 9150539902853831098384) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040730767) (lf 14362771508) (lf 16040730767) (lf 16040730767)) (node (lf 136905641205941) (lf 1044942876092203076) (lf 136905641205941) (lf 136905641205941)) (node (lf 774698305241579536) (lf 1153035864956862502) (lf 774698305241579536) (lf 774698305241579536))))) (node (node (node (node (lf 1597573) (lf 11275624604) (lf 1044949469739221048) (lf 1597573)) (node (lf 8486322024707362447522) (lf 95668787183662) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1728595) (lf 109964048269376) (lf 1728595) (lf 1728595)) (node (lf 140204444672215) (lf 138004682096710) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 92918464454789) (lf 94568939356204) (lf 140753863868504) (lf 92918464454789)) (node (lf 16308936883) (lf 9150359766565317345310) (lf 16308936883) (lf 16308936883)) (node (lf 16980353237) (lf 698140414741495816) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099734106334) (lf 936823494652919816) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 9731956873) (lf 1135023667417153620) (lf 9731956873) (lf 9731956873)) (node (lf 1126004372394033306) (lf 1116998271979421760) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 15638241477) (lf 1044920335231418382) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 738671707447132180) (lf 3178801) (lf 3178801))) (node (node (lf 14832345237) (lf 6641611572038928285712) (lf 14832345237) (lf 14832345237)) (node (lf 57729259987013) (lf 7822230230848925761582) (lf 57729259987013) (lf 57729259987013)) (node (lf 138554371817644) (lf 140748495478820) (lf 138554371817644) (lf 138554371817644)) (node (lf 3309929) (lf 1153051257046138902) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2483134469) (lf 138551552606332) (lf 1044942872669372484) (lf 2483134469)) (node (lf 11745468587) (lf 1144008873822109740) (lf 11745468587) (lf 11745468587)) (node (lf 990909030104334484) (lf 138551351017536) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 9372063017957162926262) (lf 1098992668690514000) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 11476787339) (lf 900827139937992756) (lf 11476787339) (lf 11476787339)) (node (lf 134152566751396) (lf 7822284265248361283614) (lf 134152566751396) (lf 134152566751396)) (node (lf 17114587295) (lf 1130531058946473992) (lf 17114587295) (lf 17114587295)) (node (lf 1157564758855778496) (lf 1153035862943596552) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 1220629) (lf 17046986878) (lf 1220629) (lf 1220629)) (node (lf 8523341855) (lf 136353804517496) (lf 8523341855) (lf 8523341855)) (node (lf 7986798663) (lf 85222083985428) (lf 7986798663) (lf 7986798663)) (node (lf 3408193) (lf 81369766608916) (lf 3408193) (lf 3408193))) (node (node (lf 1843359) (lf 7822239221555506102288) (lf 1843359) (lf 1843359)) (node (lf 57729796874249) (lf 1116988373153185838) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986913395) (lf 1107976778201088038) (lf 7986913395) (lf 7986913395)) (node (lf 3211639) (lf 1098968476817080356) (lf 3211639) (lf 3211639)))) (node (node (node (lf 1105927) (lf 10603749406) (lf 9076861041537218084932) (lf 1105927)) (node (lf 130303739076749) (lf 109961632383048) (lf 130303739076749) (lf 130303739076749)) (node (lf 1549304248956297300) (lf 14227767372) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 141303956283625) (lf 1130534363923857512) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 774698310208405636) (lf 12885450816) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 135802505322663) (lf 136350046027806) (lf 135802505322663) (lf 135802505322663)) (node (lf 942183) (lf 1130493675819008012) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 1062926485121597452) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283269) (lf 1134992877669023760) (lf 117110136283269) (lf 117110136283269)) (node (lf 17181450430) (lf 9371756731943835041836) (lf 17181450430) (lf 17181450430)) (node (lf 136904835915945) (lf 137998776074262) (lf 136904835915945) (lf 136904835915945)) (node (lf 3342663) (lf 7674584207470803320854) (lf 3342663) (lf 3342663))) (node (node (lf 1351717) (lf 963880281084330000) (lf 1351717) (lf 1351717)) (node (lf 15772246155) (lf 7822284277342989189172) (lf 15772246155) (lf 15772246155)) (node (lf 112434676557187077582389300) (lf 138005084799032) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (node (lf 3383707) (lf 1044926379994841126) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208417415) (lf 13087604812) (lf 140753461166150) (lf 11208417415)) (node (lf 1071952929991475342) (lf 16912711804) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1728715) (lf 9298276022413756923988) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 1130538762775740532) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11745222791) (lf 116561319460940) (lf 11745222791) (lf 11745222791)) (node (lf 499763) (lf 1116988376374771758) (lf 499763) (lf 499763)) (node (lf 1990851) (lf 1098963530625744908) (lf 1990851) (lf 1990851)) (node (lf 3408159) (lf 1153012773601722382) (lf 3408159) (lf 3408159))) (node (node (lf 118208171532435) (lf 864783497096069136) (lf 118208171532435) (lf 118208171532435)) (node (lf 97926681115941660810297348) (lf 954857684640301100) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 882795697320525860) (lf 15906726091) (lf 15906726091)) (node (lf 3490139) (lf 7674728322658879438870) (lf 3490139) (lf 3490139))) (node (node (lf 8412526040113556504708) (lf 123154966773776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 122059750981774) (lf 7822284278442500816950) (lf 122059750981774) (lf 122059750981774)) (node (lf 139104664330421) (lf 1071964473856475204) (lf 139104664330421) (lf 139104664330421)) (node (lf 810737552788455440) (lf 8781695105466144456742) (lf 810737552788455440) (lf 810737552788455440)))))))
set_option maxRecDepth 524288 in
private def p32407 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48860ec8222a43f147c2b8521da2ba022290dc0672412022290cc02901c53f367e4865f1f99485e0e8806522eb15048ba40918afa1672047c08f0002024290ac36100760dfa8f3d1e70b31484e2e186810c054846123831ea2bb45743a5520f8076478a906c1d10a8608228b3c1d10596459c047520b84de081a1c8c73b0ebe0e42904c6e70e761d7c8b8520786c6470a902c65d1f99480e7dc806723c11e863d0871aa36f0b2c32882b1227246da900d1e5011947fe3e691fd8dba02328fdd0e70ead47e63c18718a3ef152c34b918323eb13e42dd51f3a3da155a8f8c55723df0e4c8f6d1490f3147ae01b81891e4147a61388206a3cf13e430151e386c21454216837e9f8f3a5c1cc8fb923c63f1c7dc853b00ce471e1b183950eaa1f3436e808d011e00cc01b91c71e42476e0ce91daa3cb1b9c39d875f0725478e74b806704f23bec08591e1811e477e373873b0ebe47761b18390a3b70414085917d1df5114e1b1875b07211146228847708a5476602c8190a3af108422751d58b8614a428151d3831e3c828e8c42f06fd473e8e191c5a38a05b285fc369217d473601d808ca39701440ce917ca3930b4c8db47a18e761e842a951c7807200d476951c5a3521d6a8e1c53f072947068cf8067237f1e7c8dec08d05d71e0c37242e985d20c2c17551bb80d202d400a513f839e44fa8dcc603053e168a8dbc1d1236146d60e882cd0412455c2ac51b38e2a1bbe3e086eea36314dc0378208a35f074409882cb041246b60b691ab8e2e46a63d886f882bf07c40af82c4a34f064c33584a9067e1a4c85981aaa34b12d422550ed82a61284220460d86a243b2303c3c30a3e15aa2d1c60d09d6181a2cfc5a309d2167a8d1c5d70bb230ca8d0c40507fa0304081519f8a6a155a8cec52d03fd10de21b8488a33702e406d51998b8618128c9c5c30a5218128c8c34905c546368c69193232242128cbc4e7232b13a42dd5193a31a407a8c8c653211d463e39d87a084b31f343aa839283cb073c01f825903c946368c690890ca240728c6c6550c9e408a8c5c5c3230546260ae82c0a30f02e4081463f8172037a31dc63b09e618fa8c2c1d90f97153c11244678686119a397c7cb0e5d460e2a586970c7146061318269048203728bfc6390c6e0b84226517d817203728bdc19b032a03723ddc7cf0f7545e60ed8241006145de34b85baa2ab019c8aa5175859a08228b9c0250a0545c62a1839386c60e4a8b7c70b0f7b1ec43de516d85360c7a8b5c31904c145a60ec854d0a05459e10491658e8a1b728b1c075226d45868b089b70baa26ba8b0c5d70bb227e28afc08b0e0f1c1c8aec7cf0dbd1c8e3e08722a2b715548acc20722af1d143cc471f8f9a1c7a8aac3630726454e04587550f9a1b728a8c23f04f5453e6ef82ad1a9d45362dc810307fd1f4e2a2856c8f93005438287cd0d851b563e986d50f0e131236bc6d70f9119e6248867886fb0d841be514b86c60e3a8a4c7cd0ea9451e1668b10a28b073c0f2467b8cd219ea33cc6690cf145063399140a2870d8428583b106f945062e28488a27f0ab4286804303cd44f628583b50aad44ee0e8806f0596081c89cc2f70e221f343985137847e02fc08151358bfe1a2a899c177097206ca072c4bf06a61a8a070c0e1003203922fdc671096e18cc35045e98bf617a428151318656163c33f46b18f1a1e3c3a1468d8ce20d1c25986b10d42152c24d868d0afa449a896c4b3225944be2468457098544b633886b122570d1c351512987b619d425d85ad0d460c342c351278cde1a2c34685c30a46140a892c059070d1b2600a86c90d8d448e263869522431f743c2511f86a21a9288ec51f0709446e29082290add44662988558a22f14340f251158c661afa889c4c1039944462a4822284eb02fc13a8102a21f0a8c18f510d85360b923bad1030e651b36366877508c106960ca81a48d4b19c435247358f621cd21c6c3690719442e1b481d700b600c286ec00b00024372378c7cf0de11ea63e687a89a4f349c6928488a213440c3cd51078a5a016c1c447518f061d4286ec14321ba1182882c77322071f3c383470f826e0c7a369c6d30e1d030e0cd80c2a2031e7487fc7b10ee943f61588bf2a1e3076487850fb83da00c2878c2230a920f4237ed0f10df943e62d282808db71bf436d90f78f0a131a87ac54f044543ce0ec8224a1e31f7c3c250e58202119e11f828085fb11a4233830705fa4392877d0e3098d43b633884bb0b721a8a875c74d0dd71f0437546f38f621bca3d3c7c10f4d437686e86f0a1d319bc34650e78f9e1d2a872c4c70cfe438e85c8786a1c31d443c1870ca1bf11843a590dd8f9e1dca86dc74b0f9e1e6a5d6c335067a2eb286cc5d7065219f286bc23f04f943562a3856a8aeb07bc13145738ae6139c2ba50d38a9618e2868c7dd0fa1433e0ed81dd063d433611f8264a18327841458b7a8e3b0cbc86046c5a1860d6a11ec6c50e3a08f2865c1eb04c11ca63ea8728a1930dac1b68488a18f0a6c862c23f063d430e85c873ea1830a5416b50bf8a520e2a85ec7050e8b1f3438846d98db21d123c9c6c50f26139285dc421088142e63ea87d2a16f1cf485ac7df0df942ce3f287018f1e1c023eec7df0fb9132e3ee87df0e7913260c984ab066606aa232c4cb08ca1322858c58706321222857c3db07f9) (ReplayFast.packedGroup 6 0x431a38dc73b0e35059e74b818f02cd1d5623792568df3074488c827122b10e560e8827122b50e2e2be90ae844712dc88f41679e42059c7dc85351f56088c7d2927b235d088e7dc81671f563f0c32a83a91e4214d41b18e9703b201e493d8f5f02623bec1ca8fcb0eaa1d6c2a787cd0f621dc437c8461248a10a4218842f058e3f247d982230a520da402780af071549ee0c68e96a35f46bc7af5279808a44f486d91d0a4ef455c2ab50f583b20b8487a4efb86c63bea93ad1ef0aa949ce23f8454a37746ec0b651d186c2142c8e844398272122221bc439086d0dfe1b0837ea4e30744104522383a214dc911526f820e022a3e5c07f03b20b843e552138a46484a936c535072549ae284864f233d49a601b808ca4cf03ec01851e983a247a2932c5372415498e28585310aa93a5e74b8fb8a38f14d48f74e979d2e019c0b383ad0a6a471a92ec57f0911463e373918f0aa948168c786e6a24716e488f4fcd8a0e1552372c08704ae1b9414787830e493f1608580868f8f01bc8d747c5a1da07323d2c0650a82191c3e247958952448a37dc5390df51c7e158864724a910163e787a482cf1e547dc8fc502ce3f0c1d58e971f5610142a4871f1f4910160b38fc3073a3ecc7e2839907563a5c7d58643080a3e940398543240a3f2c16683910e361cec3e386150b7e3f32902d2051f89101628f822b0add100620084790809495616691390721480e07686ed8f9a1bb23d6c7c10f59474e12b851107d2492a8d6c2d3235a48323cacfb902ce3f0c7d587951f4a0eac74b871f8e3e150c03991af23a51ed62d4871b0e761ed23dfc0b301d91e567e181671f8a0eac1ce8e9724063eca39bc7df0e6e0c2237dc5790c2a1efc3e387cf0e761e5437d84e5002205b2928c6f90f621b8a927c5650a051b1e0e8810b04de023c8b2820282cf1b1c0b3524d826210bc0228142a417074490552438962134a91ec5c30c6d1b1e7dc86c700f201dc02f8fa50a863eac7af83632479489e28d8090a39f0ac42198142965313541c946c79d2e3ee402f86c700fe3e940c48f21006e47fa363cfab1f72017c7af8b2922221b1c7d2511186c64942363c6c71d2d3bee16791ce9653017c7dc91e11d2d1b1e03e924289b30b2c906444786c213620b3c1671d2e3f14223818d1f722ca41e38fb31f8602bc7d58f5f00e21b1c77d8643249d3bee7d58fb9165202bc7af86c71f8601c41e38fb306c63bec8e946c7858e0b2c3634efba49a1bd4282925c96531c7c7d5810500e22ca4058801d009e012c7d98f212222190c77d8fc31f4a152411182c7249944460828b290162012c790804f1f66007403883631f8644447d28543235d44462a482230ae20b1c28286f4965301c492a47c5872216fc30a92270e351d2e31382e8888f059c74b8fc5088e2ca2363cfa503b24442223c18d0d8d110e221846f088d1366217804508c21dcc3bb87cf0f061d2c3e2837f09b2185292bc46d089545d603991748d8f3ee47af86c71f863eac1e38fb300e2190c92b8fa50596493a92bc6c71f723d7c7e183c71f6615742b480710c86076411182c7249f474c926c131085e05b423091bb8df61cec3bc46c79ebe3ee43638fa51df73eac165854300e20d8c1ca875b0f621be40b6813123a51b1e2a4822b03b2088c7dc8ed313be3d7c2a4822b03b2088c16386c69da7189c22846c780e20d8c0c78125023e3c847698efb026200f40b686f70df21f3c3d886c70eb646ec270839496533f140b38b291d2d1b462a1807303a20d8c8dd924f0da1487e1b4838a96533eac7dc924d0a0a495c5948fc324ba487a930c39324bf03b43778758a4bb193492d8fca96532ca47d55257a4ae1c7a926d24d0e3d496e2a3856ca4a711fc23c844aa49b3eac7dc836300e24934929523d859648f41ca5259862609ea926cfb924ae01c41b181d90a92480c1118fb3058e49347e1525780e23eac92ac3630456494e7d2925183a2150c16592510411493637a91d28e3f06347af47118e3e1c42594d24d16523f0c7e586530a8e3f2428e8570a4a31c6c927c73b0ebe0e52926cb290c9a3f0a90fc0ab1311480e2a4822b078e487a37ac045085e04c41bf816d0e921f3437a41679f8a059c90144dd89ba1354911c2cb0411470e1b480550711136e26d84d909aa470c167875d244618528bad20723f20e460e8917482cf3ee40b392050721492e2bc8590a493067406e52478a3e15b2922c13102d9059e0b38fb8a487042c77d524189ea13dc018523f86c60b4c8e1923da41a47e68fc875c82cf059c1c8cfcb00ce044476992070eaa1f3436e83912477019c046520980c602321c8c03707223c828f5d1df0119059e7dc81671f4a01949048fab00ca47aa91cc4b5091147ae0468005247247ac7af523980ca0b2c0b684538df21ec422951ffa2e247fc3aa416782ce3ee28edc53b0b513f1e29d8392872301448ed4167820a042c0888efb02ce3b4a112c19d00a203720b3cfc300ce151c04181671f660f3401d856b011a147436f8fc90f9e1d2c8f1416781720d8c0ec854706d2147c02a856b00623f1c0978225230e0b1c17081a71ebe059c1c886faa46f15242b652358e221f3436e808ea467019c1c952318c2e140a917c067240d48b62e3831ea4570b6c16f831ea45313548aa52278e761f1a912c7cf0f2a1392911c7830f89)) (q (ReplayFast.packedGroup 6 0x1b4689f92b68d9f0bdc15692b68d8702e403a8227045a40cc80190a100de14dc91182cb0caa1c5c3a291a90f3244f482f910b025f04bc0b642099f3a42643618f110d9e1fb47e18209018a3f5c134803f04a62654368905f2066013c0c78fd71eb204c4156899103c20b1438585290de6487c214814284131fb4104905f009e063c8198f59026200f43fb8fc31fae0ab40f0870b0de6050c2148431243e14a48544fc3844e4aca3fbc04f049a094c1438fd7044e08b4899900321420aa429b8655227508263f680410da21fdc1298fd7044e08b410490328fef063c8198f59085e1fc47eb8227045a0826801820921411fc628c914521c20dfa3f6c075018a02c4027804d20be3f5c134825315da1b461ce907a8d9f42647ce86c31e2201d405786cf08a22612367c399022a424c95d83c9031e41ec82f90a11eb201c4020853523f63f0a361c6cf1f3a42640c78f59026200f40c78f592066026c05780a50732042405a80691cea39cc3fb8fd70d864284960907b0da2400a361c6550fe249943f686c2a4cb0e6493252c18a92148495fd221044207f477d81faa57b14b40fe46cfa56e00f47ce8131021202d403490330fee3f5c02686cf016201e4959d07b2566400a367d0331f3a089c116900305d2428416585370d9d1fde01e80c503be073c12982ad04d21fdc3e4c7c903c14aee02783c501614ae629681fa900704c4401816ca49b4a9c366c6cd0eb5444602283610262444492652b7831e3d6295ac6f30e154ace2a1818d031e40cc7ce87c71eb1082603782cb04114ac60c68f9ca55f019493452ad8a8601cc1389134a55709e42a690f2a25b09e489650dba1b6450a954d29322954a9e0388392888f1934223527b8b7e478c30a876d0e9d1efe03691dd101a1d648d586ef0f7e49ea3b5c04107ca1daa594c4c50d961e1a3b5c4130ed61da487391491651497e0368fc704e6497a952c29b05794a8e2a78220a543091c281529f88fa121c1ff529d88760e328f8c5350a1647c294dc4bd03654a3694691b2a1d7144405a804104ae032c875837ca533151428d856ca52f14742a3865b0ad94a561a6831ea52743fc3ad468789361a1a948c06f24454a3e24c843ea51b1e64945d14922554a262be878e8413142c32a8208a50f14243288556a28701048a150d98a2a0dfa38ad27123f20e4a26bc3950e2a135c86c5285897a0d2c0d9519d84de4672941c6550ab54a061c991ed0ab549fe3ad91a9248949f61158079016148f62a3865b247949ee0ec854d244200c4150813ca4f313541be51fba3f60e4a93bc5430f8d49ae1c483870a521102932c7990ab7156c26a8558a4af0b2c7e4523f887642fa3eac64b0fa948be2a2856ea427063c220520d809e47ce28f83888f8704c43e151d59b0636142444803a3520052367c1d1100649c4367871896532ca41be51d18a3615ba86dd0db236547060359264a36b14dc10351b38a1615528d8d12b23f2456a8a1c3e5228546be33385c30cc944d689a912aa35b14941c451ab88ee11fc1ff40cd819a00c28cec0ed2366081a8bfc06d22e344ac2a1826f226b1d7c898c71b040d44b62a682209f5711b47d551178a0e154a888c6f3002943663d685a8a16319547af4fab88e20ffa3efc54f22fd1f5629b91b48f9f0eb48e043958a6e0e5237cc5370df11f3603292548f8701cc8d644db80e2136a3e0c07322211ee633a90b08f6f0ea493547b180c249923d2c2cd0f491c7e032871e8f2f019490544dd80de13723c7c36923a91e36039923e89b301cc26c4783839e445a3c0c66922611dfe33791348d1b1a3489641ad832606b20f1c1cf03c507a60e781e883c3073c0f041e7839e079a1bcc36106f10dee1b0837a8e3b0bb438e41ab832606aa0d4c1930351080e0e88202840f0744103420583a20812349c66b0d251df633490d88cfb19a433e439786c60e5a33fc6690cfd1a5633586948ef70ed47d547478cb2484a381c7470e051c9e3c787268e771e3c3c646e78e761b9a367c7830d9d1dde3c187768ebb1e0c3ae47658f6e1d92365c7d50d950c263ea83088ec71f543b145c18fbe170239cc7df0e711cae3ef872a8edb1ec43e147618f821db214cc7cf05311ba63e786e887b31f341ec46c38f9a1b0a2e0c7b90b8113963cb84e488d71e0423547398ef611aa393c77f08d51b2e3be846a87b31d841ec43098e720c2214cc7270531005636580148d871b0c00a46cf8d9e00527e3c06d1f8d456e039920ca2b30eac917513383ae46720f2c51303c944ae0399170a24b065c899512386d2449288ec6712255446e1b4911ca20f152488d427580fa09d209ec1990279173633985cc8497076c125469f8ce21a7a350c6710d411a8e33886a284430764110421f83b2087a0ffc1d703fd07f60eb81fc83f3075c0fc41fb83ae07ea10ec1d904390e1e1b483868b0f19d42c3468b8cde1a2a344c66f0d111a1e3378686854f0774153442786da109a0d9c19703651a3e337868e87130da41c4438586d20e1287ac07f21e9431e25d91228bf70d342fd40e58ce203927e5c369220d0e3e29a836323e60e3a7dcc42108953d7e1da927882cf3a5c0c68166841314dc0e892770411059e7af816700e23ee27e4c06f03a249148d591b09f870ed48e84fb3816a03b27d5c04523a13e962be85989e4314948e14efb8692) (ReplayFast.packedGroup 6 0x44ce38381e6a15b44cc85080971d8e3c4408585590a9a018490c905f206642b47eb91070732023c8ef907aa15b025c763851f0216018401c90ad055a4b9c1578f590dba42a421d80592292487c1cc91dd20f5486689990a1012e3b1c788810b00c248648549033012e3b1c01d92e70dbe439c88192e31fae441c1cc91e32131486689990a11e2215642a6903325ae08a47eb90ad012e3b1c01d8f1100c2042c89990a125a2022436f910325ae08a47eb851920664adc77b9145049a0ab47ac921900a2008498252d78ab2147496b52eb845207f290cd133214239d473992190a324baa90cc2a9012e3b1c01d8f1100c2042c89990a125a2022436f910321ce39d4739837f085242643618f5900a24b047eb9145049a067490c8160a5a3025c9688ec6a5fb171c15350ad812e3b1c01c810b00c2021c36f910325c642a436e914903ce135497e92e921594bf604b8ec700c20e6497e52d7a5ae1f4a899d1331e214bde296805b257d44ce97b9132a62b088477d9220a267025c763810b011e0bac899531385d6021a988c0570a560aec0fe530f80aa0e1a986c10b22a94bb608592eca617025c0478ec6a613143495b53078a5a016c1c65305833a038a981c2eb0f3e156a97cc535075a00e42c2c50d25f5092e2c2824aa5a7025c763839907424b4c2b7526f83120b9a901c4f909d21822852c50d0a623f0c95b4995806a018493745598ab242623fbc06523d1156690182eb0f3e4be48528995214214c43fb8558a4074be49018ef7012e3b1c980c111011d4bfe02d921ea5fb0e4c83d52fba31e022a97bc09725ee3b1a97cc0971d8e265497b90a0a407265485080971d8e480c97bc3c121314ad695a81e6a407480c83d52498f3e0bac0475203a14a26548508531012e3b1c0339203020a0e4c8aa875d00661e7c9245203812e3b1c03390a5132a4284298920300aa417c2859274a407025c7638067214a480c7888fc70ebe1d74373879f011a49264ca90a1012e3b1c01c803b006e3f5c82f8f590a5a0e3421d90990f6e42a2901c0b9012e3b1c901803724923d6297ac53124e9480e4ca90a1012e3b1c03390a50a6248024cac0971d8e480c08b909302223bdc977905f007641ec4ca90a50a764bce0339200a5e3096438252ef8a3e0f0c8e15203812e3b1c83d920307564262901d0a520f6480c9569002a4074bbc82f90a520f614ec04b8ec7240639d4739807d25e23f5c01c9154a5e3016c960523f80b248fa977d0a520f614ec04b8ec725db00ec8aa52eb9fae014c960c229258147a629e91e8a337067408d919aa407480c78852cb8116104c3b086e0a407025c763810b214a4b2c0198003007200ec7eb905f0a42480c36e808f07320e22901c0971d8e042c139806124054b2e9658ef7012e3b1c08590a500c24b9c36e914920f626547e352e3855e4b8a974c51d0cbe15aa965c0971d8e042c852827300c200d405a92cb25cf025c0438ec6a5cb14641be52e38a2e079a970c3a107254b7e29d80350226455296ec15705814b6e14d82e68eeb1dd417b52b5a56a050a96cc42f0fe14a2e94586dc932b025c76389950742015482f52d78cbe42b296ac0971d8e0ef484c52d38a3e417a968c3b721314b3e1f28412a59b1d741c952cba4061b72964c035020e4b224cac0971d8e0e641d08994a59301848a98fc6a58f0e942aa52c580d6488a961d28b20054ade01f825322894ace02282ad03cd4ac639a82faa4cb01bc1659270a44702d4084919ca3e30e7c03891f0a3f714ac0fe51f3808e0e7c0f39109233d47b614d834905cd44ee236844e8f93055c85d476b82e604f2097c22d009a01e49604097812e41ec3e48fd7025e041484c811f0256049478890931dee01b41d1876a8f7f14840fd476b8ed63f2c82f40ada416455c89e4097825e1efc83d913b025e02b404b83990f923f5c0268e751ce610241e592c1200645fc08f8f10a2770e641e390a10a6a44ec788806d07261d74899c79f226544ee08f812ea26742643fb855a9f87440c3cd85548f9304bc08f87c9256121c621092388f9304bc0928f1100d2073c0ef812f1dee09a401f8253016a063c7ac8131015240cc15688710f911fb602385190d860ab43a986d303cd1efe09590928f3b01cc2a191e88d8710bc1bf4209876a1fc2097c18d20f63e740978f1100d2082477b8049213211443ce87bf200601e493e80b12142089c29a83a920663f5c1c986550a1a1b0a3dfc069009209bc2a187bf21421fb41c9839d132b47cc82f47bf8a860ea489a479d87323e7478880690f3a428429a83930eae439c3df9093078a417c3bd92b68fef195481947bf9e22043c4fe479d87323e7478880690792424c08791dd0ebe100438d85450f3a400c1158079080208840c7826b0f7d1fb63af871b0f3b1364819412f825e114459e412f815e04ba361d1ed233d04be84c82091dee40cc03a804901723e7436186430caa194c85090a904561474801806f05961fdc38b91a9025e15aa368c3a3072504be27a84f7025e00c2367c5450ad51b0e0248f9d0d863f5c36787330e621cd488187450f3a1fb436890a10456400c3fbd15b20f51b463688fd68fdb01d416382cb200649f495590a1214a143429885528d9f3f5c36782c70fda0b2c850822b20051fb67eb80750aa2143411892ab214a14c42a9879b2206))) (q (q (ReplayFast.packedGroup 6 0xe7c28591bf259a01cc2a1819b032e1c643cf91c1040e4b1c691826b1c6e4eee0908102a37f154411b48258332066c0ec803106d213b48df8cf91bf6386402088251b1e07ec11382291982396408893b987724ede29a9154904b06541298824a37f46fc44a53b59f861e0a8dfc255114922562768369112a095c452489599ce33ac66e851103f6089c1148c9519ea00ec1dc80670a6a46fc2aa48938332066c44a889300614ece12a8cdca763066c0cc910b19ce00cc0268c95077215549d7c79f05d64eb6046806719d51dfe24f877e8d9b1b3490353ab841608da9d4c1570321278e22b845913c54e9e4fa845914094e961b6844ca7471494291843ca7431244362867e8e831cbc3a045838cea160c244539f82fe060c018539d884210fa9bec2bb26f94e6e1228280a73317ac2fe8502a72f12a482f912109894e5627984e70c11417e19c905e88f311fc23c844ea72706b49c8c6fd09894e3e3ee90b5067e4d740d685a501ce101a939c4b524e6101a9c6c421271712d48d2844d0c1e058c8d35389895212ac5625387868a0d4c35f5385a0923aec1d09066a70703d42005381894643a29bfc15105894df629581fea6f708341175379896a101a9bbc5b904fd4dd61a882838c3e12dc350427f85060c3413f5373896a05cc22753718c3e431a9b7c20b05d14d7e319935ea6db054c21f536b89661ab49b4c3510d454d9e2a7821ea6cb109409e536388de113a9b0c07d04394d7e0be82e6a6bb0cfc2568694a6b712dc88e535987ba030a968c52325a216728fac4f323e943e607390f8a0bf12a482f4781892e1e023b3c6d90ecd4d5e2f9868aa6ab148c048535387ba03c40615351842e46429a7c3350d254d3619485dd0cf9033e06a80cea69308fc07b85b926914d2e11f934986a20a029a3c1eb05794d162a4856a819f033c018534383d608ba9a0c29b05814cfe292921ea67b12b483d533b89361a2a99cc20105a94cde2948388a66b153410f53338fba1a52998c265265f098429381fca65b0544160532b83d60afa994c42108994c9e03e8030a64b026411c532382f61142261c7d90e76130a990c33f0d2642cc0d6531f8b12099298ec61119094c6e3f090b90ef94c2e1898262a5cf108421e52d5861a098a8ffc4950baa19f2868d0d10cf942a632b86d70fc5428639387e4a1270d0c140507b8672417e3088692a0671f5c3b283eca00709847ebc2430b313f1602c91ac9ed7148c30284f90b313d660b1860f05cd3a6e105827a9d2714840fc4e919eb23a4c03980711d213a4e7ac8e9b00de3a4a7acc06300ca019c7b54ef780ca0eac8ff4ec78a324ada73ac42f008a437c1bf46c78a42156602681fa886f4b8c157877487f7147496141a380c23f120a4d2b30e0e023a09ac04725c643848f14097a15205243638559012e3b1c73a8e7307f60fe409a8033007200ec01b8fd720be3d642908437243d04d609a85590d8e41ec04b8ec707ee424c1d390a125a904d62ac86c720f6025c76383f721260e9c1fc83fb2142052409a8e751ce61b7c36e9103229244ac1c9900309aa076403e82291fae40cc95b8039228a079c77b824d055a02e47ac805101c6068c8648489027200c2854d0a1073241ec8ef90a8a5ab045c04550a9829242a41e190930732025c7638117011d4b4e8b68608a153025c763905f0076052409a85690ace0e6485086c70ab239cc1fb83fb07f2424c83d81170116455436f84d50a86439c881837d06fe400c1f2842904523bdc7eb9033017245140f392e32566093415490a91eb2182402891410346038a86cd2b70222457a850c09721423b1a0a4c0971d8e0524850c06720f505260a4907a826f04dc1534149812e3b1c85080330076417c01b8f59006a3bdc86c8fd7026a1b1c04b823700fa02e41b481d70062052498350a1812e3b1c85083ad0a6a479496952ab80fa4aaa969c097011a3b1a86cc0971d8e428483d83ad0a6a019c01c9200a15b00e4088915f261104d685680971d8e04d47eb80390ab21b1c84c900300ca47f486c907aa587151432f856ca25b12cc35050d9a58642b604b8ec720f60eb485085590a8a4b4a09ac559012e3b1c09a839920f60eb485085450a4215ba09ad07b012e3b1c09a8f59006e15643639099200601948ff4f9d8866436209ac559215a025c76386c72132400c0328f9d026a4b0c36e912d01191c561638714a58715643639099258544b601d803520be3bdc05c910aa15b1b1c03d907b012e3b1c85690a1075a3e762ac86c72132400c7ce87c1206542b62ac86c72132400c83d807b1f3a005c29081fd055240cc26c82cb0e2e1cd417b86430fa5426603e912c9e2314dc32a913c8d8f40cc84c80971d8e3c4403090ad20064b547ce82cb0d8d4b560c492e6a5a313e43045099a1324b4482f5099a5aa42623d8c6dd0e8a1ec297fc6e7011d4b5698d8ef71e22025c763930b21424bbc849810d25aa4bfa985c0971d8e3c441e0810b25ff4c2c8569003012e3b1c78886dd0e8a4bfc3d890a0a5ff1b748a4931b1dee42b480192ef21264b5497f531ba132025c763907b075642b480185431e224c6603091e513294c5e01b83b70d854c1602981faa5ff44ac83d41e1855a0782973cf59012e3b1c8569003006e3c44030810b010e1b743a2920b0a8641ea96bc52d25fd486628b82b3010e) (ReplayFast.packedGroup 6 0x2bbc96183e91c110fee2a2822104d6488484c811104ae0c546868e3b1b3e02d437083fb0b4e1c8c15f8af5051a0bcc575412d813e1514088825701060964019801f08ea120c11487a31a1a04b439080b50dca1b7c37480cb07d235fc02c851f0786181c88d91690bca11023d1c1111c761b841fb876102ce360c1f383a708251c862c9809f0a8a044412b808304b200cc686812d016a1b9436f86e901960fa46bf86070b4e16c487946e58066068a2d3c6430222095c01982c71c761b7c37186e90e6a032c1f48d7f00b234bc17b82b11b3e197c6cb45938b2608a46bd4593813e04440cc819b213235ec8859107073234446e3840587d243aa096c31904ca04b40b383e7132d0a3e21982b316ad027e04f825900660a3c202829104aa144c8a287050f52164c662804f1bfd164e13585790b5214ec658804f1bd1101618c826504d610142d385790b2632548e987a30f52476c6584593809a224c2c98cdc8b4f33140268d92880b14440198255228a1c1438487a90f4e101467e8cc50b270fa40518aee880b15e42d491d311310a46148805b009e3282148ccad009a35fa147c09f04d60964019840511260a4428991450e0a1c243d48723051e09ac0888cfd0af222642d44405813e09ac12c81990336442c202811119fa169c2bc8ceb0a76019c2d483930eba1eca202c05703360664885826b006610142c986e50b4f339c1d08cea8b27066c0cc910b0b26022a202c19b0332442c20245938dbe1b848738723051e095c20acce719b2144498b8cf0880b019c6758e1d04ae0a3c390840523a637a2148c033090e11f423a848311263374088828f0e4a0bac5af409f8f6a027c5a785a71942044418c826504b220a42bc88930336065c71d86df0dc21014391876112f20a441478d0d0662040c091816707ce104c20a8a9b0b260ef424893b189564e4a71dc1110066121c23e847509062d7e043806723a92d3e28985a7013e0c6413282590f6a20a42bc88930336065c0f287090f4e1c8c2c8897907ce2d3c65a87b919312d3e2d387b50222224c243847d07fa0c64132899b02461fde243847d080d1ee609181028b4f027c18c826504b21ed4414889308ea11f424384830f7200cc66e8c950a26451438287450b4e1fdc67045a78af233742898033228a440c3cd8705039e007400f83151c7633d42a490f319c6169c673836111321e4c2de85030a3a33fc15f82af16b5226629d8cea8b4f338c66e81cf003a007c18a80590a3e336415e8503055a16f444c8b4f0f2614e42d38d030c562d7a71dc5310aaa0f04678409f8632099412c87b51052224c04f8cdd0a26013c2bc8033228a1c243d38591277a2d4466b827301462ba25a8c19b032e4eea04fc259009e0c6413287b5105215e4449819b032e027c28981e50e121e9c39191d30b224ef44bc93bb1a2925e61398109051d027e027819b032e35fc1f48b5115de09cc04f81031a19027604e89969053224c67e8d93105225e4662804f276237fa4bcc82919fa00cc088897903ca1c2438686eb1c754ec61f48aee9c770bac67e81111c76048c0d18d249c7738ec67e48298a2633f401981e50e1a0bac3a88829009e331408893b09c7738ec1f3889ea763021c0338e1c913f032c0048086905333f40198dff07d20df441480a3198920a61d08e1c8f6b0c641328199032a066c88587b51bfe33f41f4825714711ed60cd819922160964026831904ca15e4414889f19ce325428887b519c208842a48ceb19ea0e8403392f4913f095c5794829809a066c0cc910b1052095c44f8cad02224ec46d282710a7a01941478711040d4ec60cd8199221608a46fb85311a4e3f3490293009a4f0f046f9489f84ae22560ca83e9147120a62bc804d033606648858ce7192a14443da8ce1045233d429893b08f6b09c429e80650f6a081a12cc31904ca0664187819b04b2349c0eb81df22164efc018889f1052095c44a8cfd19c209f413888b490530c640ca830f19f239ac6fd8e19278209f46db827110514f0629d8041044e08a46608e5902220e849d9c06701164b3690291b2913f0c64132889e9a4f0c641328893113f06640cd93c09127224c9d98cf89127094c12b8d8e904b2094139826f1b752096243847d08ea120c68782711a4d096618c826503320c3c0cd8825259a096413d93c322164efc4498ce119ae339c675806b22e20e7c1d08cf5045a3252449c257113e224a9e1c30f06320994412825904f64b340cc819b278a095c9e1889300620da444fc89f07d236941378d14a78b338466b8cdd04de095444953c386320994966825711454f0645293c2a77f06640cd93be84b34b3418c8265104a0fdc0cc819b2782095c44f93bd07ce0da48858dad1c1a00c40b3854300e613bc0f283890e0a0e6412c53c187ee06640cd93c119ba095444f93bd06d24f0e4518030a7830fdc0cc819b03ae442c01893bd12154efe0fd81d709da00c2450c33306b5227e0cc819b113e228401853bda77a0f9c1f18ce6a77b33bc1f48deea59b0c64132819903364b340188cf903ae363c129819510454b3618c8265104a36dc67c83691bf63864020854300e64b346c782530a3222848a283e50e0a38dc3a2920b07ee348a966cdb71c32150c1b48dfb008213b40fd92cd1cb208b4660811107424552966cdb71c3201cc2a183691bf6)) (q (ReplayFast.packedGroup 6 0x32c4656812d873a32e2064c0c907420edc70840c99bd20eac6f94087810e03241e083ad1c2103260438cb1075232e204fc3b91a4d021e04f8725082a04b4043819b0332442c98082eb0f3e393c9318df2813f1c9404f812d010e044401a80090a4e15f43d983f71a2e02d44ca86df0dd2167412680c88f671c94096808702221eca043c19b0332442c6738899010e33f244cc19b0332442c673853124c61e6467591492465021e01d8ceb010e4eda44ac5250121021e0438746825b1c9420a812d022222543d18d86825b33742868ceb0a6a019c93a409f882a33c4392809f0e4a04b420a8d86912b1544243847d08ea120c8ea90ad214a01940308e1d1b52345c11c9098905337a43d18d7e813f00d43da81990336442c04f93b71bd1027e01a809f1c1a14d49d9409f813e450a3dac117022233ba3d9c035276d1e8e03392f88e8f042c0888cd68e4b105465c4723890e11f41fe439580e60e52384c0b50212497a2c9c57d0a961a5c1fb85bb193209ac05a810900da498220ac009063206640cd84150b2632546568525221609846509309214a440c662879b0afa156c3278cc719a21a042cd45938b261c8c3848ce68e4706640cd910b0e12337401c93af0ab51c2698193008b27002418c8199033619543278dc7221609846ee819b0332442c2c98d05025a367a2c9c6810b3d105620a86550b2632a2375c6eb0a9a152c6df46eb9cf6153c6dd45938012105432a85930c92193c36f90e7259a14d401d850b06fe0a3e214828e8b2700ec67181110116019c6e544158a1606640ca85930aae3d7c3cd879f21ce440c1758415192a326c0208ec706fe478c6508429198e015c15d81608b2714d42ad879f05d632c420ac03b26024eb2202c57d22d10a3e7128e2b0e8e388212cc5330c92155a104c1f504c107e620b81cc834706640cd9240813f1d4c3739300813b17c4220400984b200cc18c8265001233e404e8dfb013e3304026804b1126363c6a481a3014207e471b83c91cb2392c217820883f304541f28996834738640ca8a3701970e74725409f80120c641328259013a37ec67c80330222027c72c93b91c31027e6fd80cb1bf6068c6c78521013e1b7437191490e6a38648958db7045215240fc92210552375416382f70c8615b20d1cec70e1a0bac98080cb8742386204eccf90066016c02780591126363c6608d49013a027e72593010756386204ec6df220607846ea400984b20c64132809f0012032c0d18257112a013c12b803305220a3c6f793bd022a0272147c51304ae4adc38486eb07ee345405a81090191032e18c826504b2027c00481a304ae32e420284151962032c1f48291195a144c02c81e522061e6c1478cbd0a6a0ea42aa428f88ea120c88d85930881032e004809f04b20c6413281a3080a10546588cb904ae00cc391829103ca1c24375828f016a04240654723873a2dd220ac259013e002418c82650346101439183e908291c8e1cc8291195a144c1e18cbd196214d47e181e4882b096404f8009063209940d182570dc1101612b831904ca32d41f38b80851f0fdc64c41a380663254027804d0096339c4498cdd034633d41478405277a33646738475090633c421f842f16fd10162a283c925d23412147ccd919ba339c23a8315090633fc1618445051d068e288878322061e6c675839f0a6a1552004c00919d6002404f8259080a335c0d183ab19e1068e019810b00ce022c36f90e72206105466e8513034510560cc819b2216015c20a44058066021c3918cf507ee33bc1d380670116455436f84d50a86440c67090990452068e449914519b9021e08b83f719dd002604f82590066044400480870346101439183f71a3d1c8e0338507075a14d497d440580ce04440198723080a37dc02d8d8b03ca4c4c386440582220e8420247238a0e0eb429a918f1329068e0198e150e461b7c1fb81a31a2d1c8e2838487033211f423a84830336439c88181e523aa442c6f483e907720df2372c2eb0e490fee8b28994810f021c37280870012096418c82651c1a095c041872116ea0fec1e74721877e38521fdc05b1b063854096d3090e1a0bac98040878012095c12c831904ca2e04033811107ce4ef4719805b25f2059a004c11104b200cc0968513256e1c3417583fb0e42144c95b870d05d61c24375811104ae00cc043800901961b961f38e0c87f704b428992b70e1a0bac04f825900660fec86c899500ce0fdc68b43fb87f6144c95b870d05d6044401986e50e43019c04346e584ae0c641328e2103be11d418a84831c220edc6f48059058634ec22082b308622d5a1fdc513256e1c3417587090dd6044412b803307f6227a2d3c5a71c1a0ef470845a7874e0eac71743fb8a2600cc18c826507ce0fec02c85a707320f0c86c80671c19169e1f38513256e1c3417582570b2638bc98083ab1c19164e88d85450c0e4ba42fc8b5b1bc60ab46a943fb87d2144c2a283fb25d238221fdc39921b2019c6f4412d8222095c12c8033063209940cc84750906066c09683fb0b26442c02b852103e2169c37083e91b8e369403280870dba1d141c88e050b86196c21f86088dc3065451c45a7832a28e41f48dc71c0234dc1588b5a8b27020c11743fb84ae0c641328af2825b095c04f8259063209940cc83150336164c09683fb2216015c2908e930582) (ReplayFast.packedGroup 6 0x15f42cc83ff19a21a04663851506fa1d248a4912b194a1b86114909883bf0174243847d07fa0c640ef82610012021c02e9227088d164e6688681198d0dee117856e851f01742d3805d0f6a0a3c67580670332066c1bd8cdd221615dc673808b0dbe439c914837c86f7019c01c92ca851f1d1c147831903be0984370428f80ba021c2238009090e0c6423e847509060a3c13091d525be1eca147c03500ba1ed40048087088e06640cd910b0f7237a42c982291b52372c032808b0dbe1b74873874506fa0dec1c88515051d164e0cd81992216164a3dcc05d006a1ed4033915300ba1ed4043844700ce066c0cc910b006a22d43dc912b072649e46d247b98336066488587b8916b019c90e47b9879a441a3a3c05d0012021c3a384468f67489c6c94747849a121c23e86e5a44e0ff22c9c3cd1641111e67a8cbd1c6638543da8447074e06640ca819b0b26362c88583cf14bd164e03383a7006a1052223c067074e00d40cc819b07ca37dc8858d8b082b48a486c428d895a4c820d1c17d032104b6045916523d10176043805d197a33d40888035082a397470a853b1c8e0eac8aa405d882a002418c8199061e066c28d805d04c2075c885828d192a331465681a31962111c0f682290062329413e8271025a1c244558b4f1931111e662853b033606648858cad00820c64187856f0ada0e643848cb919322d3c13e9221058e111c3d98cca888f15b4321856f073249ec66393111952111c64d41a3998a066c0cc910b06320c3c2a485470346329413e805704e2326c656847d08ea120c65c844b087e10bc5e2428d851a10543fb428d8336066418c805d04c2442c064828c8aef00d401d8ce6851b066c0cc831900ba0984885824d0012146c20a8195061e0c540cb8123020609ac13e8549220e08a420b856d21e20734321835706be197417381890aee044498086e5051915de6738ceb19e2340c66c8067085e1b320fcc9a313a60276142899a80bb00242cf847503f21a2c0cd81990a36167427d84fd006200cc278809d0aee105418c8195061e01744cb805704fa164c2b586b50f722094521459387322d3c3a3808f0dbe439c45a8ce70b2633fa45ac8b50b2637fc6f492c91a2922d67108e79259234a22c9cf9d241e34fa02ec00903f2066c0cc851b0b3a13ec27e8031006602742bb805d0732164c66e8d7f1b0e365c980915d241d164e2c988b480bb07e4004809d0336066428d859d09f613f4018859f08ea1a2c2788577082a0c64187856f0ad608bc32e86b50f720a0402e48b596ba023c36f910325c638047638cfe8b2704446738ce319fe04d467841f98012167c0ca830f032e1a042c988b502460d7c0fc4b5f8a7645525aecce31b96371c6bd80670a3243625a7c19b032e106408148b58632105418782810012146c2ce84f1116a08844128afc916b164c20a830f08fa00242cf86810d46066c0cc851b0b3a13ec27e803109f2027423a84830ad222d491e87df045e015c0f8939d0c1122d618c8415061e0a04004859f0336066428d859d09f613f401884f1013a11f418a8483032e112c02e82e5045e061c02b819080bb0c3c18a899721e649bc02e45938012167c340819b0332146c2ce84fb09fa00c401984f1013a15dc20a8319061e0c542b5865b06be164c4cb805d0f720a0493790f28f73032409190c1183d164e004809d0aee105418c830f0336065c13e87b90e8e22d473d8dbb1a4a15042c948b58e8e370c29e8d2b0b2701843cb85930e3202d41758cf119ce0edc045459380c2467204ec51b08ea120c1e18fc5070a16742cf84f1013a181a2bbc415192a00242cf8cad198a146c18c830f0aee265c13e851b132e32941388cd10d0232a40eb8cad08ea120c6638593116a015c0f88c9b088a10cc1588b9e916b06640cd88b50061164e18a8e930b264efa4cbc3150a9208a42b68e93277e17cc2c9c057058115de662851b194216742bb851904a6073c1b08ec70e0a33442c987930a7632c22c9cca919420c543408cc7057e16fc1578ccb0cba2d743298cb8882b002420a92270b251c9601c803519b9164e0048415112a021c67a8cbd1bee00d42c98d8b0a32227c39290d8913f0e8470a472580ce38522c9c52701211056043831904c2164c3928cf5082a044470a803500ce20368ef808a8e4b15142c980090afa0c64130852703ae11f418784750e4a227c40686a11132166434585e30be6140c00f92ea901b120c23e844b0a8a0c6413080090a4e075c2be83150cbe1734281899711320fdc8838747083220324cbc00906320984293857d0d4e166244fc48308fa112c2a2819b0332442c293857d032a0c3c23a8315032e15b411481ed03d60b940c3859911321a84340843d02c2064244cc319061e16ec1fb827a8e4b15142c9800906320984293819b0332075c392856d0ad607b401883f708321d1c40a4725801215f418c82610a4e11d432e865b0d1616622c9c087001215f418c82610a4e10540cd81992216075c64a8cad197a15146588cb90b2600c4281805703da326c2b6842f0c861c9465280730f6632e465886cd19951c963218cb91962488484c861b1932332c03686cc8b2715142938593194a08a42b687250f671974668472588fa120c37445938b2632c2374c44b1251164e2a18ca922ea332c2c98cd0882b066c0cc910b0192)))) (q (q (q (ReplayFast.packedGroup 6 0x17c013831509064cd416386ef23ba1d5c3ad91032352491464d8711197a4c246508527262245a431585cc8e2315f418783150a364a648b4861b05cd1bbe1cc83a90e8d10560208395194a01fc23e8483089a325405a805d00be1054106821b0e2203b43778759072e477429a83990e8f474465e4711992a0c64372c2651982095c5c746e1912a32b41ce847d090611345bc922707a110560ca847d0906010403f844d14810e560208543192a02d402e805f2339028630f844a80bb0174050810902163252050c05d0082028464a8cd700fa01ec6758ce119b6338c678828f87561f02050c05d0222028464c40a78a860e5a050c04100fa01ec23e8483089a044402e8c9f194a0654187831519520b8c1658a4c80bb010403b807900ea0174050818f014e04246888d0f24ee3422053cce319c249dc66c40a199d6042468b405d99b604246854041808201740508009052202bc05340a18082002402e80a10522028c05340ad851e02b41cf83b51c210a3e6f48df7075237ca056c7f91c2902860cc819b014213b427780308143002402e80410522029c18c81990336105401884fb014208b414740a18336066420a803109f600242ce80ad0336066420a8031001201740208291014e121c18c847d061e093413082270dc20e546f48da50a6a01cc05082911b4a0fdc9118d148dc336cc70a854300e61b841fb92231a3d1b86243831908fa0c3c050439586320c3c1ca827d16a22094455839f1b52345c70e91c10e2225e21cac3f7072a0e7c6d48d170a6e4b121cac195105d02b60cd8199082a00c427d800900ba010414880a70632339c675859d04c2089c1168ce119ea338c29b8073073e142c1ca8cfd07ee33c466b865501591056004831903ae13f414742918a4a013c1e28388814f029c0ca881e814f0c6402e8415009a09840538291009606543708cd904a62872370c48308ea012c21f804d0dca1b841298cf1076a10bc0528b228dcb065450e429180960134041819508ea120c1488d2f1b0e10fc37244158332066c4458030814f017405387490e8d029e0538cf50632075c00e82611b16094c20a47f9873a391a3a3c0a71bee01740ca84750906063c723843f1a8a1b962178a26814f010402e8009090e0c6423e830f0a360f242b785450a92028613e8b51080d010602e80a70e4601040508e3304561fea050c05d014e07643a480411bde33bc391819903361d1c84c8d1b0212028402680311c1a0e7c3f980ab10f902860208cef014e1c8c3a390991a36042402e81d90e9237bc004857d08ea0c640ca848304c21b9420a8aef0096028457683710b3a2bc429184448e8f017405381d900121c8c2be83190332066c113826101461d1c018404180ba029c0ec87490ff21ff41158227100e37dc6c58e1507ca01041298519228a0e6c870837c900f121c23e84750906201c439914321b61d4c29a86d326124752439cde91afe14d4984850d1f85201e1d283b11bd11ff605387fb0e451fe605387230ff21fee84c929e8ff3017405381d90e92339c115822719ea338c66e80a3008e142c1d88199032a33ac29a92c70f36439c881837f03ce44fc21482a902c23362372ccef04a6059a370c6e519cd111e0be81df8c4e0b9a053c0a706321b8413081df088e33ac3dc811513351ee6243847d08ea120c675825323a91ed668f826f1b651ece6bb91c11b151d260cc819b06d2013c018411f8d4e1a2a053c48708fa0ffc3a483190dc209840ef805d00121ecc39187b50ff2029c1d2839b1bed029e08a81950f72028408f89548143029c050894c8f7306640cd87b88ff306640cd804f0f7300c408a811f10211ed600483190dc2098491347b399c206640cd87b319ce1494027803109fa16723d9c54307364ab467e9227251a33d23a4c4fb06321b8413080090e8f13b42ce46e584a635fa370c48708fa0ffc0ef819b0332442c0eb805d009a00c437086e519ce33841cd811f0a8601cc0cd8197020609ac89a46e5833606640eb804d0062045408f88148dc301746758de9022a0f94403811f1b520c64187827b1a2e09bc45641df9c1a36b4677805d0012121c18c847d0336065c039854303be04140848d1b02060ff42db826b0afa1b841308167040e1c4c38c91030eba4c2476392b7225638cc6f785050a2e0e642b5804f267e166c2f88e3e8dc3150c03981990336442c0268def040e1c643ae912b07320e7c058822d1c65077e0ef844780ba121c23e811f07fd10560cc819b10de21cc018428f84c216720efcdad00ba06640cd819703be040c135828f03ae013440a8030851f150c0398cef00ba0c640cc819b04c2059c12987f50ff2081c0188713009e440c7638dee83bf36b4677805d06320664187819b04f6346c13787fd0ff600c4026826102ce094c4c74087855e2baa02ec05d03be32d470680670dca1ed46778087088e121c23e83fd07fe0a3c90d8dad0dc210540b3428f80ba077c2d38cb483bf0024043805d088e121c18c819908fa066c0ef828f0f6a1b941fe83ff244e098488580c90dc21d1c1f28de9243636923a3cceb24363382372c19903361c948858576851f077c043805d088e00242438319033211f40cd8c9507ca32b488582610dc9077e004808700ba111c28d8487033211f40cd828f192a32c40ef8ca1221632b4020839b0e46) (ReplayFast.packedGroup 6 0x17c02e8cf51a3e00d43fe808b0dba1d143668d6900fe36cc2a187968d9b002468f8cf500821ff43848e5d0afa017402f803501161b748a482330a4e0094013808308ea058c90380811cca1534366826b100f1ee48938fa48f7315f48bb46cd8ffa017c01a808b0dba1bb47d942338082017c02e87251006022c36f9103046638543dc87831b0508ce366805d0e4a200c9db8041010608cc10a805d00be1c94004880301161b748a486df220600946c58cf51a3e3b1c86c8709240e37dc28b8e5d1cca20169448e6090071ff470a83c11c211ff61d683ab1c8d1d666868fc71b251b360ca8a2a87f743bc33f421f9b5a09bc68d416586320c3c03e8281043d041e0298106821b14941b48d8707820764243819908fa11d4241819b00b200c48ea807f0a6a355c953875b21fe0e34214843b08c2193c6cb41078a4e097c0fd40cb824a024c0204097802e012402040858332066c27d84fd00610026042810d1c6e025c6608e190792396472580cb1bf600246c785190732041c873879b233e19546ea4107810a043471b8097198238641e48e591c96032c6fd80091b1e14640238399033206541bf86c30852352402581610552375432a91f2812f392c70c8067019637ec0048d8f008e02141cc847d0906025c6b6844d011a021404180cb07a238646fd80091b1e1464023839908ea1b7c36e90e72292483c1bf9159254e39bc2148e730a7614742e1865b247a39ac301869721d1025e70c8067019637ec0048d8f0a32011c042839903123524361915d24d1002604b801700a6002204bc0cb1bf602141cc810d1c6e041c72c83c91982386401d806702ca025c988822907f6023204bc10d1c6e02140838e590792330470c80670732352404b822924d20fee9458db6812f02141cc81071cb2043471b8e4b1c320f24660806702ca35240658dfb085e025c2908dd50422496c73942118c9a1b3204bc6430cb61b3404b4165820e3964042810d1c6e392c1e48cc10732032c6fd8e6f241e1d3c87f842d1baa044e3298460820f075c0658dfb010a066423e84750906066c0838cc11c96044c737843d085a059404d818b00624e9448b41659c96044c737864f019637ec70c85351ebe3522089c085020e330472580cb1bf6142c1cc8dd50caa044c73a8d48822702bc98841079c3214d403380cb1bf600ec042839923fa019c06581131bf5032e0868e37019633e409487f88197043471b8085078a330401a8e1900ce0f0c72c853507324802042c7fd02ca021469180750421025628b82b3256902160b287fd010a35b403b8210810b032c6fd87fd002e041c0428cc10072363c2968388810b041c0658dfb0ffa005c0868e370632021404a812719f2099401f8758810b041c4028165019637ec08280850ff2330467c803d100d041e08387fd0132058c07383fb01021ff2083c10d1c6e041c6608803025620161fd81631b6e11f41878315090611346ea82e305962702401c7fd020e330470c836307f636dc0e880cb1bf6017c08287f919f202d40c78dd51a920b2c4014107819637ec4028105020e1fe467c480581ce0fec6db80cb1bf61ff400b810d1c6e0c64187827b04de25ec09482652572224c57443fb82ca1ff403c82119c3233041d58e4a82cb1ff40868e37112a33041fd807d1a4638640b2812919f2265436e914900be47720b2c7fd07f638641b1807f1ada01f469188951982032c6fd805f032e1fe467c8035020e265405a8969100a260436f82110d9205944de43fb912a33040658dfb021a38dc1fd8d2302461fe467c803511550fee6db88951982032c6fd8e190a860fec3fc931919f10fee0868e37025233e41fd8796912b065c3fe805f021a38dc23e848300ea01e403b812b1a4636dc70c8d6d089a150c9538ac713be1d7c075913081971ff444a8079198200ec03e8d2302163864065805f002e0c640ca819b01161b7c88188ad09aa14d472c91071b1e098c8a280e3112522b63fe88951c3201f469180cb00f24bb46604895912a330401d88ab9b6e330470c8ef71c9522566db80cb0ffa0c6423e830f090601d403b8d2304f611341378bb6900f063c6a440cb819638623fec009021a38dc09486e08ff301548bd46e1863206540cd80dd01c2014c1314113a2924b82086c10d022633e4370831904c604943fc410d900e348c6608061021a1b846c780390ffa022c36e914923ba3862439c519008e207e8af9144900f1b840898cf90632098c08d87f9832a0382370c409090e11f41ff811319f2014c08d917a822703144038d23103e1fe46608113100e348c20480c500120194100807b0dc1207e6db807d00811fe64038d23018a1fe2403c0e708124a7a3fec3bd1c951fee25681ac8ff301d40044721874e1c823acd2b91b1d1d2670e8dbb1dee393a3a3d0b706b51c460ca819703991bbe1ab81cc8dcb023c9028fcc8dc336dc6b68e191baa38dc2a183a722cd136e1388ba8872b01041ca8c9900f6017423e8483089a03d44fe4395872a32c220ac2e305962be21caccb900820e54652807f08fa120c2268c95063210541358273198a1b94020807f192a0c6437784db197a08a41308ca104a61b8226dc57d00fe327c02f8027075214d48ee87570eba440c3cf93090f6e3284663852722d232a42e186551996136c2ab46ef8a9a15f42dd807f193e)) (q (ReplayFast.packedGroup 6 0x11d432e87088b0b08a48b5922684f30094013851b06320c3c2be85450a0615bc2b582790b7604b41fb837b841a09ea13cc47d061e0c5424186170d424ba42e6412d890e11f409685ba8293046c1ff412d81fe0ffa076c3c32359020e00b804100a6014402a8033010603b413c814900ce1614096837b011a027c36e91490eb10dee6ff837b1a2904b600b804100a200cc6a6812d16bd16166ec8d1106f714ec986409f813e46f438641499bd234ec6c18d171b961464085814884f3020c07680170082014c02880550066065408d80e1049a09e4033808d0dbe1b7488191490726135429d91451b2509e66f48d3b1b064b6470840ed802e010402a80c88107005c02080550192002400180170082146c04880d50b0a0934029805100aa00cc3c186df2206020c69b8d7f03c2371a041c0090006020c2a48017008202d413c801f0a36024406a8585049a1694029805100aa00cc076810b0e4204b2076c0ed10e6360a076c0090116455436f84d50a7e439c88191451afe03b469740838106005c020805300aa00240018319032a0c3c6d28d771b52019c1d087230a8a0dec05a8dad04f603dc08b8873049a0382391c017008201546d28da9074200cc6dd87230a764c346874083802e010402a80030012080403280c901060dec39188250f061b743a291e9040e150c70e4783806602321bdc57d0a8a22642dc80b48107005c02080550192080402980090006146c0418783079a15141bd478d8a8644d23c1c2010066005c39187831a2e4ab4692478380ca042c04586dd0e8a45248f4912b1c391c8e18c830f04fa01040cd81970e46047408140b5803a007c28d84750afa140c2dd88930b31027e28c92b28007002405a800307323c8404f8003016a00241cc8f21113e37da375c12922f51b0e0eb80530061000e00180b5001206540cd8e150d86362c12f805301c51b0e03386eb1bee00ec0ca85190f0601446a286c3020a045c0858e331a3e0fdc0708e5d049a14ec97891448d871464033803b01161b7c87386c31c8d1e0e3758df7032a066c3c184d789ae21ca3c1c10522f51bae0048199032a066c1b480551e42038c8bd824d04be04146c580390f0636cc0ec80311c2a017c03e808b1a3e1b7c36e9103229245147e392070a2e397473286eb10091e0e01c81050106019404586df0dba440c3a2914509aa1e5c68f811d07a51c8668692d91a3904b60858d0881db3e74076410da5fe1d4a076cd931b36365c2be85c30a4645a2001c0b501060024001812d006600ec01c80370e4203b4204810c8e9347bc943410d832a066c071825f0e9235fa076c009032a066c07680e304be35fc6978525071a10ec6c3810d1b2e1ecc8ab87b6825b06540cd812d0f06041406e47838f1a04b49db8009032a066c706917b023a038c68b824d04be01846c1808b0e0e1e0a3c6c12d022e1e3436f808b00be019c03085850236345a3c6c1170012121c0ca847d08ea120c0cd910301c6093412f8783276e47523a4c3d31e4104b6004857d025a014c00b8083090e11f423a8483049a03543a491030f0647549db810b022e34341fb8e968e93161436f87570116042c08b926d1a2e0fdc70645858336065c033806500c236a468b8279020504b6029805100aa06540708105025a1b7c047412d8012440c0968d371afe14340f3859d0566148c700412da1ce00249db8d3b1f3a3884291859c800702d40018105032a04b403385350b0a45ec070803300a609346c992f10f05161629a81950b0a45ec070803300aa014c1268d7f0a1a4ed22c2c53500ce47bc931412d832a38748bd87f901c200cc0298de9049a360c93191090f05000e05a812d03b2000c9db8e1d0a621614376d24924c516160048199033637a41b4805500621c8402f858489af093407140ed832a066c26b80dd01c6047412f8166800707640048199033600040198003007600e401b86ed0e42497c26b807d00620da44148d3704be4df40768e008e43121c0ca847d08ea120c0cd823323a91bb60ca819b0466364a26bc19503363434119c25f01c504b60968537016a08cc70e84d70066455226bc23300ca00240ca819b0e4645ec071811d04be34946c980390f62022a119c53700ca09c426b91e8825b02d404180091b521e8c6bb8237020d03b628492f4816b010402e805f016a01f403d80ed100604b41198ce11b52356c01a853501161b74366d149254d08ce02080b500fa03b4401812d00f6017c02e8537046600d466d916719c508ce020805f00ba022c36e8745236a09c4020807d0e9104b6020805f00ba33d46d98e5d006a04b2076c0b507ee010405a807d00ba08cc0768e1519ea36cc01a921a81db08cc02e9235016a08cc36680090afa010403d807d004a009c02e84750dda14d48aa8577006a1494076854b100d1c2689385988ddb02d411986cd0012010403d807d1b52358c8e48e250a961ee471546cd808203cc02e808307a62782119c7211c660eb470640ed99ea336c6708d03075a1e3205ac04100be009c02e80090466149c3668e151a2e33ac05a8709132a1b743a286ed238236a4076826b04e638742be854d22d215f444ad1f50b3215f4012802708ea224e3fe87b9224d1ff623e830f062a120c2e686810d411c261cc83b91f9637a2366c04100be01743668535075a479404746cd8082) (ReplayFast.packedGroup 6 0x8fc33b867106a2332c5db8195219e2d04563893503d6432c9bf80d90a46135c2d7859899e30fa48054bb7820a07345e685b9176d33be33a8243063d33ae0fb85f7057d13ae25684ea8fb71f443ed8ce78ea2265a671c075016119ee0f5867a99c3063c1624c9f83ee17dc16240fd81fa327a33dc2bd058a15dc2e785890cf533760f5823099b7173c66cc42121d9277e4ef86e299af0cec0d64cd181fe499a665c199053a4312663c5630bee198a662c1f502aa0b12660cff71f1e0b2c8124cbd8c060b0265ac14b02b200c2654c2c5100e110a652c1630321328618982b704c1327e07c80308f7f15a43df4bcd85122f325afc31306322d7a64dc313057d32660578238992b0a7c2e64c1f857e0b0402b81fa978b24c449a8502976f0d4487242238c3e088a5c9c3db0b0d2de614e803096eb4314867829f0a052d7623f83fc8c6309f45ae82808c570d4433886310c562d7e86792a1063d2d7603e922096a30a7c18f44eb81d606b2161c4eb09ce18f2133c26705852d3e18f90cf0486140a577c05507192ba61458b92958f0a245a08bcd03d6260225fc4bf06a61a92526c15d034929062da850293bf188486349c1865e1b124cbc6d906b518960ab84428c37140c30d821905c9099e18982668c37186c3128502932b07ac11c498f896a100a4c0c23f04c525ee021921892f30e6c8e347958cd61e52089c39f022502d602180b4812f089c04b4955864a4e82032c065011925361d5923a916b14648f948ad8a6a4b1a3d9c5f90f6522ae294838480db145c036409d8512027244fc06725c10d361a6935e913310949b9489588424db2449c3c1255d078602181e08da301c436847f1808e1fc2336c06b2415170633685c08533075414c423d83a608f21ecc36507b11e5e2568796846712ec1194873808e4b923dcc54b0f7120a624a934c904b0edc907480d808a3e720d9c4bd03650476293811c815b14a4056480780b64ae2402c4a30d151b1e11686c690070f1c90647fd867e42d43ee84ad0f2e06ac3078163089d1fe61a885b5041e435a3fbcfcb1e4209823dac4d10839056e0ad81a48f670a6c8c447b1895a1f4485a87dd035a1e8e139935c8f2f0cfc349478d82ae17fc1604783841646423acc4b3069a1a823a8c4ad216a1f740d582cf0d2506ce1a7810103651c9625484c48e4317e42204709853a135a375d3710dc71b0430646df99e633c42444185830a4a12361c4c50c3b448434945a786923a6a2c9c17506960b8a2c2c5f30d1115de18981eb04c5135e13e828101724c9a243d30b057d0e560f5930b265509e619291fe846716cc30e869e843f187c33041ff80fa46120b2c5ad0a05052636d81ac825b1874918411d80a6097c0ff4113807614d490040ed8236472a065c0390a1a1f3a05ac4310566050a056c0592539025e03c854f25ed02460cc819b0d85020e29191e680db0acc0f3405f8be21a2a004c07b030d000e0018097253d000e001805f1962000c02f8009197a32e41ca83a90a6a1bac02a80828013002404b8319061e01b4140857d04f6000c02f83951972146c3ac92ef244e16646508cad19620934023839d0fe210b42c9406d812e000c02f83950012032c03685490fee02d4375406d812e1fdc001805f197a032c05683950012025c64c8cb90a9a32c4110806d075214d41c9875d0f3e1edc66385230122097c11c40cb8006017c04b8c99197232940358cb1019632f41d491708197000c02f8cb9012e3264652806b19620e549778cad073a45c2056c05f00060e5400b86ea812f025c001805f19720e540ca917b0ff20384019805100a632c4656824d193632841ce92d8812f000c02f811b0729017e065809700be45ec020405f813603b4020805d061e01e418c807504f6044c02f80090f6a02b404c8980815b02b4148821f074a0eec7084113813225ea02fc0ed0082002413c805e81db025c8bd40e3831a113a045c0730f19020e6568083000604a41ca40838a1600240ca917b01c200cc0288053049a326c65080610fe21c3488184330ea21e6c66385570a46190c6688681008e14641bf842923cd018602385192289017e243847d00ea101a001c0090106017c00180c901da169a02fc0090006020c096823301da044c6f480610082017402f808b0dba1d14071807d1b5247a41fb8e1c81c711f40898475090e120c0048003010604b40768de900c233ac119805d0082017c04586df22063b1c8ea86e30e6a1b743a2851b0b0a38748f48da90a9208a497581650ada0aa4163864305ee372a030c009032a066c8bd811d01c6041468b825f00c2135c6c1412d825a020c0a444d7832a066c26b412d8226010402e805f004a009c00480030a3633ac01a808b0dba1d1494f807d1b5247a470e857d0a8a166428187210259044e38487830aee1c9498387830e1200d401b8cd90aee33c402e8ce3011e1b8c87f84290876044c67f47838012000c041870904660526243847d029245ea119c039007606540cd80ed0aee08cc6bf47598452041a384c0830e1245ec243847d02520522391c02722e51c862be84750ffa1a5c893470980ce017440645858082009428d8545004e15f42818319061e161413d88948b0b0104012851b0a8a009c2be8503062a120c2c292990e1217342f385e325d645ac2cd4709804a146c2a280270afa))) (q (q (ReplayFast.packedGroup 6 0x1248be4e4b8052008c08147238e4600b40814e2f8b2e17bc344413b82763232647c1f1014608ba646c5c9054d322e24f843c84ef148c305417182e209da63cc5f925b931660c481a495bb058c498c60f01ce1694939415b894203640ad44eb867a13aa0d9c1b316811c761a490c08367323c7178c5914f619ec6468c79240e24c45fc8c8b182a0c848a986110e7a1f7439587970e3a06cc56e4931847e4e0440285230cde06548c7834912620c7c15189351c3132367178c590cf62fe46468c8b0642454c39f90b90efa125c6344c7995d238ba62ccc8f1c5e19ec902913514f648349038e2f100a178c2f7805f27020d5c0828c791c9608fc2ca8dc718d22f142af820f046e02bc62c841d23dd48369028e2f0cf644d4906521180ae0982906ce2f240a481c53d867b17f230541908fc70e7e42e49068c82a41f12d43fe520d8cf62fe4646882918f212841908ae918d2125c33f867d0b12173c866819d217548169038e2f14f60d2410583571c9634ec9025135a26a2fe2905d1fb0c15481e5e68e2ea40b06d456e5201864a19fa8fec3e3189547ee30c8423089547ce2508870a3df10341b8900a8caf183c32b423b84760c9c18451e7892e1df2717ce2f18754796115866499fb0d24105833f095a1e0c67e82e48e830a541978fc70e820b528edc5e30d15474e2948608a3a3149c2cc51cb8a524b4a8e4c02b004a040a309c76d0c25171e2e38604a38318cc8eb45cb8b96109415351bd85da3f1a8dacf590d1137de3088df6a35b0a8c172519d84160d2469d518f84160d2486b4553a212154a786cf0d02163afa778cef102223afa8b9c2a70b92198a152c673054a0c7a8b8c029003603728b7d0b50fba33ca0b7c32122a505ae0b7800b02d545ae0ba929aa2cf07b40518238a2cb075c0ec8230a2bf0fdc94d515d979a30ea02fc49f00bd455e02480dca2ab139c2dd5153866a0bcc1ad514380a2058289bc0510092064289ac2ed182944c62e18638a1f3170c9ca8638a1e315a411b42b5a1e2169a128c251056943c6189878284ef0a843c1424b84ee092a877c60f2671085e10b827aa1db14840fe50eb81ce43862dc934aa1b70d041af50c1a16a1f7467a831319e542de313817d08a142ce02981fca15b05f425a91d6a153147430550a58bea199a7e3c32f06b536961a18da499e70cfc6794da5847e36942dc90d69f8b016c95e4fc38a3a18127d9c34306bd3e762fa85029eb30994131805323f53b1e015801d01b93a6e0298051057937de6fb873c948316bc5204e978c2242a2384ce190e113a4e2bf84069cf706747024e798042005c06f4e738d561832682c1f11a0939be256833f035539ae2ff849f0d1d399619f87509cc3063c72e47fb867e1fea72ec1fb009a0af272cc39910e5393e290851d058933ae25a8cea9c972ba461d4e478b4a039c13f4e3f89f213c431e4e3b8a46166a33dce2f0cf538de12293589c67076c0ec827c9c5f070c53d4e2587b621c2352c4b70d493886526815d1c0907ee15e8e0103f5387633a92109c3316c42db850285a30ce4256879705a206aa5a8c67316a13856028805305893846140827b0a9a488208fc5f3023d092e05f824a9c1b10942444d0b82b2342a704c5f9231137fe2fc84a11bfd38167009305057933d6256833f216a1f7467a4e01857a14ac1604dff82ba42ea6fdc231047201e48794df78fba1e5a6f9c54f0c710d3614d834c9bdf1204239843e9bd307ac9bf4de381a24c940184d938a8a364a6ddc5ad1b7537768c3801722f9376620483ca9bab01d403c827a82f305e49a842b986260ae41314dcba5aa0d7a6e3c38d260e015413041b382c606ca695c1f51a55370e0fa8d769b7f1aac1af4dbb8b664e6267ec60f02c633f26dbc5a526b936ce21186190bce32526d6c65f0d6d36a60c684508cf719ec61d4cf9867e12b467c935c9b4b16e4863854f0c61367e1cf8eae9a770cfc69d4d9b85360b8a6cbc0fd2535364e2a386a49b1f44dc8c382649b171ee42284d87896a0ff2687c4b51a1d360e18f8485018508862a7807d044135fe2a386389af701d405880190205059625d823302ca1a8a6bbc04904c135b6001805d1ad316243704d6380f644da69dc23f04f6435c07385a51a761fea6adc0792545355e140827b0a9a354e03c92209a9b063c15e4d498732155a6a2c239046234fe03c91848cf70d5c33d4d3ba1664d725bac35116e934de21690109a5f0d3c8624d2b81b20982694d0cb1a4f0c4c15e4a4d89422932675d1ab089908769b3821d00fe114230dc29b19d63bec339861a9a4b45bc2f04d15864a19f233dca7b0cf62ba40a88bcd047e128c0d280d901a234542f585fd168207ac15e826303ba0a742ca89350a061c2469280309a2b054468a4d258a8a4c92691c60f0f2d347e0b184508c370a6c77d83490cea186a68ec5f91a37055c1624d1783d609a268ac4a326fe069412f868e96eb16d42d78b749a23091c5c94d0f96ba1132686d0c70c62153c13e4d0b83e20af233dc67b1919342634082c49a0b055415e467b8cf62ba2681cbb7039933fe2b48666932f265c3f3470986160c4c3844cfd8f2e33e685981aa99eb1e5c7ac81aa958f07745bc467b864a2b1c53d8151168207ac33d81b5057a2b7414d8c150fb70cd43ed4cf3a6ba43e43fd4bb782ee06ca563cc8f179a) (ReplayFast.packedGroup 6 0x16479b46d38cba406c32e80670e9e1b4c7f1474f8b22196c32e9039161243d42b482291f5e145c01c90d923863b82369c65d2516019c36945918cb6197481c902d0c86404458693930b223a8486f88248da706249348f368b234e4c32d865d2072404428a902d161a4e8481285911dc20f941bc874d0ec2045496745918cba4e4c32d9011205a01242c8903520721d3c7d7804723c61d4c369851503ce40e43a790f71f5d1d3e11681068b2319749d090252726196c81c90110a2a40b4586864307c60de43a6874f0f4e1ef49d1859109c6178415487f11f5e08b487647f18cba196c8168b0d20224e4c3f893a3849a09543638faea7432c242a383c90ade4e4c32e865b205a2c34808822d1f5e1fc4126825504a640d477081270b3e20140705395a09e0e748354f2f8bc2137c9324e9d84aa018269bc2b31e5d338684f84331ea92d1e8099009076e3a72584c5650ac62c9c32e865b0a42147c5848b4719c2416c75683ab20892d1e69b865b0a422c24162865d168e4e5476183a120e94e5632d852119c22c225a3c3b7085a2d1a69bcb090aca148468e8b38961b34dc81c4b098aca2c2458653938cba4e4a584c5630aca2c245934997932e4d3a584cb090cba147c9ca82af272740b49c99010a72b147c2909361a6c23f4a584c56516122c749ca82ed162e189c59e53958cba196c81c5393873a406a9c8cff1073a3faa890c4ab098e44843cb538f87423ed29bec39d21014dce5c3858f18bd4db624c843d08ef11dc2694c4b9896278420589ec989710442078c4aa1ef0acc0c78f36968f063c7654b4189521872598c167212a0abc8124b098aca147c29085630cb619745a381cb16122ccc24b8b2716722d042058b3d037a187c2109325152643dc5a44b09966217749b68b0925ea0d7a598cb3126db2c9c5a0837108ae416a598cb211662115c84f50f7887a11b487b4b478aca196c28d865d0d122d1a9b0cfc1073a3eda9afc499217549769d185990cea49729aac3250e4a1b0c3c3879121721b6468a864706b51c2614f8708a6a317cc347534d8d6a017a8a9c4650d62454a9a5c5b309760ff2942c55d079508861109284a1cb0d3c872531f89424db2089c0670225253601c894ca31719648c5406d808601b271bc0fb1c6d34462d88d109c670c6498f800289af38cc26b533f895a4e3a37ac3610de90fee24883fa97470ce45d142a583320a923d8c3310f614be625492f909894ce6546927b1d4e0ec47605333857e4cae91f82bca64f0cac33e48fb891e123447d5325895212ac54b53218fb61e0298cc6410cc54c5e0fa82bca6272dcc9cb8b608ed7051c3b5530d8a8e2d72985c52907192146075885092ef12a4255897699af03ac66b4571a51215c2743c10b0212043c7435309896a1132742c117022a3a12902c477240943de3fe90f68dfb1bf42635305835a043c2635303888210fc30091c2849309242c3426784ce0e1a911d2231e1130965468c24a5ff417c6054c259d4e309476052fb88fe11c4220461d8c3a131a97cd3330f094bde254934ea2d70d2c8b55285a1ea4a149b352f586160afa965c1d725954bc6251868ea5db0cd43ca52eb9f96110a951c07d25454b9623d848507f92cd6248848f16694b86189829b0c61053600d829d029a07ea96fc0dd03ea4c2c74d52db867e2c0296cc25f26fd4b560fa8cc505720af2966c63908a92a365469051074241b2965c1db04c54b265468ea7184b0e7c7584a8d875a0ee481e4a87891e1234612496192c22a3248fc491091a247a4b0ca8712c125a64b4920713954b1e2c480028ed710943b55251a4a205a241ec82f08b620f2951d36125464b6a962c48f091a27a2961c48f091a2cb26cdc17d1b352d765ae8454a57b09541298eeca5733f2c1c291230a520b12545ca8b20be2a5295ac51d0a420afa619c491091a30ca61cc611187129ae247848d14d5099e02d8266a567123c24688fea55f4e6434746c389521b0a950cac705820afc0eb8cb4a513075c94441a989561b6c0d445598a4e15623b5c29d0ed54a7630082be94df12442478a6ea537124424789eea52b006400b8102a51b12442468a7499e333c4810528983b208ba93dd065210a0eb475c52798a4a0e12577c52515dd49d65468a9505e22a2a937c323064a28f237ec6fd035549b625593910355499e0268ce2a4c719c414d9294a4c305540a380fc84cf015402c8266a4bf07dc28e8486985b30e422c8c2ca483051c0aa8cd0a47b149c162523b82ee113291ac07b00fa366a543c28b150d48c62488d14985712442478c2a96f306548678b79063d48a639d84c693c7278c4fb845b13b9488e085810f1d71487627984e70c05486e03d807503212a264b08a8d05122a22362c279064a1b1290cc4ab0666052260ecc1d1862115c6104a8f951e103c4b042d5865e0b52428c33b2761210e42888430f0221a260ec45b08b23072631c491091e1234631520d95921164566520789560ccc9c9520588fe101a7cec2c10b8632f67008cbc99e71f7485a823f069233ca2f2c5e51f3946564029355270117a624f85e90d1545763e98545232906ce0d9860d22ba47261a3835ea28b14ac30248958942225204fc03b013d1c1e046870722891c8e8e487230a0547be03f90f2a26b107420040099c96002216ec4a1087d04ee16e813aa183)) (q (ReplayFast.packedGroup 6 0x35ba169c31b062209f418b82e31b46357c6ed82d316611eee70583a119a91d3e0eb831706220b8c1f882370a4210ec33a86730e0e140c18b831105c61eec6558da31ba237343a78dc88f7711ec24084550f7635746e082cf11951eee26d847b090211543dd87d51ae51eee16588ca8e9f00ec77b44db89b632ec70983a11be9136e26d8caf075637b226dc39d076e32ca21dc6750ce611ec33885470c824e9428143f1844e0fc43dd818d08760c5c18882e3063619cc23d867109021d3c22687f10c761904321854b04fa25ec3e38dab1aca387c16584da8f8f0ea41d28db10bc222b43e3497b9ba20ea46e647739b46376c3b991e88f8f01cc26c91e91add10ee0c687bb07e2089c116847b090211543a7831706220b8c1cc87f112f6384c96b8dcd1b56359432482cb0f8e304c69e843b0cc52cc61388ba6961b37943258e828c93192432a8de092f70ea41d28db11ba239542f080730c960e44456c5070f411fc63f8839f075237d23f8ce13076a37b23ddc18d045a089c6da8dd31ad6385c2a1818f0f8e351a1f8c22d044e1eec1f887451ba636d43f8818d1ad51fc626c8e168f770fc48a48745044e0c4418b818d05c61eec29b87f124ca4a9c6e647f18ce611ec33884811abe1f546b98d65089a01cc32091e90a9635ba3ead1751ac91eee113818d07e245246ae874f254e36aa3b9cdcd00e6368a3a9cdaf00e6383a386c64b0c9237421f8c799044e08b41f88dd31b6a385c8ba822d044e1e641f88db51c2e022c1168e67044e36d433a867104d609c43868e5e8e0f19d433981d706d214b428145bd8ab619543258e5487e30c6c18885bd0e0e1d3c1f8826b04f61d4c6d58da70a1622b41fb8dae8ea7022c8d98dec87e30fc46e68da31b92142c4568dcf07ee45fc689474f8a6a14dc6d543f18cea19c41f8870d8a9616ea1f8c70d07e2381c7888e5487e3192c16683f10a1646c46f6470d9b56369c6e0864b07e91c1e33a867303ae0da429685030a961c1c6d18dc10c96156a383c70725061c32396ce1b0522383a386cde10c92156a383ce1300e637443ea8e548b7b16f46e68e1f2232195470945bd8b7a376c9418e508b7b446495685bc8bc339341488e308b7b368c32a8db08b57385c6fc83a1197d164628585091c0514562a1866d217a0182271c2551da9137603c804d044e02c2224c52926bd0fd6285839f233d0fc629b855686b301c41cb42f78cb6466214bc7250d623f1a102c33509224d52091c67116e904861788fc681130954383400f8bc21eec3b9400b8cba3b84005800f011208ac9c88ffc81131974005803d8b221d3c75b400f8c86197432d80351dc2002c01e9063208a16441169361055e063400782cb1f0500f6321865d0cb600d4770800b024600f41cc8547076e0e7414b80891c5a3adc7159081045a14542169361008e0abc97187050e161d143d487bd0bc2138c26f85bd0cda3c1c090841d07ee0fd41f8907f04e216ac1028691058e190422484cf09110a5e32e865b006a3b840058123007a0e741db82f7052e08b475b42f78cba196c01a8ee10016048c9be803c852f190c32e865b006a3b840058123007a0e7421693611f160abc05a403da0b6427c845803d0b2241d201ec22d1fa6011c97187050e8a41d42a180730cda47a401e412388120222005cee10cba002c09182f7052e3ff217bc2f707462c341158ff085ef3fdc14bc22b1619048e0058ee1073200d4584865b0cba2c34027822d243e048c59890950852190c05a818d1f1d048e32e800b161a0e64770822d006a196c091909f20ea3f4c1578517052e1c143a284d9031a3e6214bc1e3256e095477a8f21213508f60ce8ef48247002c32e8b0d16123b8411680350cb6190c1d183991f824204157851702461c143a28b0d009e487c214870b0f7a178426f9265031a3e2a091c1e3256e09547738f2120f902d616582f70e6202d43a284dc816b1ccc39887bb0e8a3cba036c059009e0642005c803001500f678783f72139002e32e865b0c862c2401a8ee100160e647e5822e8013048c0d78008801f44e48ad400ba5de0e6411591070fe23b2c00580590711002e3a980b500163a3c744803d00da10dc385800f2561002e01c800b25c502d676190751eaa3bd40338ebe801f0cbc38587bd0de61c1428b82010c1e002c6678cd31d1e3a241ac8431016a094c2f0800f02620a5c2718e9505b21f2c396826b047a0c22005c70d05d61c2c379894d1e8a3b9c05a8111001625ea765d09f1d960eac8404ee187322c242a3856e9d7f04444bd4b0d961a3afc83a83a721153afe1d583bd20d52c367618ebf07463ada3f8ce991fa60eac7e04089811241ac82283af20e91d4e15682af1eb91d3e82283b720e91b4e01c84368b23164476183a120b516461ce83ab1d590226044905b0736422a044c3a3272900d65848547006a0e642b780350b22197481680891d420eac80d4089845a08ac80d8faf1fc60e8c0398543204a0a4497790351dc2079438287450cda47a478183f7206d00d632e80351d4202240c68f7c811319742c880351d42406c584902d0cb640e41e3874f0a8e190c2b7822b1fc6150c92640358cba1b4c7be80630ea63b8401a87f1022202223f8c65d0da63df480d806323bd1d4e32e86d31efa406c03191e10cba1644977811720491d3e2148431243e) (q (ReplayFast.packedGroup 6 0x19cc33793111bde180a17ac00901262c9a095c52105ea04aa21dc27d079f09c457d412b82560f3c661412b8a420024242847b07921b1c917812b24ce101a095c31b02550f3e290800908f611cc2408caf0a220f3c664843b0ada151c21e8cbb08963334216864518ed10ee21d8ba7199910ee6648caf0a42024c33a867308f611cc24081d70c1e10f465d844b085a313c48b84158aba140a1e7ccaf0a42024c00486730cde4c4464e8def1976180c3218e7485eb19d433785988127024c1cc82f525ae136a17ac3cf05ea002402b815721d90fc61f88cb31c1e0ef470943cf85ea0e6400483cf0ae50fc61f88cb7074632ea1f8c3a7075638c21e7c09300120f3c7e284da879f11cc240872085eb0bd4049837d997e385c1d582d285eb024c15dc215011f0eb40474215857632ca086c43b19660e7c65740938012013404990ed1f8a04343f88e168257049c132410d8012024c7e2804d21da04343f88df8821b0e7c08e4093821a01d423d80270cea121433981d7012604ac70b852106fa140a095c10d00ee359403c8dab00120c4418b897b05960b8c58b4093821a024c154831100ea01dc03c800906360c5c09583a912f60b8c6d88d6709b20b2c38b897d0e6a09ec17a828915f104ae086807508f601dc03c8009090a04ac10a837d8a8a101a10ac311063609ec6908db504de35ac6da8311062e10546e9412b821a009c33a867303ae1c1c28185211bf204761ce8e48821b00240268399016204ac1cc8fcb021a0474709839b1c6104761d7839d1c1d04366f68df1074637d2032c2cd16310026004811d00ca08a41f88cb31c2e023e1e08e128013047403282290b16373470b808f001214ac3a68e228013023c00480650452047470b810d1c1e162c10a86ed1c3d085633a867322d2205420c88f0811f0474032858b0452385c6e6800907e219cc337821506fa26541e7855b0f361e7c87382eb0ee6023c2148d650c16062471184331a790f3e339866f0c8619448a28e2286fb04742c5811119da014c0858d19020a18fa10ac11d0b16044467680530216346408281ef0c7d023e031874e8013002408e8dec801304342c5811d00ca08a423d831709021c1c1078213042a153c6e68e171c1e389c325844b0ab61e7c175808f2602042c6768d1901da02e4004813d221504362c5811d00ca08a46e68e17022e04346f687070a9e389c3258714821b01942de852b023a0f3c70d82291c2e162c08b86750cde04341f285a104be33b2086c50b007604341be43cf80ca08a408e840907e21b941e791fd1bd91b962c58065023a045c1148e170e0e14bc37245bd8b7a162c08e87611b9a388c08b9249250d1d8608e80650452385a2dec11d00ca08a470b80650452162c297870707e2075c2de84090cea19cc08b87610a4e140c1e788f08ec3375c3a68e708b7b16f46e48df91c06045c3a6c6510e2b49242ad45bd89aa00ec1f1837d0e9a1d8408b84128b1704741f88cb2823b019411483f1023a32fc65585350b1632ec32a855b0f3245248a5458b80ca08a41f8811d197e0aee1d48cba823b0194114811d0e2a0194114811d1ba6019c15d87070a9e399c724821108524c1a15dc067023a01941148df9007647aa08ec065075a0474383854f05762cc42de42bb80ca0474383854f075a14d40338de10e1a4a0208ec1130b16380c1d6853500ce0e4c3af875d0dce1e7c04693011f9a00dc6748dfd1a720aec08e47498ce619c42a782e10c81162e1d6853500ce044c3a48dc886f3162c1bc47d5873e20323e3ce030c9e37d23b9c50b0772485238ac3ab1c9101961f88065046d09ae33986710c720b1c8d840658e2a1dcc23d8311062e1204032855f0a8e15842a282e504d6112c18887c706be3154604867105e2308c61c8e828f8f19bc31bc6710d6e0a3e0e586b884d70c5c18882e508f612041358e2708961f52135c3ab074e395c33786710d6e1344718406583ae148438a8773051e0fc433a86730e0e140c1358ded0076136c339867100ca18dc32e8e2c80cb36ac71392170e320bac032426b88f612043e383a116ea09ac4658569089623b2465d1750ce2232c60989470c9a36c2609c47b09021844225892c91970c5c18882e508f6120422588ca84d7370413592ad1cf92dd63e383a108e612045ba865d0cb615a421e88eb1cae10b47404b758ce619c431bc63702fa18e23e3c6730ce2369c2a187c71c0e2dd431c82c709b6456c8fc923296eb197470547c79b4e485c38c875d22b237d238ac7c70ee60fc465f8cb316ea1c1c38a8cae96eb329c2a180730a8e33341c887190eba0e5a38ac36f1966329c5ba8ccd09b6150c03986730ce22e9c38a8638974f197466a4b759966329c16691b106de136a598c3ad00ce471a456c6550ca2394a3b9cdcd115a372438383f119561f1c6e985470a8a37843b987190eba45646e848ad87e208dc1f88cab1b9a0e846d18b310a8a22b2598cda304d622b69568dda84d719d433885bb04d6022a3e3c3f1237d1d3e1dc91cc88770eb41dc8dec85a739241d68cba851f0c5c18882e307e211ec24081d7046e148421d874f0a5e151422a82d3199a37846e08d731c4e0a3c72a42d39d220c4418b82e305a61f1c3eac31b062209f46d58e1f059a2cc23e3c31b062209f43e38d5d059e30423e3c391059a1c643ae83591662) (ReplayFast.packedGroup 6 0x139c278859c86ef019c01c881e86eb194458740938ca210da032c57d22aa166201bc04706fd0026240847b0012024c032870706ee00dc1fa8dcf06ea38d4219854f08962cf2219cdaf1c1e1d4c8ba86f91c86152c71e4375806e0dd403243f586ee00dc71880650e0e373c32686551c86151c71a403780ca3f2c03283f50a5a00dc00493110e0e024c1e283c30a1601941e1852d0c86155c01b866f0ce21adc219452d8aae00240328fc507ea0ddc296805b0ab60e322c5c6230895156e2e7866f0ce217e45a18b4d16962cd425484c70f0e42e468a8a2d03862c7a2abc00900ca3f141fa93070bf22d14004809300ca0fd498880371f960f0c1e287070a161344219450b9a6a374c6558dcd0c92153c6d1928b112511166f284338caa39a201bc00907ea4c446a180650e0e14bc0498fcb078a32ec709803725e50fd603283f5260d10569538d5e87eb00240328fc5062e4b721bcc70d0c9239521bbc40925ca0194383854b08f616821bac3770e0d0b962078c6a820f113431d406586ea041c70b810700120c4418b8dcd1c260de41fa85470a9215747138dab05ca193403243f58a42002433a867303ae16f21bcc5210126002433a867303ae0de443e850286f3373418883170a8e152471386c71b550dd60838ded020e024c00484730902373470986550ab61e6c873877b1a7a4c44711843d0b150bd632786551bbd04ae0c78d3c820f0dd4083812b0126002433a867303ae14841bc82f51c0e151c2de43798cea19cc43e850306ef151497242f58a42002433a867303ae0bd40048093020e14843388643169248dc30891b11b4d0bd644584151689041e004810706ee0dd429082f5027e04ac049800906f237bc339866f0c06182c321865b055238c47218dcf085e08421bcc13f08e612042228e4108662ce21bbc3e316650dd6095809300120f2c5934107825619d4337810723a238e2083c2f5027e04ac04980090cea19cc0eb8def020e14ac2858375085e2c8c441837886eb19d433785991c99041e17a813f1bde04ac0498009020e15441e58b23085e10cc729410785ea04fc6f7812b012600241ba810708662c8c1e583f506ed0dd600483e5165a10cc2c88e6285eb0024239848105ea4c4421e8374820f002473881071a010dd61ba82f5025600249888e410b1638c21fac6750cde47421bac00905ea4c4433a866f0aae0f8c1ba85210b320dde2908093001219d433981d71ce20ddc28185490a8a36e49568e6c86ef220c2168e4c86eb0f941f180092622024c2e98b2306ea0ddc0c7864719ca340467b8c970ca2019c4bc83f48c8f002498881071bae396c7388cc30ca21f3a2e9c12b079516466ef800910fe19d43398311062e075c29085030a92151c1728dbd1cfe0b345894557801204ac43f8093164219d4339847b0902075c1e585210a06151c2258b2e85eb350c69a812b01260024337831703ae37bc17a852b0a4238046a783cb0dd10bd633a867308f6120417a844b1aa219344428b25167e0de6942850285eb37bc33a867308f6120417a844d21ea34cc1bc912b1a8e1d743cf8f1086f319d433985470a0609ac441865b085a353a17ac885164a140c2a383ca8257024c17a86470a6a0de42858643025644f43cc91490a6a452a095c3790a5619cc00493110c8e14d4049867508f612040eb8d391b9204ac2268d6100e24a9c3e088850eb6369c28191a90a9e49141678e0682570de429582f500124c440eb8093025634e40c683d1195e019c93486dd22921c548ac8e0686f3191c29a82f50256024c2c883790f8e380c2ab879922924a9c6b085d3086234e40c59233195d174e701848108e610f40498009062e2c8c1e8818b1a721bb46e443798c8e0bd4089853501260de4216842f1bbe33246a78655031644f46b886cd0f310de6323859105ea1204239843d0a6a04ac04980090cde0c5c591888116760f44026873503160b040fe8b0b0a4e0de46ef90b11a9d0de629a83630f6e193c2e9879b0f323d7c3c990e706f2352a39ac47b09021d32323c2f50256024c004847b08e612046fc8647087a398c2168b2307a21cd40c5874d889a2cda39acdd31cc60c5c6a386ed85820ac45854647825637e417a809300124c442858def1a8e10bc591864707a1142e295850a8c8f190c6fc8d47085e06346b5924d09aa39d2108d0dd042118fe0c78d4685eb024c004863f0dda0bd46fa8dd10ca2395429a92870f361e64873874522921f5439a8d431976191c6d890f523e2359a323d2910c8d1cd629a889e8e43019c9344715a29219d4339887d0a06153c8958da68ddb18fc72a8e530a56142c32c8e568dd32cac59185dd160d1b966e9860f08f60c4418b84811ad6115417382cf16291b1e17291468c8f062c6b3463f88f6183c2d0c4810896002459e42f59c9204ae17a8521001211ec24085a10c1e112c31f850b0256394c6e88647167d04ae17a85a1025618fc23d84810c1e112c00491590eae439c36386e5104a3722372c0090b4211ec17a84810c1e112c31f85210a16377c363c64d167d18fe29086750ce6075c2ae850308f6120430786e88b430bd429080090cea19cc0eb85a10aba16f644585028b43024c2d0867308f619c42408e070a8e1f7c1358da68b431484004925b090211cc290850b087a002472a8e7f0b1710b459c450b8012)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42e4421935d0aae252a253c0090636098a0cfc1c3093a24d40168671032a0ff427684ff06d2129c1f985b921921c1c250819f0c06070425e905b19c21b7225ec93b08b2246a253c02d0d361c1c36043fd87fa007c47880a186d202821fec5a509f613d401685bb07fa250c430935d0fca1c0419f849d126a129c01dc36d0356058c01d43fd86d612f408083fe81430f3427a84ed06d2144c1e5402d814224a2013c4090976009c1b5802d229a0ff23b0c3ad1d491d4e3b2878a8d631ac41ad475186a60a0a3a7c491091e243a3a6c48f10611cd600492be85bb054c16e473386da12e2398c29b0e291c7e86188a085bb0da41b682dc8e2f128c09481a48e2b17cc160470d8d7e06ca25cc4b924751c1e33781950946432237cc19f1eb51b7640488af0512235a33bc3350d8518960b186138c1e1142197c32f0b4323840e1883a8ab71e1c85c8828865f0cbc00f88ed0b422212253c4a7095212ac2ad45df838220ea197c01f216e0cbc46485a110f10cbe050801f0bbe0cbc31245df893a007c47785a1110d0cbe00f832f0bbe0bb445f85a110ed177e25483250c250cbe254849101420c941ab8677093a177c68a85cf065e3f1c39e87dd269e183c369c6bd0cc10cbe24883250bbe19fc68a85cf065e007c36985a1105e4dfc0f5889d0b1e23a2369c4a9104206d442081c10ea221fc3f987850ca3103c26345df8142007c3e885df0c4b23dc2d088908bbf1f7425485de8c273f1c39e87dd0bbf4d3c2a0c60f0db914562fc862483fb08b40fe449d8a2a105c258854109a6127441d45418a2a105c27a8369079a150427681c50a26197436e88348b03126c25986a909a5155e4898781115115061b485150a7f105c1e54515803e23c2266c60b0ccd0ece485858f11490d66257844c85f70d0c8a842f98686435a114c18d1f19032612a8514803f007c1b6818d00774c24494402f84a63bca00fc39909ea13b41b485810dfa15bc2ab83690b021bf41cc84f509da15ac321870d0df24ba432e801f0d2200bc114803b01920abc83883a120ad03262ab858106d24e3c7dd403b8e0e0da42c086fd09da13d41cc856b0c861c3437c92e90cba007c348802f076610242ab86af0d4e08a401d88c502a220ea01dc36908860644162816308ca1e143c390b52172032401d88bb099220ac0da88468193235c2648833036a215201dc82911ce20fc26481b510d100be2ab858106d200ec83990711fda16fc90b82cd0a8200ba01dc3a120b2415c7f4853f0b7e485c166802f8c261c5a00fc3690b021bf427684f5073215ac37c83b3099a007c28586510d79007e1b485810dfa13b427a83990ad61be432e92e90e1a190c2ab80c9099a136c013801f005e1af433b803b05f60e8483990710b7e0be47dd92c11fda0b3446742fb8aae0da42c086fd0192136c013801f20b2415c2df82f91f6a4b043d28fe885f300e49718517055e1c2c3de85de80770da42c086fd09da13d41cc856b0df21974974870d0c86155c06484db058e00ec82b82f90da63ed217cc36920ae13b427a856b0c86009c00f92c105d21cd415881891e7500ee16383690b021bf427684f5073215ac37c865d25d21c3432185570192136c013801f00760e848399071086e3eec96082e91fda1c7c0c48f3e805f0da42c086fd09da13d41cc856b0df21974974870d0c86155c1ab802f058e0be4399873122061d1417d803b074241cc838921725c63fb41148fba85f70da481e905722b63fa41148fb500724b8a017c4ed06d2160437e84f5073215ac37c83570cba1c343218557005e009c00f81bd03861b740c387150322058415482fb0e6245243a6903d20b214fc1ac474d8b02155c1d09073059e20b239ad0590f9a3fa238ac5570b020da47c283a11f011c362ab858106d2404c1d0900c8e0f13fc26684ed09ea13ec5e2455786d2160437e84cd073213d427683ab076e15ac2b78643168e00f400592e9208641042ab85bf076e0eac1b484570f4a3f941148fb10072145c97182af1a491bf654683ab07820edc81f46f986d200f2376c39d07523aa2285c5f10df90ece28583b28b030e6427a83690df2160496486ed1d8116061b486f909ea0e642c0839d076a1bb475946fd86d20db464546f992521be41b492c91d8213b427a83990ad60db425a86fc8df324a427684f5073216041ce83b51d6615ac75a836906da1be421e846d0dfb002c22546f98b0210b448d46eda5d200f236ec36d234919460e3841c8b030da47538399099a00f427684f51d460ea4754856b00164ba42c084571252246c22886498312110a2c0c36d0b01028625d80a0899b0da426d86490a1619441ce83ab195a1332366c3b51d651946324850b06d2136c3288cb109991946324850b06d2136c06484cc8c930da426d8649076613361b5836d09990ece1b483b31d4e3ac41cd8eb887670da41d98369208e0e84832464986d2032465c463b89560cdc37e44cd899e1334244450b8a160da431d46478772367a31dc5d31d460e8c75245d3875e0e7475743b387660e9c81e450b876e142a2dec29b268d07560e981d5061102861b680a08ab70db42ad45a186d216462b480af07a116068d289248ab7216c050886c8aaf13ec27a84ed09fe2f12296c4591259144e057856c8a170da41de83ab207502262898088886715f42c0828087eb) (ReplayFast.packedGroup 6 0x35cc039810c84a7094c6e092771c4d094e1678bd8842334d46a18d331a5a3544037810c827b002418b82bd0cea0c6c239866f090209840a182e1027a200c21f82110a3a07845aa8b5706e237d470184311a71078600481e11afa36641588d30842319bc3398009062e0af42408473087e182c5c383fd16b607868a782af056634d20a1c51b0b3504f623981a50636002413082e1147104762af924e822b19741b4410d8c9a495204fc00b00120c5c6e9809f021a45941188079023a084415e801f001236346a3804306360c5c240818d0152028c6b5813d1c9204c4018826b19ee098412981e116aa264438581150de638d40a184d108ae2d62135c0b31c92351c0048d8d039e02e4690806922220f3c6fc4211831e027a08ec09f001236341358dd2821b027c0048d8d1ba608446fc811d021a09ac583410d821a027a108c0091ba60c5c16e933304210b760048d8d055e0ab4731923f1a8d047608e8e1684d70ab431f410d80120c5c6a6409f801236346e983170472027c15f8e63055e2c1c0868211801236341b68aeb04aa094c222409f8012363465f82391ba6385c1be806710f609ac1088df9013e351c16e8e6703121b9216ec01f0012363401c86750ce6153c28185230112396a135cdd306360c446da82dd1cce1964135854b0876397a108c01f03b200246c68dd30cea19cc3378317247e14a415e8d470a06181430582ad0a9e190c2148e6704223922222ccf71e42396a1f9c0091b1209542f087f0879f11cc240926a87670024651825519850b8600483b305c236421d9c25504a633ea1b6c0090636098479084a686d71444023825527690b8612b8cde859b2bb41668255079e36e2166c48108e610f40048d7907fa09c45da41e58012365412a8e6c819704a4070400b801639a417082e703ca33540048da1019638b2005c2e105ce37940048da103ca335418b8e5700160b3474082bf0cc20abc5f483ab1c590b3600f81e519aa395c0048da1007219d4339851d059a140c2a48e2d1dee3712166c00b1d06079466a8de51cae0b8417380091b4207646e282cd0f9a231c15683b71aaa48fc705400b803e0b846f280091b4219d433983170a8e0da4584865b0016140c74082bf055e22f2173cde50c860b9c1b48e830c9a395a173c4451cad0b86716801f06d607640f28de50012368433a831b0ce60c5c1708e690a92140c28e851f0a364ad474087bb1cee098c157825516a90b861b580091b42079466a867308f60c44338831709020b8417380cb0c861f7a170c0091b42079466a836b05c22c34065436b858e00246d081e519aa3714716915b0e320bac4a68e5686d319cc3388d7e865f2c0c58282f1161d07960f28dc5003e076472b80091b423794188835f0cea0c6c339847b0ce21204716832f06d20dac225854f21ea1f7c17085030456190c33385230a5239a473b82631c16095445a8b6305da2daa1b5ce571c5a0cbc1b48de50e923a0c3268c5523ca2c921b4cde50012368423d8317090211340c78d55057a0ab45f3432f803e076433a867307520e747348e0b0a92147c28141e59cae37940c68d751c5a13643e08713220600246d083a307520e747228e691c164bbc1488d0703ca39da16ec311062e183c3634217803e099413180b921f5067e00f8349047e0a6c77d8ccb033638cc74d8031246a085a069c3470d490336584856e8143007c06980cc8123007c29384048077007c0488040805b00b401d8ee907c63b9201dc3e707d2411a016d0871de60f94829401f8aae007c430402782a24d1a00fc02d093a24d400f85570b420ccc25585df004e11943c290b5007500b624e8935003e00b42ab83690142219422c885b10aa225440e40a1893a24d400f802d01420ecc16e88348143127449a84ab003e00b42d0836d096e11340b184c9216a1e140cf832f014210241f984c6865f127449a801f005a20f20cfc01f096e127449a8369112a1c1c48f836b098d007e24e893506d20cbc2858929033e007c479845911d6225441e419f9252150427f8943051a039c0cf429786420bb414b44ff8a16155c27f46518642454a27fc01f1099067e4a1849d126a16842ab84ff269e1f9439d819f08ca1024200450b8a160fce24e893506d20db41f9450b893a24d42d089430aae13fc2858409098e19443c2450b81420cbe24e89350dba4acc197836906da4c7c28546dd8dba1e1424e89350aae13fc263836b12511b762d0849d126a250c328c7dd25ee183c85a86510992058c22889288d3717cc9bf46518aae2182285c50b107d16ae20492288aaf1ccc494452da16a1f742648625269d144e903827325f113ee259869e86d7067c1b584091b0d13d606b826089db12a432844bd8d5644721fec0091b1236042168d9887e7123c24683f30e990fee19c879487e74c7c47f410d821a16aa1d9c52d122d067e0cf883a83430d1c6df419f838606541fe819f07e612f486484a1093a24d438385a509f61d3c276859908120da435e851311c20c940d083b321361be4830842f124212a41fd41a187fa067c1f9870709f613d42dd8195097a43240d084ed0b32433225ec49d126a0ff40cf83f30e0e169427d874f09da1664204831b001212f435e8e770a26098c1d9451391ce4bb44a544bd8e9e06e425384bd098e13fe25484ab10d912f63c287870fba)) (q (ReplayFast.packedGroup 6 0x7941bd43cf882e490a1d9c4b309361a841b586a2871f16cc2d6806284bb097418f437d814a026c0184379a35646921b6d1db1c5e43a42ca806286d7152c874857d013d0b263108758853304cc16482990dee05b205bc57b016e043c1f0841307b21da21b4c48d09890c4618b866f00120af430542f58b86196431e42eb80aa2bbc1c685290d1d007e00f870885c7007c95042dd803e2d3a169c01f255d0b3e00f8ac6859b007c93042bb803e4902148c01f16f109ae00f85e884b3007c65a4255803e1792129c01f1c31085600f8a408423007c6dd4165803e05920fec01f1b2d079e00f8de283cb007c66840fd803e03f2091c01f0245078e00f8b5e83c3007c30d4143803e18aa096c01f09ad04ae00f812c824b007c202411d803e4e7a08ac01f2731033e00f80ce8227007c8bc410d803e45a2083c01f0d19027e00f912680c7007c2814031803e00c201bc0630262494401b408f809a07f2043c051233500fe0278386806f00e4904400b803e00dc005808f013e07640438551001219d4242867308f611cc2408125007e475429a8107055204342a785030f1e14140f0919f0f32452495392331ab2062c651410d89021214004847b08e64754339866f0896315433185290c1610a49548460820f027c240800908f6021c092800b011e154418b81070c1e112c62a8be72656198a083c01f013e00fc2408485001211ec23991d5010e049404781d90cea19cc6ce854f0a0614141c7403f803e027c005808f03b2002433a867308f60c5c240803f0a5248fc28182bd0a9e112c5f380870a1a027c092808f001600fc91f838f1b9a0ab469e403f803e021c04f81250016023c0ec85510cea19cc23d8481007e1494281854f0896198c62a403f810e143404f8125011e00fc6eb8e1b1ce214d48cf82af0f361e64881914903ce00041c9403f810e143404f8125006e023c01f810d03c214d48cf87990f3e452417592a7020e06246af4107855e25346b8818b199100fe0048317057e023c12a84a716a900de005808f013e021c004848508f611cc2408d891ba214347098125233e1e6c881913f1a8648fc729811525c6078c01f86df1e42041a005c08f013e021c0058df50012362428686730cde384c09288b5233e0aa408a879b21ce440c01b80610852182c291810784aa3932005c08f013e021c005811d0a1a04940838dc91bda14d48cf879b0f321e7c881914905d644fc953894d1a7235840c58cae820f04940838dcd0a6a1434089919f1ebe32ac3cc8d350316452420a41258ce611ec33884810c861f7c1bc41078a1a19cc23d86710902195409a8107024a044c711812b008e1434339866f21ce440c01b806103ce10a4154860b0a46095470d41258a1a19cc23d866f090232cc66488b5233e0aa43cd90e7220600dc43980610852182c2d185230cb2330c225858f18ad041e083812482571e6c12c8e270cb21f7a092c7ed0255041e3f681350caa143433984730cde120445a919f05521e6c87380370852063c6a781250c16148c083411d8012121423d8473090236048ea8535001235f432a81131ebe328c0c78d30820f352c6a8853306d5023e04387f1010e027c04785cf020e0024284811d1b12045470985350aa6384c1d2855105a600246c483f303c5047604785cf00120c5c15f83c107520eec6c2811d1966383c1488e1b001236141b6825516b5023e4bd808f042a050c1d483bb0422079439687f084230ea400f86750ce61fc47118e1f0a5245a20f2c1430caa0ea400485310fe2388c6c2923f1a7a445c884913e8287394c3f8801f0012362428681d90cea19cc294923f0a06350c297854f227e0de42a9409f810e027c15d80870aa2002404f8235164d041e45682f51ba1027e043800b02860c4418b818d05c600242a8823108f612040f28107089a0c5c027831105c619cc239867109021904273809e83cb15441bc81e50cc62d120f2c04f247e0f3a0a1c311062e002c043818d05c600242a882310286041c3f881e4820f11ec33884810cb2041a0f2c47b0902113c592414386220c5c043818d05c600242a8823108e619bc24082bf087a050c58886e91bbe36f41658d7082871fc4043413d8ce611cc33784810c0a168c294843e824b19642d19193087d047608a83a9021904566e882af1ca5043671182af1b99027e909921e810f027c086866f0ce6002c08a8211001219d418d813d023a050c28f851b04c61204239843d001219bc043812503ca36246cc8d81076e1ba2092c48108e610f43378ddf024a1ba20f2c1e504aa39346fe8e71076e04d20f2caed15d60abc70183b71ca5021e0048cab19460ecc0438cc8828719cc33a811d028613dc2b74143803e19cc33a811d0cde140c2a481e506da050c1b686730cea047412983f125de0b8457942538ce619d408e8b2683cb48bc3378673022a084433a84db0b320c6c188827d0012098c57682cd03c9047600f9289023904f63378637001504966e88dc9076e32aa08ac01f001219d43398317057e4ad432f81150a0615241178572822b13dc2b8410d813e002c0048673062219bc18b818d031e0af409e8049024a49f41718115021a0784108c65f1f850436240847b089e002418b82bd0422094c0868e131ace36c43e18e5484a7357c6d18de10f863732086c311062e0b8c1298d651aba) (ReplayFast.packedGroup 6 0xa849b240398a2e00e44a682af2265025609880948a232c2485244fd896e13f2286c627215913be19084ee862319cc188425d801209720cbc1971a5d142e1d586ec8a030ec432344fd82fa470204bc009012d11ce24c847285fb127c17e43418682443227bc49925cd0bde28e82f683c70c340f1412f801204ba27ac091149d0b2635682c8811f148404741e781b2079a277c2ed0e8112f60aa92d484cf49e4133431b8a36497a0f1c31b03c50ece1a383b285470a8c2e6447d88222c9a20ac42126110ece355841509790d3e2478b3285c31a9c02f4283963a0a2c57941dd868e1abc14141db9a3a201c28a41d98d6213120ebc6a907650106337831e803b00740eb81db09ea20da015c351063d007696584fd09de166400e8810804b1e8c3fd401d8cde0b8423e8105003a00940e18ec6803b00741a7802a803b007427e84f709de14040158349178a007408281cd10ba142c02081d9091e23ec48081530842128c02084f70a020bf431c91a483b312ac0ec84c70f0a42d43ee849d127d068607592188083068400e81050cde076c0ee8711063e0d44015c8dd051222c200ec1c5020a007401580dd03b6075c0128261008100960ed81d704c20092285c40f120d140e30f84ff82ee1142275d36309a5136e356828289af0bb4259c325138219f2253c491064a0bcc38f877c893b1fec723935c890b11641b44473895e134a230c49109890d1678d8f9705663d82170c105004a010211dc4a30349036e0128461008323742398810804b07740eb8041057a036c0128343038e21d443782870fdd036e0c79288808300941a280410386206a020c02506860d1c02088a7116e22342308287102d01060e380db004a0d040e1823b0082226c14388008477225c14387fe8083071c3358193004a0cb414a823b0dfe13ac02087f484770094196823b1045036e01283430386209a020c295032619ac11d86ff09d6071c3f44025804a228c0e381c309de19bc27e801d0056036c2cd82e0804b076c0ee831f038e0074012802b032a036c020447d83b6077496592c7063d11ee1c4843e88e70a2c451446181524a22222c17d0e950bf62f890ba85b31acc24d924285730ab43ba913e856f1afc87442938cba15b20cec633218d04a62388586821b028c0f6822e820317fc3e440ed9d0e3a1474581111d99021e0808e33010e0d0c665823f062a3a6c096835f01da0b0415e81eb03ae067c2dc918b0b4a065423e8483032e28c45088cf902c611545144101810e0d0c11f90cf218a04340ce834306be03b4086825f058a1a0411f8b510a46021c86281290982052c15b8ccb025a370c15c860301b20be410085cf0b120a4c77d85990d6e15fc0808a6f01ce031486393a90c1e38fc0b18d87081206a457086790fa21f5c50b8a130e561d9416c82fd07d90ae6291834306be1a0432f8599132a13c497042b784be0b1429186811f49052e140812504f504a608680ed06860d7c094814b04be34220a5c343025204340438efb218a08fc131857705721a3c02984a3038e052a094c10d0686021c86290cf047e04a40cec26303ee014c00f414ba2fa0fc4708412981da043412f82c50a460d0c043823f199616642be8433025a046c06c8129039619ea094c1cb12b104360438efb0686431411f90cb04c207d408682cf01f63842086c23f04c20d0c04390cd0a4e2d44867825308ce01f417c40ed847e021c1a180ed194238cc18f40ed868608fc0868263010e0adc18f819b033a4b7c0768129253d0436043858900063bec1a1819d047e043427380ed04f6052c91081c707e110f637e93390ba605663768ea28297043428d818f132904361a180870b12000c86290cf00a2007a043c3170cde19d400482bf010e129c2918598810f072c18b8009057a0afc33a831b0ce619bc338834306be052c043828104f604342fb86b682970c5c00482bf057a19d4337867106860d7c35b8dad1c7617dc170843d143a05640a5886f063611140f2827a888b19d4339831b021a0794140443d801219d4339823122ca083c03143f18042005c06e43e18e8e06aa1bdc5151f96347206bc2271aa502461f080d703863004466828905162ea45b38b1701222aec21e8c0c828b128c0a281a4812308fc13081ed1c6e04041a7828101220a941bd40d781ae071460a848f1819035e0e18c0101ae2d9c14583e18382271206bc1c3180206d455d8333038a305406b89c5181a0a242078ba924320fc40738c1b07c216943ca443d838a3054247840f175212ac0e18c010666131c90c878501ce43843ee8c1b0d2a16941f0443b99d610040b185a519f110a62dc8466882b0dac35044138c5e18a403144058956335a1fec4a9091a1b5441443d98c3e178c1c783d8812308fc13d90cd012209821f9c23f01a203ec9ac43f1847e16e41a88671050203fc07d83f30ce20d4411f85b9050203fc07d83fd01ce4d244e290e5157618345ed8405217230341f88c150d521ab460c91e7182d101619986ff0e7e06b445084ab05e630543568c1687fb0c845ed8a4f07e734ac14843e19752119c600823f05020d3c55d810f095a123c26387850fba1e5c30790b50992058c1f043f18956103c24784c724321e1407380eb051642d43ee8ba916ce13240b190e118364d743cb85a50c1e0f869398c1087b312dc34f437b8062))) (q (q (ReplayFast.packedGroup 6 0x191433e415d817a00c20a2c6c10365001e0038306828314a41e8401d814605c404c80308027187c22840079072249c0098647000e004c00e8145036a0504254866b03260cfc235859b02c61f846918450828b001c009801d037205740a281b5216e0074254866b06ce0d9427a885f0672064c85082fc828b12a4335836106c610240568de70289057648e848d08b22514497815d081212a4348866b028a17841b181931c52219c0de86bc82bb12a4335836706ca42dc468833905fa1f840ae86ca85fb1a5434985a50c1e18120aec1930c7d00764a080070372004c00e893c828b131c2cd8786827308ec0a2814f0061027e0c4823a803b046c0ae81b50282128c25d801d02720ccc2558641015a027c1b0836706c60d946f38deb0d961bfc0d680e7240a06dc68f846a836f1a5c1b54141836e214a09cc8e308b2235204fc139015a046c0ae84bb094619bc0ca848907ba0f6c04f91a506fa104c1e880a18a3a146c978409f8236057425d844b0236057409c866f032a12ec251848902820f6c317809f0d2e02820a0c23b03124c22050c15d0bc2028420e81410899028617e938301410bf6056836106c6312c81d41398236057421281732611046e25d84a30cde06543538805270208cc1b685e30bde0ecc1c783d90912109c014801b027208ec06f871702361002009c1b900260bf449e82e112810bf60dc84a905fa054c0e0823b10262424062830085fb18fc9c6892e802706e4003801306060c140da82fc860b001c0dc8303002612a40a981c1036a08ec062938d0fd60c04427401380260c0e4978153047603140da81c110162164255890306030d841b2848f081e0fac3a984c680270c040da889507020c0c20a816302f605cc0be8031060a244446981c1091e004c31d43058842054c25081950ce212dc24480bd047624f2181c153038612841b08365109e219c425886b10c6123c0e08101047613f43f58845018a2124207832102421d9c1f54301912a336429481530606116c18089448607225466c852902a623d4180d1c3047506e60e081c3060a237c25586690922064c2cd86ff06ca0d9c39c8785102612ac2488333260906de22c886282bb24ac22c8914828305ec05040079072001c1838141092219ac3528304828305040038307107219ac0e181b511b2212c352848d271a23520a0c307000e19ac41c81b5028206e40ae8153036d06e642c86a5091e240a0aec1b902ba0bf69c6886682bb06e4254800d05fa0574180848f109e12a4180848f0842230419088a1241e1cf20dcc66b036f214c32386a482bb19ac0ae86a5091e191c00688c105e624320aec85310c600341798844828312a4335848d0606217a003c307036e001c49c4013881e2062003c007091e2422003c8390386001c46f400d894610842ff815d0881001e4938839037218f4003830109560c12003c2f1055220e40da8151000e0d34424400780260034003836706ca064c255833324da2ca40b686f70de205046a0463d8c7a0bc4469888f053606d40e0817d10d620643c1920701d622e231ec30109561a320dcc1b9060212ac42f81b5107106e617988c2836f20e42f086790d3e06dc31e81b91246077446d41b98cd2124435788d90d4a06e2357c1dd11bd18f649781dd11c906de49e85e10d5e06dc0e0880e836f18f442f81b710251abe493861f218e0a24459469f907219e434f89488d4b0d9c1b2819309562ca234fc5e1126e18f4346c1b510d519e63468941124e201433c93808d1b1a9c4a046798a460f6231ec4ab0c7919361a991248c8f1784320891909262412320c48d091e23f231fc1b510cd18f60c9836506ce19a424886cb0f0e1182183c5e112650c160da885e86070d9c1b2819316510c061b38365098a0c143c2830306021ce2182c36706ca07641828307165118de24f801c85d71af40d940ad89460bac11d8059015a0e3429292f08c570f1c83641b9837221620ebc35103ad18861e6851f07a511ae0c9836706ca11ac38181aa8c3710ec07381ad051a1c0430787e51b6e105c302d2531b0d17c619288a08bd3187c8d245e78c6611422f2c0e7087517860e288388bbf42e491845d384b6037a24ac67f092e12546324025a16a1f7401245ad83d635122d0c4b51f71166e1b283670d95121e2af81eb04c60c6c24382430bce018a2bdc4912636417a2bbc335064a0814248835b0c9a194c86892f68ae312a42558ad68aaf119426384a909562b9c22c8ad68aa7123c27644fb8d5a13ea137c57d1d25049e0938049038a45f2101c26f00d6080a1d9c5230afe018a00ec01d07650df600e837c871f00741c74413803a104a1b5c01d06d50db600e836c87b300741ec41d7803a075a0cfc01d033d085e00e821681430074050401f803a007a169c01d05a50b3600e82cc8577007415d426b803a09aa12cc01d04b1095600e825484a700741294215803a0852108c01d0421059600e816483fb00740fe41e7803a079a0f2c01d03c903f600e80fc83c300740f0412b803a04aa08ec01d0239045600e8114819f00740674551803a1e3a083c01d020d027e00e809e80c700740314031803a00c206dd22d0d150256218804301290076444801d01b5130e24884c3105115060f789808a67108425a858a8a634cd49b3869e8a5f01e4026852b0e69145e34080828543) (ReplayFast.packedGroup 6 0x3640f246c78f0a42d43ee84c90ff61e5c56e935c8d1b42d43ee87fb0f2e24c49ae4651802a06d415486510c8e1b1c346855305122a8a346c6df0d191b1e3b58a930b7f08fc2df4651836a1b1c3c3879121721b6437d86510d921a361448aaa8ca31e143ee92f70c1e1dac11f87030ca216fe865868d1a5616fa381c17d23d91bee0da86c70f0a1f7497b860f0dab054411d80d101b217c422846c78aa64834392468d83d602649bd46518f0a1f745454015802a1944245868d06cd194600a8c41002a19441448bd08ca3194400a86c7002a2fea363c23f09560c84637840f2432131c073879116921b642d388a105da13d2328c015036a2b8a0d0c62702fa4dba00ac1a109161a340d080150bb6123c24684c118c22fac631816f05121cf45dd87dd0de64bfa0d0c6b1034113b606884d78be24c220d0c4d70bb6005432884ed0daa1b1c5cf81a117d51b1e19a8459240e1bec33b44ed89da2fbc5d081a1881e0682276c33505122efc20784ed25da486436387850b4a039c0be87dd0f2e183c939465189ae176c00a823f0ca21b54381833509521c241928363076611048b7834917ad1c265f88bf509da11643c2939722de0d245ee470389821afc40293810b2e1824211938a8dab0cd4254832105e60f84357c1630a7119462ed801509ae1a8463544d78bb600540da84d70ca21b54357465185122aa226bc4c109ae1b5455884590ca24e5c3798aae8dab0cd4254832105e605bc0ec874308b21cec36a44d7866a13045668ab515a613b419084d70f221c0c36c86f306b60bb455e4707864246f214bcab5052e2af2381cad515ca116432846c98aee1b245694015802a1ac6250868d82a6056c0d280d1082a17c60bd868c802b00542adc48f091a317a00ac5db0ab61ac400a86a117d90056321824d002a0fcc38180ad0be2102462583cd271610941be45f1896a12a497692190be2131a350c4b50d411c0e25a86a118d91ac614484b5177a1a8620784ed25da48642f8c7850b4a039c3fe847f26f100562f8840f0029156e2ed81b50d422b2c20786b089af0cd425488290bba1f443ec84d70ab61f7439d86950aa616948c78ab88d4306d435046fba5f22b7493646f9834a0d8606883608de7065411f83490c7a1afc40293810ddb165c30446e9950e181619f926d02c61b0c307847925f216949d880e726f1176e2ed84b50c0a1e1485a87dd0ffa1fec9ae847f0d97039c2d293788c0b154c61345db836a2b0209cc89907e60d8409c4367891a1b2a17ec43b06ce0bf22dfc0d1006114e625a81a708a24c24307847f051a4cfc073878519d610242ab4015821e1fec14686ff0e0242e43f29231240220a49ae85bf0bb615e492588f90a7200522f8c4ab25da131c90c87850f0e1e4407490b90db2143e3ee8797216a132491892010be216fc2878e650c0919461028acf156e103c32846e58d7e201236fc7872172480491882890b12173c544839515411b7611f82608db72afc22c8ac28dab154c56446cb891e3192364c325105219f455a85cf1bd22a52363c4a9098e1e4436c832106b60a241768baa8d6313b43c886d915660cd43ca85a506420d6c1768a93231e02422adc491151e2a442ad84c68d431a8456046af85122a82352c28915591a861448aa68d3f0bb42ee84b28d23102c897468d82e600c22bdc9f713f627e44d7857b137d195e1be83d085df0bbc32b467984c209a428d8fd68c6f06f41714615884e29da2c9c1eb219609a43408c9a884f070c171ca77038a0b8a095ce2f0255065e22c8b8482eb0a6c0cb916b02ea0d2c951859285c70b8c641436181b200c2171c2e314ed0a060f2828085c727f430a82e3032a109c0e9866f13fa06d461b8c8915b2319c31b85530f0a1f743cb86791df6191c1b0467998ce154c3c886d915b230dc5fb8321167a0d6c8ce82ed1821191e25181510be64d4496c823a884f109c53b446b8262191a213c9fd08d627f430a8c37036a0b8c56c8c67091e109a323c16d000f46a400343d98d4e0f6230bc617042919162cb859500c5074e0e98c868c2b191c5c7436199124c7460841d383a6071453b42e38c8a27f20e9ca77038619e40e6867913fa18543228647171e30dc1928c8315b22cf4248833309560b8c6448361233a2fdc27a82ed09660d6c0ec895503a61cf2171c3f306a21fe487089df0b72183486380ff09ea0bd486b86c10c1e1974100916709de0b8c5fb4679836a29da323c28b186d19165e58615851230da0e9c7dd0a1e4bdc34a86450b7e14e42bc85a90f561ebc2f7876d03a6215c1688614803b00749d546418922131c8718780846b07ac11a865f058918fe19584408b1b12ac36d840489cb15e429c85bf0b1a16a43d684e48c7b19cc8874637866a0ccc56d40158f4e1392003c0070029181600386fa89cb001c27245ef800e48922f0c0070d91166e8439279208d13f6268905a88d7103c633416589760592230c6a71c5e0596350861702c911068ff90e30909109e875921887b308cc1b643b38e7a1e143e8835b08c2194c91842d1867e19ac0c990b50fba0b4439b43678fca039c38087fa86cb0a6c67e4363864a41ec265812086c307ac4c0823f1a56432c0a882c5057a0c2c14e829f0a4634ec092812c860f108425c43058a3e0e3a181c4bb0c6d0c06311861900c506e62118c948367)) (q (ReplayFast.packedGroup 6 0x40b205bc0b717c6310c2ee8c30816f468c5f285d517bd00962078c26801b003450480b7004a056c21084a30cde065443883dd09ad009605b84a3004a060c44c932306c2316422841838946188c0c1836c84cf0a9c2799220804b02dc056800d258a1304372802513c6099c0da86c7052205f429c429193c643e413c938b08a2108c0b186090c7602846ec4279938e11644df42678946054437c817b023b026c0c84025801a4b1408e80b709821c943c287910db206d413c829104ce1bcc3238297004a25ca14bd2c50e4a1e4436c878502de00944b142918cee1c941638611052e26d4190832884f3047400692c50cee183c36a80b684cf271c0b789a8823b00344e940b7801a02dc133811d13e2279c20586df1372283c4fd8457036a25dc261411d84ce02dc13c800d023a06d436f84a925360a444fc89ef12ea26dc4f283210d221e14194802513921c744d34291a16e0a3414883f308560c9425487db0652131c20589dd105226b2194c3350f0a339c3c84291864a0cd4254872503b20d6c4df83fd135104762548267016e003494d84c113ae272c4d589cd0652102c2638787217215ec33e84210b9e1f14006826709524a6c4e680b71396102c2638787217204742bd4267816e09e4006929b1bfe099c4ec8a0f13e227ec4f3832508ae102c23287872172125468a85890b9e0e544c6426784f242dc0068279016e37fc13381b509520a444fc89ef12ea27944e4837108ae1a44806835b9cca1e12148c279001a4a6c05b8dff05220d6c4f0845713e910ae4df845713790fce4f4845713b50d6e26087250cee1e1c30790b90b8e3452148c1b50b5502de35880b7001a282205bc279001a06d41f989d3066a02dc4ba89b706420a441ad82ed216e2722148c4a90a5a1cf205bd0b725360e644e980b7051a347c328428d92da259434f8962816f183c313829125ee1f9c36c80b7136e1c1c4e440b789524bdc3f2873b098e1f9c36c87e121720cd43358325246248041ad86af03260a3405b8727085626bc17689be8d5f25b4414896287e709e400685ab0d5e054464f84a92536183c18092f704861f843f290b90e76131c20483f312ea17962f2828c87e71dac0a892312402173c2c48cc507e609922d5c00d253600344b386c909520a343cb80e70fca16ac21d4651898239bc37f90b92462171e2e786d28af7273c4eb882913550a463618677067226ea13cc2910dbe09e2148c2790942056c44a815319b214a40d280d10be20a448c985c726464d941b0429182b612840a981a501a20a4213cc00d036a09e4363871f0e3215ec328472d88b2273c4fc84a7135d194638f86130ca115ee38f816302fa15ec73747098e12282a38fca0d08b227ea38cc279001a06d432886c98c1e1abe99187550df11946363929b0d5e469a13cc00d036a25dc26086bb253613143c28787216a1f7485c86c904f21e5c737860f02c64c8c38b86f90b46194237cc1510ed61be238bc46f227509e64ec8a0f141a09e44fd4709936a20a44fb46fb941617744da45878b0e018a328c651213d1b7e44a815b266e3362364c96d12ce25cc13c89748af715ec37f84592172282c41489b48d8f25b422c897285231dac14846a589ce151c346c38d07a119468b08a0b136a0ff44fb4647933e05bc4d245eb892212344fc42dd853618d416e45df8846434a133c8ab04cd14069c285010ec240ea19ec33d174516fe07e81e7884a4c220d8c55d0ac6018a0c1c6190cb2079a08ec15b0b42047420a417f8846113a08ec19502fe060c0d881af023a04ec08980d11b05143e97e866289db189c646448b809608ea0f3c64525e100563118450801b005424581e70922123c1b3800d18e5079e00a876b02a2079c21084a102b6293498183f381a20a461be85f10321079e2458c41036a005424584ed07e6079c148850f243203ac58042918c8e37a42e785bf0956486426380eb0f0e177c5ea41e787e60054245876b03ce0a42287c40f05122f0a148c2891601079e0a884c103d6009c6f4829b03ce48748dc8e4f1bf5079e0138317061605440f58d271bd208ec06880d90d7e0a449c080990b2a079c08a854926850fce0da8015091613b40a8850f1b66327c1f985bf881e31ba1f9c25307e61dac25581510982486426380e70f0a100485a84c902c606441be841c8a1f00540da848b09da12ac2878557098a103c632845918e1143e1f980150ed616fc0da84c1091613b419984ab02a21e1485a84c9035a058c073850f0d7606442f5837d189517ae0c8837d257210742b98f4b209e422c8129091085e195464045dba40a4c22287c4b50dca17ac2fe825326f211fc22644ed958a1a943b585bf152d122e00a815109da122c0d280d101b217c420a8a8709da123c246850f05122eea287c01509da1dac2df92c289db0054287842102b613b4526450f8a1e176a312d0b50fba39bc31287968a1f0054328868d0c8e1b1c28785530d430a245de450f8c861e143c38791216a1f7485c86d9080a1fec9ae80e90a1e1a845e046c782a2327c6d984a90ed608fc36384c70812094c2008d2b03c91a36328801502a206d4364868d0aae10249c5846f0876069494a853901a217c2346c1510f0a1a340d2846f08da1ff2346c0d101b217c434687848d93194400a876b02a206d4363855708124e2c237843b034a) (q (ReplayFast.packedGroup 6 0x116453a40e582ee12e40728481053606140ba8d050b7d06be0d782cd03210bde00684c1039a00345db82978512290a148c29108ae116c539429194c21164532428d9506116c533422188b207620dcc63305d106de2488a5a834f123452a416b88de108c34586ed21d105a6290856a829f014c8be408da2c2023209ac40f0b19004e009811d801a130418381cc811b1bec4fb4013801a004c4ad408989820ff2033c46f261100e696b8268806f066470640278b8a112a009c00d0982004c08e8027039a05f42288635261210942118ed3058e0e640d38bb7069606140fe80f9006602940338d0f0072088474880370c0e15b4290851b0a0a09a4112808d026a3a547cf80891ecd023683a8f451f161bd48224039814a0b1c1cc81ed032201641e885670c12023409a80391f3104d60b5807108a500e67d08e951ece00e47be408d811a406a033c0a50696457c8ec83cc804f0474009800d0982019c01381cd01cb4c2421184510732069c0728df321a618e490285470b7e03e4052803681cb4c24211847f01ca19341a9915f0b7e02940684067801a13040e68bb7023a019c009800d098204d40a0c40f14d904d600a930908de0db409a84510c3e109425a91fb028104d60d3930908a20e64687920503fe16fc07c8033014a00dc17b80350786064402b814f011a1f047fe90071f4e04d47f5408da0ea42047e08135208900de7488033096a0a449838059029e00dc8ee875b0ebe46a43738169011a04c474740379e8a3f0401b8eb6829f3e647c58f731dee3a520a0c399232e16ec032860b048633fc9b38667006a05041e48191228609920a0cf8f20d61f047fb413f87060f4208ec4c1023a05f4769911508a1047625a84c101161afc360806726121144237847f0906108c212862f0d32323434b840719de191402084130d1e02fc28e85510521022e260806708a2047430f86bc80cf0034013c4c102ee0732009c00d0982312c20e8013004e422c0e68c1d176e019a013c4c100261afc20e800d039a05dc22886971a1d004e0068c4b0982107400981cd0ea22edc0bb908b14d61144687860f232e05041c293948027130400681cd02ee3b4c0068c4b098210740e6813f02ee004c5db8a6b004e3d1c0c791231d72411c228860f0cba022c0a0402782ee004c5db8c4b001a29ac27f860f004e05060a08c2305122ee209fc1771da604fc0bb8bb7029e3e3427f86590cba40740c89089210a34fc8db8ff2829f05dc0098bb70c2629ac0a7802788ae009c61a82891791053e534814189522eb430e411d896a47ec984845108de196431186450d1d009e25484c70f0a1f74349934f06790036358800d004e03660be85e6816f3fcc165901c805719c411f802a814300c41b0814e804f028405b8151004e4c24237811d0df103466c383cd060a0f4a013c02709864e9c25940b78986003425b84c1016e4c24228846f01b202b40a081b70372104c068829681b3009c0508195001a06d405b9309084a114464680d9258a1024307842308fe11bc1cc84c30ce2130412686c10dd60a3425584c70f0e42e42bd921901ce4de434e838f063e1414120837d047a0204100936703de0fcc83a8ec306ee3f4a1f9c2790e5a13bc4da423d86c2044c0a7c14f03490366984842308a219c46758d0f0d3a0e3c18f91630c4102de26181b5004e027c25985eb051a09e439689d513ee26d434f8a0a8143130c0068027096e13044f184b30142107411e86290c5e036425180b70c8a42bc169423d8982003420e84b701b202dc5ae40d9804e130c4f1842a8143130420e80270986278c259800d0982312c05084650f0e42e427980ad028208f406883f28143003486380270986278c0da84b709824b1462584650f0e42e427980ad028208f406880d902fe14b4018845508fe46ac9a580e70e4601d4050850112d114b625b842508a913ce36085a3212a458438444b3898600340da80270982058c04f85eb0dd613cc4b6896712e625d44b285d505e212ca279d26d06660cec4d0428d92ce0a344ba44c3801a125630f8899264611442f4835b86c20d6a215c4c10d820ff620e8c4b2115009e00680270c3e0ff42284149895605221fec00d004e187c44c817b06c246941adc46f18b1022e1dc9084804f003425b8027013e4ca4013809f08a2130400680270116050411e80d1015a027c25184b706b50fce04f84a3096e13041adc1b708260a5e05082919a1e113420e84250cad08f604f8451037318a431784130c8a4bc429581b8813f05ec0b98361013d022e00680270946054437c817b016e486c04541b98c5218bc0adc64504d105062ca920325e102de25182110b664bc432281b70371022e25b9273080e18a431783db0c8a0b4a013c00d096e009c250815b02a6069406885f12651009e013800d098206d43758c630116019e144806708b22f1a045c6db004a12ac2638785216a10145d98459175d019e1448bce804f003426080270dd6019c20786a080cf130400681b505221b0437585fb096e11943c290b5211610741cc907501160e640578ec300ce47743af86e70e424c0411e8f54804f130436080b7098200340da82910d82009437584650f0a42d42fd84b7211610741cc9075004e022e29892751ffa101404540279bd2009c05791b90a3a050205bc5a3016e427a148c4c10d82) (ReplayFast.packedGroup 6 0x130418281bd00ca38bc2b4855f083a0db408e8ddd04ca165434283010cc104767d5836c81fb0034032934d005238bc1af830d1b8e130418281bd023a199433391af0c460dac2f986451eb209942c88ddd083a3eaa032c029001a0d7c186830b060a06f425a806501fa10842998c79265246943e5818d0a22115487884bd07e609bc8598dca81fb00a4032800d21b603f422943858972199a07ec56901f90196260841d00c903f633285ad08550196014800d06be0c341858305037a03f42998c7900ca10cc25e866704aa3d642be840080cb00a4006835f060a12d407e8533061a06f40ee83851bba0cf4132845500ca42ba1c2c029001a0d7c18284b501fa14cc18690db03ba0f0c1f884be81fb00a4006835f061a0c140de90db03ba03f425a83851bba4a54725826521960584032921b23410e161e184c303d60e1413144c387e212d4215855f097f43cc08680dd07ba0ffa215c6650cce10ac2958d44897b377494a93308807148c20144b9879604a41e94433819a10ca22ac30104aa1982217c455085a10bc0c78f4888ab41340c784311e71033631180cc886719848d2851d08fe15bc121c5451b0d04a6027930a823b38bc33291af0c460c04322836d048604a2029c07d00ea08da014c00d060a00a4029811c84b708fc99790cc80a7096c2198343010e08fc07d90b7097245f4112805300aa098c2c4800322ae11541e844b9896a47ec11f805d067a07f4129858b0c61096e219856904b602bc004823888671ad421983f105f6119c2a68343047e12d42d891fb216e018c0d88e1103de3262259c1bd0019115632f865d0ac6157416281f52349047608e800d0d6a114e18281bd01fb039407e411d805215a40578051846e08e425a83d1260e108499487cb234900a600684c1005211541a184b308a6014408e41df890607f2028c23f0c4e05f444c819103ca0144908411d89820034182800b005211541a184b308a611f435a81bd0686021c11f84b503be0be431884e70c4614cc2a4811c83bf12d4073823f0b6e16c48fd8063067a12e40c8932903be450a25ccb3502c606a450844b3847e3754058804d1aed114e20e90b7068608fc2298e1088f72a4c2c692db0291119632e845088ab003418286b5005206f462580fc88a705ec67542a7954a18ec5d240fd94de2a4c2c68a1e8053002c006830501fa00a412dc343010e08fc35a813707e245f400d9167021a085c2b2820b0b12166400184f9054e387209bc343047e433402e86dd067a166418f84f90afa463c17c82a7026e089c0b98190805308fc2d382fb0686021c00586b5086600a42b2910704b62602014d16722f6037418f802925fa45ca219c343047e433419e825b886616620efc1990e1d03f600686b5060a077c2b280fd045a096c8608403a00609a212dc1df01fa08b400684c1083a1ad418281dd01460e148c040fd83be159432e865f0982003400586b5060a06f412d8ddd252a12d402e838906ba08d407e864923ad03f694a8e4b094a058407e8190846b07ac64d90ca81fb12d494a817d0312358c2f880fd046a0f7412fc1fd0911096e0ef865d08a2096c260841d01da077c2b2865f0312470c221425b860a1304006841d01da077c32e865f00161ad40ee84a504b6064423c8051044a00a425a840302c201941ca425b801a0d7418280ed07e205f40c480fd046a08bc086803b04b603740fe80bd2471077e00686b5060a002c0de81df1bba392c02e825f22c6432c1308265067a089c2cc844509f20a9c1ae8cee84bf01740de8e4b22ce265411b827500fa0d74229831e83bf0034260830522ce107412f81df031e063422a86270cb24bac6a244558842198c38b85f508f5077e006835d09820034182841d04be02640c7818d03be07ac66e82bd053611520efc00d060a130420e825f031a459c00586b503ba077c8bd91570052090418f84ed0cc61194291857483bf12cc27381ef067a37ec18981de89671194180824307851196331860b23ea100212fd1670016265411c823701da097c37083f104b603741ae831f0052114e229819102c2143422ad18508a1114e0be87cb0a1d10ae8d784cc87fb0ff474681111d9d1016761810b1e1d0ff608581091d110fce19e826504de16621e1c265070b019420043838b0616ea1bbd18706a701ec228434b95fa1634549433d84ca149c1304307a28242a2182c1c3001907f624085cb063d030e0188361018507d621185cb19de018a0d7c40f177905de1808c8d19dd0476905866281fb19742a491ef08a103e62b884c70f0a42d42028ad081cb103c599400d823a0032045c5d514b102265d884051581004e61e8459185d0036260800d039a03e404581af0026039460e808881f30c1c0d789d3002636cc04580f926ae0bdc237846d0b1503e600684c1039a004c00681af01160c143b58a6b03ea12e407e806501f2481207ec1af004a004c3b58177097212f40fe80fd065a48142d28795188107d604481f514a50c1600684c106090c1e00684c11a050b3661a8459188907d622b8a548203127c080408b8116130400680130d7e073432693870d820b340fa4037806e079217bc6450b0908462a383d283eb05dc3b581fd03ea331469385fd04221a045c98413097d06be00682f712b503e607c837d035d0c1628181cc830b0a2457e41759506))))) (q (q (q (ReplayFast.packedGroup 6 0xc940ec41498c4e05da09bc6410f02163c2349032822f2ec4088c28716dd04366d985f700c5040e1ef824881fb02741458b5281f3096411d40dd8092122a06bc1890829030620483fa811f000c6b48e3280f742dc10e4029809e0e32006c00d0052070c4ad405d8cea3892015d29f0055014e7e587f704c500ae25a84011f5646ac1c14029801a00a40158fb2805300a40738053001a00ac0de80f926b603f2014c00d0056436c0e181bd01f24d6c014937908fe11c41ee805d22ae037411280d700aa1024984939d022d01761fe818d2611014e00681c3037a00ac1af830d021a377413090cb00a606340c780af011e089c260841d18963fdc7c7909119823f247a54053801a070c0de802b06be0c340868ddd067a099494a90db00ba08dc02990f3020613c40608d6d026e1664153868c80bb00340e181bd00560d7c186810d1bba09947259295065a12d407c935b005204dc2b0811100ba102403d405d81ce436c0de81490b2a09ac0fa816300b9044676181111de905265378149143104de260841d026d0436006802b06be0c2c07c810d031a063c04c80a326ca00c41ee9378821b003407c81c300560ff425a937908fe0f74984844b01ba1f2c086407b9b0e468423f807b2611053e117856c81fb039415140f981f200ac014800d07ee06f494a80fd029e07fc03a9163230e363c19e929907960e340c68414829f0034014802b01f203f40de929507ee070c085917d026f312c77840fda1b64aac0de929506be070c186834722fa099409b8237031a03f209bc57d0a8a16ea07cc00d00560d7c1a381c301f2151486d81bd0052465c8fa915d0ad6434c05791a506f211442108409022f058c02e840481f3003401590db01f103f622885df261103e607c802923ea434c6d4802901f247d486991970056003426080d7083a46941e884211b8e0c341af40f9801a00ac8e440d79e1a045c0878e8c810f10246754051855e34da01bc4b507f200da015c00d00a20d0c11f8029098235b4015817d038618f40a7808701f219140ce86b6810f0144006802b047e169c17d817d029e35b41a1863d010e00a426084290d6e19bc322922b1eb21c5c347402b801a01440e180d701f200ac6b68343047e00a426086b70cde010434181c3010e08fc1a181fd096a12241fc82f901fa45f400d8c8d089503f607f80fb096a021c1a1823f04c203f40f2825b0be20a9410792cc81af00340288343047e35b4260802900561adc020846705f615340e1808703fa12d42d880d707e2384409b854100c617242254137896a19bc34186450912172492940d78cde119c17d854d047e4334130868301ae12241f780ec8057003402881ed1ada00ac35586710386021c6d290c701f6323400d80dd026d07b6006842900a1053e10c814e81fb006c0f6826681f308fc07e405d94d6155c07c878508b242d402e42a78cde127c43840f981f20a9a02ec05d1cde2b7a12ec48f091a3182032c33702910146028800d037a0194204834f069508be2a3845082170f4c1e6851f0fa50196006810b096a019403a81bd031a46846c58d8e821708bc032810b00a203940738029001a06f41e983cd069e0bdc0be825c85ef147c3e98d0e845f00341ae810b00a200a425a83d3079a364c923410b9896014408584b3045e039c151c34f08f50976549858d02922c0419c8af8845f0034355805108fa014400681bd166a0d2a085c7b5021604ee0c68cea82171ed4625802904ba01442b9822f021612cc1a78a93027616343259121160109763da825c84bf036410e425d989600340858051005215cc11786ab166a12cc09d86552445042e780810b1d3d08be75d810b1e1507fe0de8d7a82772bfc2c68a9480bb2b9c2c68bd280a3003401484c106ba014409d8075037a06348b18d8f230e01748658261044e07fc31e82e90bce18d432286b683ff07f498441698c8a053e31a82e882770144006802902d2108416e81bd252a10841ae814f2612469403d85f11ac6363c8c383010336432c09d825c829f1ed40a741f5832211440b081ff268505a6028800d0052130415181c3037a4a547258ddd00ba05a40de84b50386377494a835d03ea01ec6b183011b1e432c004825f0d0612920fad30908a207fc352823703ea08ba151c051001a00a426081c3037a0a8a12fc5f11ac6030412f42a39bba392c94a841d029e05a60be81910bce05842c986b6829f12d4151807d00f6014c0a7930d02d10a8e15191a10a9a053a028c4c105ee0142025c04f009610fa03bc07726510bde057841d00c9014602882f7060b108416ec17d26110146032800d005213041b583050f6a05f41ae930900a2114423784810906108c90285670c660b7430487b90d1e1ada137c42304dd0dae03282f7060b02bc3da42f7801a00a4182835d05ee05ec0b98301001207ac0f6803b02260c7c0fe813b23490c163da8064860308e4117856121e507d62b381eb03e90bde228930923ee4812150c3cd07a601542b3838c8303060415042a3a1e605a2032c4b508020ffc92983db00c909be31682a282d308dc0b4822e829f08dc11785210d9d0476089821680cb152c8bb4029801a00a47d9806481fb43340a7826280cb00a4006835f061a019426084b501fa0474137855d23f60bdc32291b484df1074219411d81fa00a4006835f061a) (ReplayFast.packedGroup 6 0x169467c8b4882ab102413e8d27100e0f346254147a1ea4884929854d1b0d050e2ab863b0f0a189458d41359522116454a401b8662006a072c4c105364a947028807047607341a08146804f130401d802706860d2a03fc1352441009e2608331039a05440c88143003605ec0b1803b166a4c9403f80e51c42009a072c33106160c4c70880e701ca06a44b04027896a05449968f9d004e32f203fc97d12fe26244c683631315006e00d81fb06160a7403f414382860d24260803b0695051e0ac83d11449050e14d834909820cc401d8711039a1aec0a8932d1cf638840c88e010622180c7ce817d054a46b413a83fd130903ee14d8179040a0cf201dc331098200ec07d8e7306a207340a8823b094639ec189829f06f503ee01d8351005603ec0a38155031218342dc90c70576424c0fc827f0626086c2ed82c305ea307a07dc02b00760cc41a881910b72431c87a820904fa0c4c18c8e0103f603ec00d407f8036061c0fd921b00fe496201dc29b02f219c4102833d1c024a94863803b02850dee68685b50b5e085408a923d05a50da69928a2706d21e143ee8a2d1442417c518434b8d6e0d7a102c19b040903d64ea80f513ad0cc60dd8330867728841788a22866306f45db82e2865b2db422c8b70863f262422c898285c31754528424b9aa604d62a7845081ff2e645b393971729034e2da862f01a503ee1a88671026a387418f84130496034a07cc0fb01fe03e20accc2502b21bf428586cc859f1a9c2c24299874e41b20fcc1f91c21078e18983ef03c50a1e2b0856700c5096630085ed04a5082686390f526ed03e607c82cf1cf504d6189829f042a09f2092c23f041100ae26086e2801b00ac20283f3005600345c78287038e27f2006c3f3024a123c0068135005609640e3895a801b00ac1f983e1038e00344b88287153909660e1802a83ef257c0fb8956824b00ac0e381248473116c5bb4125824a00ac1f981c3047229bc0808a6a847327b411ac1410b19089e22c8a7c83ef253c31f895c824b00ac1f983e1038e00344b5828715350446088845908ae3132088cc6108b6312207ac9930c7e273a078c99908b2267203ecb9b08b22e32015c02b00ab0b8c0e08a76805701541f983e101e200ac07a8111043228ac3b58db301520d2c1708235025a1664092807d07b64de2088c3f301e203d41ef40cf85321cda04eca7108ae298a015c0f10ed617cc0158219198a07dc0bd85f1019e089a015c1110202156c2f9823906620274142802b170e2e645bd84570a25044650c80f58382003404e40f18856003408889d2815701641bd402b883200ac05583cd01ea03c4983833d058903462f4841908fe034211cc6a7043d084652c845914a901561ec81c114ee0fcc21483d90382015452b8211095629fc53e8325088208ce22d8a7100b2298a108c33b095629fc53e849102ee06cc1788a81069a13d202cc421096a106405583cd0702135c1ee80f107fd015621483f307b2070421982390202096463d828508ae2e5462d841901560f4c1e6851f071a015402c8233065a08442b642598202116422d8c51050a10640558b8707a60f3428f838d00aa01641198b3884730cec0808a6b240e49b4073816304b20a1451d8a2b03d602a49a183f9047110ce1ec842b8382295a214c3e107b2037e0e08a18817b037c05e822e880b071c10c42e181524d0a068c0ab01a1016e2fc9189053e29346ff87b31a3a145402d82e11cd63c841fa87bf26310fce1f981c31485057625b867108421dac0ca81c10942293498f800d1cf212241c0815c87e70fcc5e54403853606540a8823b24c60af474d80bb0ba510060be83fb8c6a11421f9c3f30382290a1fcc31b26890fce00680fc87e30c9422043ef83e64a721f0c1bb037a0f661ec80fc816f02dc7c6426185e209821efc28514750f6600682e287872e2422b8b7c84cf0c94133401b8036005c0c343839d7649ec1d48eae86db03bc9cd434185364ad42b692370a8e0d0215bd351056d0dae307870286bb0c2c189829f0295092635f824883ef36cc00a8645261211bc9a841efa20e4bd2096c56503de08e2091c23f04c643341a88671199607dc09685b50b5e048c23a82d282571a9c095434b8152121c4ca432d883202ac929832c867b051c0aa803084934e04968880480bf1a9c02f4241842a4da2119c1eb1a51089e1209352825738bc119822707b20c2c095912904921a22095c46f0b2a1914342812b0b990ce60e08a7a82df0c8c990411b9bee05ba02fc05f02350cb60858d86863b134480f4159984a1bf40ac43018d5a4dd217dc61f09f507e6122803081fb03f40fc42f9a6e631f2102c2450549078618982c0833f078418e819e83670c9419a84a9040a15dc1d9873f0fba42e40d992f683db07b409042558a66095217bc5b9223e43bc13f42e581ee10ea15cc40f0c810a9e6888062854b0d248b642a381de09ae079803084cf0c8c5ce42619d2e417a09bc48f026d096e50387811335096620c8cea846b07ac0678d17080608d2124c5e300c5030e08980c282d710840b5423785ca281208bc045239d03f608b810501f903360668572845f06548f9412b8d4e04aa113c4bb08c10896113852e843b195415c4219801a18520ffc1051ad907f619983e080571004015854b06f107d60b1841483db132c82f41778922)) (q (ReplayFast.packedGroup 6 0x12c0a884a3047607040e180c509ea12ac54384c50f0e1d8c19b93b101ce274c61380250b7201f486340cf8096070c015407da6f218bc1eb83db07da16241694027819e03c403e804b0662070400d8365004e0c8c07d848d091e09740f68c0a81f713d419481ed046e155a013c0cf01e2012c0e0801b06ca07040a881c3183a009c057819102c6469c5438611046e18ea078c07d0096070438f81c305160b3203ec04b02a203ec10481c1003603c405781c303220cb40b1817d0992051c85a87010f0a1f9403e855320be2e0a067c0cf01f3012c0e08426819f033c02581c1003603fc19180f906ca0434246809103da31ea086c3230956131419484f481f30d9c19983230956481c93681d901ce058c07c40ff83861ba462040cf8956130408686b71f66033c08a811f0cee0dac07f411f892212345c54115971a2e745cd82670881033e5b98c33067e033c1b586c2821b012c26081c10386006c35f88050b9e04345cc83650c0a12345c4826116c9043602581c10036070c5b98b6d06ca123406740fb832e2e42067d31316e1012e0258a3a813b048417882ff05ed012e198804b1431022e56081c712e1012e025808b013a29c406780fb064612ac2468a8109ea0ca42638a7708120504172895a81f719bc07d873081f3324c5a482f1056a306a04eca710096027452b80f58d6a3eca04ec48d011612ac025809d038e0d0c00d8a7d150212143c287dd216a45bc24e8245048e083c1068115067a078204eca5d0422296419f86c3272e49b43078a4902c647b201dc3490075022e025809d0116033e538848d044e0ccc19184ab098a481c936879101ce058c36c8a7d14560ad409084f48117012c19884c10116041473981cc8117012c04581c714ad02761a886a70be6047c167846d0d46489c333408b9ce6254a025c04b147501a61ab802a80970cc450c804b14fd01966d9861f044616d42d78215021a393c331404b80964a3425584c50f0e42e43c290b50326022c154866906564c9c33f895b14e2071c2e88a570666481c0bb84c9049e01a4067404b86622864025808b00ca2a144af8a7508ae29e407c8a6680cb0274025808b12b6071c52b8a8114ee019427a816f14d902762558175065604d2025c0f5013a012c53b40f58956022c07a81f6826b29f42208a7081f303dc20c843a81eb071c01540e58c4a074a06ec33109821adc7d981cc811728ec0458a7f095601fe15c8a6c80cb189c381404b9b66187c1118cc7042900ee1058d9a8037006c01d804b02ae39ac2ff85590589012e00d803b0cde0554032804b003601fc642845918e901fe3b581fb0521012e00d803b0cde0554025806582a208ec702830b0626355c06e80f8809729f403284ab00fe00ec02587850fba006c337815509ea417c060ce73150101fe5168065167a1dac00d803b0cde0554260833b01ca069c5248337272e4ec452e80e703f616e489a406586622842025ca6b098900ee00d803b031a10540e9403b80ca012c01d8331038603d2032c95b0097006c060815702b203040ab807f0036012c03284ab029a32a42e7813503f60a3209ac49105724c9c3ec873b098e10440fd8a5e80cb030403f801b0662053450d845b03f62852025c0c102ae01fc00d81350286053465481a904b2074c21081fb096a038403b8e370062012c238840701ce28dc22d841100ca2da20d4c491147904d6060807f00360cc454f845b029a07ec54c40c180fe00ec00d81350352070c6168c33183a009c3b580a506fa00ac25a81e507ba0b3420383ff0b4a030209ac07f003604d411c8c7f08ae074c10d8c5c8473116422d81d30436314a09ac01b00fe04d411c84ab0572074c3b581fb022108e60e9820904371dac0fd42098786116411c41fb86fa038471b414796ca11645b44143828e006a09ac07f066204d207ac0f50956259a03fc01b00fe055c0ac807f0076006c511808b145e12ac0ab8491098a1e1c85c81fb02864c9a0fdc49102ae397414d8313068628cc19b93b101ce355a045c331143101fe01d801b011606a40e18c3300fe301462193970056311a03fc07f09561244262878721721e143ee801b011606a401d802b03f24c9c2e784270ed606a40a88e5d26fe0784185804d03ca355a0fccb6116e24cf45b941a982a20a6c72e408b811629fa0aac29b01f63972045c07f09564a342628787217200ec00d808b02aa398494683372762039c16383430626355a0aac34309564a34262878721721e140aa93270b9e06a414d9341057e002407d41a985c2292a0aaca33053633d472e8a3f0ce203ea045ca35264e022c52a41478536398203fc01b03a60cc44b0834306be06340c78e5d06260a6c14f8dd500fe09f48c184508077006c0a3815102b200ec18f8154807700ec0a38151003605666548601149a39ec024801e807700ec255828b15ee2bd41f88af082ab00ec0a3815100360d3c90380e71cba0c2c189829b1aad051e1ab83312225050e2e78ca880770d5c01d40e589560ccc0808a6b03b20c8c50e403b86622582013cbff08b2300a00dc0270cde0cc401d801b02ae054407d8369145a1164513401b80760cc401384c101ca006c0e1823b09461afc73d82b7232a0c2c18983f50c61006e198834f004e00ec0c880e5003604041b48135098207341a1817b02c6050c204814702aa) (ReplayFast.packedGroup 6 0x256c017802700be08d40d7405f8b1a290a017c01303860192013c0f50025007e00f825709c5007e0178fd08037071c009c02716de006c00f802700be02ac009807d00d2123c255815305c6336444a813d06de274c063840f098e1e1c3b183eb07ae08ba009c05f004e004c013805f098201a4048801b003e02b40138a870156017c01284c1049230f456089d3185e006c01384ab098a2f843c486d70f0a42d401285d90112067486382ef09e902f66188371184102462cf86c10122426a02fc02716de009c01280690156017c05e840f13a502f632081370956031c4b3405f80be009c61f40918b1e30fa02fc01b004a009c03480ab003e017c56093890946123c4e9840f098e1e143c38729012216243478be1188202f42e78327052a0b44732825081230094013801f0156017c9c48069091e0b8c0488ac113a6103c26387870ec61e143ee90b507da0f5c62087fb0d964d7205ed0b5004e00944e98c0118821c740444091818e274a03ec027004a2b02034cc27004f01f404880ab1702009c19984ab017a1e143c890b50db213240d6870702c6039c5b3806901f902f624784c7081e266a048c07d0179021e25b91fb01a101f604380c500fa0a2c2478323015602b400d809109562814179809d03fa07d44fa4091851626ca043c07d0156031400d801f015a0a2c4d9828b091e0ccc25580910e7a1d0c85a873b099206b4263816301ce021a048c2850e0e268c4c381a10121027619984ab01390316055828b13d902f60128a9c815b02ac171407d8156009403e40ab8382007a025d08d20920fa4775401f94ae0094889804b01ee007a025c0250982012c0e6409d85e6088202dd21904e64bb2025c04b14ad01660bd930880970194255805b0036291c536804b091e131c2058a6300b229da045c48f14d901a615a8af280b7295c0328a6b0056016c255804b098e1024538845914ee29f421d83790c3e2a02025c7850f2242d436c84c90e0e058c0254065804a286202dc33309560c8493681d902c60bb4025c01f14560ad427a403b82c2066421c402b8036291a013c01b16b500960dd8637176e0f8200fc3df1485006e0068331004e006c0ed8d1d03e607c4012801f1431006e012833101be00ac1ab82e306620094015806500360d5c26086c115be00ec013842102ae0cc426082e70dde1284526889526060e0405e402b804a0cc40158105011500ae015806503a500ae01381010036009419884c115823ecc05686b6804b009c012802b03b6016c0258069066202ac0c3829d18f1016e0ab85f903c203cc106827b061631e2025c0a9275100ae01281c11456009c01281c1038e12ac0ab84c1015200ac02d8c37066649bc53f819102c6132485a804a80d30a6c105817102f2323c01880ef048a169a02dc1c702ae17fc3bf8e6b0f1a057c68d81e10d7e0c2c14f829d03e608540a5836d04d500ae01280a9004e07042558157020200ec0c8816300560ccc93784c9216a29fc025c3b314f900ae01281c7004e070408084c10d8212ac0ab81b716de30fc195802b1a36110c02c8fca8057173c30085ed0cfa1f4485a81ab1cde0cdc60384b70481009601380250bf234740ed815f03e600ac00fca4d003e3822015c4c10662009c01281db039a34740f981570bf207840af834318f20a7c14e804a804b006c02d8027018a0094015842719b201a42e7816309921bfc85c92310516281a015c02700b60314012802b0fa2109c66c85cf24622e5a012c427149a070c2508157084230ac981815d004900ae3ee90b5004e006c062802b0992058c2138069949a12840ab8421032202bc981402b804e055c00d80c500d2070c02d802a80d301a400492a4805700ac04e40ad8b3e02b2062c01b0662130406281cd00b6009c2cf80ad03a5031602d80dc815b055c06980ad018a346c16092fb03e60a7c10a8586818b18042f682a6815b078c2f681e0813b130435b8fb303f1016e013809d00b6019204ec02706621304032934d0399019601385ff02ae006c0af878d1a360784185829f053a07cc025c2530501009e02581c10662009c0328a9d00fb0a2c4b840658662009c032804a80d30a6c0b8820502f2342c018406583862b02013c04b0382012c213807d06ae1304025802700d205440e08db300ca1af40568c63095602742638787051642e412d89ec815b01f41ab84c10096009c034815100ca1af46d981c10956047c5cc86250f0a131c04ec4090b3e312c68881b1070901f602581c10096009c0a8807d00ca109a03ec04b004e01a404e807d084d02760e18c3280fb00940e1804a804b274c2558025098e1e1485a87dd18820cfc737869516822b743fd406982a2128c11d85f30d361c549a88e150a4e007a013c02701e201a4078807d004e012c0a881c1013a006c056832309560314246848f04ba044460582f1015e32940fe40c5864612ac14589e3015e06440b181fd04f218ec1788236815b012c0e0801b013a05441048147015e02b40c88163018a033c10440f180fa012c0e18012819f18ec20483cc80fb01f407c409d8382100a03ec027009601f404e834d0382156c19184ab098a1e4414586d901220484502409d80fa009c04e80c5891a123c5bf409d869a13d425584c50f221b643c2872b240e039c19984b7013a2e5203ec07d019e009a03ec027069a))) (q (q (ReplayFast.packedGroup 6 0x49475b41719dc63bac0a08ee882df026c59c85d9168905960c28b1c82bf1c6c3bc415da376027a0a9c5350c9e054a0acc0dd06b1055632a853502a7027c949814482a3066c0cc837c829b013c03d414b8296053482681072111053609080e320ad052e8389041022a41a20a4c3990aa902ae1cc80aa813f0e6404f414787320dfa0a2c3990725031e1db80c682870ee40634141876a031a09fc40d018d04f61d880c682730dcc0634137877a031a09ac3ad018d04ae1d580c6824b0ea40634123874a031a090c3a3018d047e1d080c682330e7c0634107873a031a071c39b018d030e1e080c6815b0eec063405b8a6e016a01cd30f007101fe28f80ac80a703d4347403d85c6041c0e9400d80060724001830103ba03f409581dd0006003403f84db061a0c0435680fd018e014c01e400d8006136c18786ad018612dc30f80e3001a087c237847f08420c1a03fc0030d5a187c03f8664822b0ebc06340c380061ab406141118c3205fa086c5470525040e14b8a568203126400140ff8962000a07dc43d07aa031a07cc0c70ae610f207bc3e719e103d624d800281a70f4c06980c681e7034476d83e31db903c61b880c681df072c00140c7818e000a076c0650189039e0df800281cb071400140dd88de11da06dc4af09d503564a880871489031e0e28a6280fb4b5c999407b871211241c3405b8f424a42009c09b018e32442ee8c7a800701f4001802700f6004c02d8003018901ee0e1807a8027004c0e640d381a6036c06a80dd1d61031e2eb85d918f9006e34590e900361bb2043c0c71475017e1098645042d009e0df81bd176e009c043805e81bf338c1ff4027837e06ec01340dd81b60e9476040db81a603541dd83a31d6503561df83bd0531034e1c1927b07820eac83340d1a01e40841f28ede813b02740e28a6c819f0cd44cb40c5804e07144ad40c39b660bec30f86650cc214741c74039a4f200e2048c4170121002618b8009057903068838678815b0f1c027921e8137026c523400380060ce2055c00308b90286001845e813f000c231409d800631a202ec05d2175026e00181c517f10246256861a811702e408c91568113146c7d2408189361acc269407f839201fc2b4898680ff01fc2b186ad079e059423783470bd230da03fc56300fe15a40c2407f8d5a01fc1a8912c80ff185c9b5407d8006320a03dc00314f5019600181c90671017602e8254802701fc00181c518760714009806480d31a5c0818412805f01a461e402388f24502009c1c30006109c03e81c5005e000c03e8023002601ec0e282eb13fd01ee9b884268027109c00983530272008e00181c500fa109c011802f8c3e060c0174023884e004c0da8377096a008c0c481a508de112a011c451084d004e001801301120714213807b00f9004e01181c5084e01f425b861f0102004c0c6817306c2107407680268103109c03e861f2645008e0018089038a01f4213802300f701ec017c62705d6000c0da81c5084e26c44e88a01140625bc4e189eb06421f6c24b802f19b63452011c023084e4dc403e4023836a109c03e81950122008c040817d031a06240b9835506c2069423880c300f60524584813e81030654213807d036a0244011807b0c4e0d54984846f084a08f40ef407b8116109a017c003136200bc5004023804605ec991809b0c4e02041aa807b025a0522048c427092a01f2009c44f08f21c5c212801281174c8c8d2845111320d6a044c42700fa027c0c1845080fb0714044807d004d022601380030e1a0224213809f047e0d440ce81df2611022602f8027010f000c5e6407f838a009a03ec003028901a61458b9480cb000c574405f800630ea02dc0030cf500be41489f2804f000c4ff40138142006406140038006086400940258a920ba2006c61f0cc9000e0e381c114ae000c0dd8a19004e29fc2538a7d004a29b40068a43005e102c531808714ed00be2488669066612ac0c983212432131c13687870f220c2485c86d91a2a0aac450402583762864001802714fe129c53e849109821af454080251486016c3d88d150b9e29b42058a2b19fe298a012c49109560c840128012804f06ec50c800301160ccc25583210026009c0958a7d05e602740ec823314ed009e19984ab1502009c521805b08120bf453b402789560c84012c025098e102407b843b14ed00963c2832919e613d2006d3490025000e523800d004e000c53f84910026009453e81b326922a02012c0132692004c523819f09ea0094013800314fe0c9424884ab15020ca453b84c70ed61024151843a8007291c536800d002600940018a8114ee1dac1518a77091e12ac3128785098e102421d402783762862001c67106a200946658123054616242cb835d00064312012c0d50249006e33980da8027006c00981c31475006e012802f0956004c0e1801b00fe256a012c013038600940138a7e804b00bc009802503862a049c68a7680574af40b3402780260c0c012c0271476004c0e1802514e1009e0e18012804b004c0e1802500ca12ac013802b064e29fc2208a7c804f009400d8013004e006c012806500562a0402f882901ca1f4202fc02514fd009e0ee81d2804b004c0e1805f004e004c2468025143212ac53e8459090a21443c28a430182189453b405f8026070c00d895a804f123400d80130386) (ReplayFast.packedGroup 6 0x11fc6c340dd8106021405c858901ca032c8c6927901f6027453980f101b710bc2cd40d3810602e40728089019600f48c68a7c8197007406340898a3602242cc857f1b0d031e984818d01a5023e01980f308950076211847f0106021405c80331b0e0e2c063818d003a02bc0478022818f0f4c143810a810b035c01c4083817200cc29180830202108402480590d02167c7b5859924ba055c0428315262d020e28b808301ea00ba060c0e7017f039450c40b981ce039450c80b901760c94076828b0b1203bc07280bf145628ec081919d09ea1f6c9008497013902fe00680e5150102ee07780e514ad02e6019806301ca29fa048c42100d9023e28d814e811b03cc228408181c201f605d826280f701ec823903d0246414203dc07b20ca0464842407b81c604f48364003829a000a03ac159000501b6947800280d701ec00140678122000a031c0810005017e18e800280af075c001404d89fa000a024c473000500ee2c0800280734d7c0014033895e000a017c4d3000500962678002804714fc001401f8ae600bc2b5401d8a4a00a200dc00b002f105c001400b82fa000c00b90b7004a072c00584cf00ca1ed4182801f003a023c77d801b0b46004e0098142803b039406581791c6e007200dc349011e3bec11f801a803f000c00b84cf00ca1ed40be83fb039612d407e808f003e4cec87486450b86008a00fc0650006072c00f81650189007e0be8003002e42dc01283050396019407e80390f6a031c0c785bd002605f40018017216e0094182803900ca1ed4063818f0b7a168c0a1401782fa00ec89b8017000612d40be80490c4e113c241803b00da0b64088844507f60c1400f80c10cc603ec1128032802f05f402486270006036c01d801700320cf403140338cc609dc134401f82fa000c01d804900da189c06d82d90c8600cc0728065058e017c0c880fb00ae197c2cf801f009a037c0688051086e059a02fc0030076072c032817a80a300f4062404d8b3e031451c803d0055007e00f802d1471012601d817d00060fec18281cb00ca0144051804d0092019c02f86b902f209a40ad851704dd017e0be86330372431c12f405182fa009401d817d00da03ea01dc17d00764c8c3138d0f19d601ac03a403b80060b7406e830500760a6c0288445088e018c03e818f01ee197c0f74051800603740be802501a6063c031403b80060b7406e830500ca00ec359805101620e1c07c405182fa000c16e803b084a00c421181cb00ca023405c80bf00a2099402f8168811b05f4675405181fa079415a403b85ba11bc18280e5090211fc25a803b0006109421181cb00ca05f402882c9088a189c0c880b124fa4dbc33182770c16465c4c7811d01f901460be8025060a168c16e846f01ca120423f84b5007601941c38051011a052a028c0fb060a168c032817d030606e401e84dd02ce05dc028809a8307000c14780dc80cf000c25a806709a505de847904d0282422206fc0df032900962b9802f0049050e84f9081024a428a09bd09f2102041c83140c7826e031c27e8143212d031e06180c720b904de0bb8ec2804b03cc012856a823f10c487e4105a02a01fc80440f38ae600bc86a40df826e0454755406385361004257817d03464a9470081c90396134426e82e9232218b4031804d07b6037c2de80fc8193168c838406b8ae600bc3674047a202352201ec13f013900be07781850ace060c01e85210a3e146c28e802f20c242ac7ec804725c61c143a2806b1e260fdc079907d214e08ac3ce900480d703cc83e822b200a150c336402f830600f400185670a3e069408f802f0aca00f40c280030a36147434385670a3e14841158187024e01ac74e80c90e0a42043a2820307220b1c16590831f160b0c0c584f70209061e0d48ffc824f3f040838fd2823f00bc0c1803d0006159c28d8521013a0fa408f87050f52061c1fb81990456049c76c81971df106662b3803d0306147c0d28002823f066474e811f1dfa3b5c0938e98830f00f429085671e0e3bf408f8e9d1d1a1c141159149014e3bfa017c185007a147c28e90630a423edc15781830aca000c04d841b06360314017865309f906162b38183007a148428f851b202240d47d78e9d0e0a1ea40c2822b1d42031c81641859fc6065c81b83f70355060e01e8183204a159428e8183007a000c28f904f212a422c9b6842d0ca631ea082c2c5002500f600184d1035a000c28e851b0306147c2b38565007a061c05480c4807b06bc0828185036213dc01e41b1813a071453880f1209a0e5400941af820a06140d7809d0362071407080871dda3bbc771842d05f106c604e9087208e03c417c41af8886063c0c34195832a41320d6c0030a3614742b28053051d06ae80d8fe31f5e032478141a5834e06920d4c1071fe1069e0d3812b018e41120d3ceb7020e3ab20d2cec309fa068608f9074833f134400141999f823a7483e41978af209c429e85a8814f01cc0534187830e411c752812b2075065675e80c72111061e0c38eaf020e3ae20c3c0c7023e41920c2c6a90d0d060e2b3809d027e03b207bc4d101f503ce764907d023e4182068c0d101ee03ca0bfc3231475019e0be806682f7028c0bcc283018905c671b80fc821f15e42f7407580ea034a084c10f021205c20bbcec502823ab20bac003038a28aa0b9cec31d8a)) (q (ReplayFast.packedGroup 6 0x5143ad90ff015600842a18073028a1d743cf80290a0a0522010c07f1e6610c4094902e803f004c2a1807300220634002801b028a1d6c3af90ff0e36027c329865509b2105403f81291f35006e002818f0005004e002818f0006004c0088005031a105403f818f078a007400d8f871f12195429b8507008e027a00dc41500fe01bc165801b1e8204c40ae8653025241da00dc6552522057c04f4013802206340028415009e0dbc0c78f2d1eea041429b8013078a007480b8507003204a480c40198862193c02380aa80274b5c85f8fa9012a4062008c065001200140c6818f0022404c0278033002602c403b807f217e3e1479f906d236e41c2009c62b1f0a495c79f4011800a013c004818d031e01cc2a1841500fe00447c88019078a051400e875d00263e4a00ccf911eee1054077800b25ae42fc0918345058a3e34197819f0ccd00462a1807300220e5c165875f0e3649c2008c005031a105403f854300e6409c00883c5028a00743ae902900271e7c2838148802301fc8138123203a067c81640058012063400c80210022067c0098005003e008c08c8f990596006c8134023831a0064009800500460b2c7c240238032404a00fc005002600440cf8021003206340c781e706fa02cc00f8f850596404a00fc1d100e6150c0a28757003e0b2c7cc401f9e623ddc02281310bc10016008819f000a00647fe40138022067c00280191ffa00440cf8019031a3e64010818f0122004c005809d01e2303a00dc0cd08a1004e03781d10022008400c818d031e0f240f3837d0166004c7988f3f1e9a150c0a291f92521004e022846a80230634687801d000a0064004818d01ca019400d80230016004c0289157005a004200dc18d0036119403a401b8a8a00240c6801f029e0294984845119d613a403a846f09021a5c01b85ba802302dc589400580120634002909919d600240c6801b049500160c7818d0012092c0c0800b06fa02cc0a882c7004200640028f5120563e54228906f0a9e01c40124005831a0024125818f0302002c1be8151058e01e4010801901220394077806508a24c2485b860f1ab6153c16f82db0c5a107c2408011000a404c79880710a7600ae0988027a38a0512008c24502f24c54020816f0b463e5a002c245016601e4002807102f24c54020816f0191001616380251e7e14ec0a287570eb6439c88191a902da00440028133004e3c8c28c8e59028e124c0158f53086a4b4c3b785230b82043c7a7402b9e46173c15782c503d2093407080d51da1009e09783cb033e3d52012c045026205b437b91a90de217843ad811709c2073c0a28fbb044a41c2010c019001206340c7900d1f023cec0988025004e092c005903d004201c482a816d0a7646a43ad81448043009c00490990041009e0c6800900324034012818f1e763e040988fe900de05b48d4875b014e40f2012cf81058e0b2c1258fe8804304ec02680198032008c0c68019261211bc228800901de00cc1e4801d005e197494b802101b2014c35c402180320f240c68451261211bc019802f0cba11fc21191831b0d00660c684510012033400c819f004202b401d40218092048408a903e80330634984846f006600bc012803f028241e2009c019004202c2004c0af004e028c0cf8009031e01ac04880e5013a00940788a70801306340048027033e02bc051818f00d608b4228865b058a08ac3218137006a004c79e8f83009a3fac21882b10169004e09382af01350026057818d011a004c0048027033e028c04c818d01ca03bc032930903ce05ac01e80308027063c05780a300d6024400485a3004e067c00940098146026407280ef00ca1dac004802a807f04640839096805700c4015803c804b4114026812520b9002604c80a30ed600c40cd818f0012009c01280af00d602440c680e501de0194019808d07ba1224211803d03d60b1429186030c8a11442a78230807b03840b8402780ca03140c780af014601ac0488027013900ae0f5811304c5009e054801d01ca009c116802b04d201f48ab402b815e039400e80a9007e04fc013822d007a03c40b3800b01c200b401580d100c22d94077870b16da43fc17880a0807b00f47718269010d00f60409156804f02bc09f803f003a03940258059004e00b40a0803c804f02bc01f813f00b2009c072801d009602a48ab806d00d20074057813f2096411c7f385072016195402d818d1efd01b605480e1049a455c0599171015e04fc051813901e205045688f0901d203ac0368ff303a214dc103871322061784030816703d605847a38131045101b68ab806989ba020202cc0af007e04fc84280af00930124824404b811600ec0254049820e419a01ec1091e0900ee03d8125028240ea01cc0d70092108400e803900da14a401d8381007a168420a854702fa17c40349130807b1084063403b8842023c063401d807602e407780650b12020c00e808524f2007c02880fb231a30a405e80db186100ee032803b0189007e047801f08fe090a00ec083010a039c0328033003a032c1c58059089a112c28d80890b3a063407a83cd005e4c1c57780c08077020c04280e700ca00cc06980f5005e00ec01e801d01960e2c02c844d0896146c2ce818d021a0f34150930701831b743dc91a08077034c01d80c1066602e407280dd0a362a04033808f0d9e) (q (ReplayFast.packedGroup 5 0x39453e400d801a0b8a009c29701d900160768e6f0e021f9437f90b9095a19ac199819303aa001453f4011a23622ac333400f867e019a004c0650012000430a40098012003c7619097026a41d2007c00902e6030c09590788013000c0328615082a446a003c10100b9001624b82892402345467c84e5269d000e0d3905b03423b0a000c18f031a0024002841508a24c240f384810906108c00880130002006c1be930700063eec7f6862b1e7e092c6ad82df00860b1c85b82450126472c8384003801200140c684150036079c1be93070002004c00893090846120c240807f08a2063c001824b1ab60b7c16390b7048a472c16280071f7a3c7c7df8655023d001e0038f4120ee0ab401040078caa08747a182af161d000e7f78f271f46195489f9105013d0006002818f0006063c0c680050012105403f80110026000400c80072612108c22880e501de0f1400e8075001e3fec7b68ff90a0e01c429a81450eba1e7c0a4400f803e3fd47b7802309aa137c29d8fff2306462c3219001013e0ac4218800e80471b443ad90ff0676027a00fc6550a6a027c3b8877722921e7c0a280711ee2141c6a440199e523c5c795807102aa0492003c001031a0014984842308de10540c780ef001611140dc83c5003a01d498392a523a61a3c35c4001802606340328009000a4c24211848309021144307841500fe079c027818f01ce025c03c824b1ab60b7c05892bb00620b1c31990b7048a02cc8e582c5003e001c32a8535013e1dc48a48145000201c4011821d1eca142400c40239e2a024c78e4007800e3d5c7928653055e2ad42f28bfc800f001c7b18fd500e204c4329815c800f0ab40038f9b0043194c2188bf2803f007c7c88f4d1f9e001e0388131000d007e00f8f231ea60abc1ba401f8a6a007c7b08f970086024a00fc0710055004e0088005031a002420a807f031e004c00f8fdd1e623ddc8099027049604c40388535058e009a00fc18d001200140f3801306fa02cc00893090906105403f845106de063c00f81051fbe3ccc7bc8097049604c40388fad058e001e92281cf0086001a00fc18d001200140f3801306fa00449848423090612042288415031e007c7ed8f2d012e092c6ad82df1f5242dc12291cb058a4064327843105662fca00fc18d0012001400983c5002210540c78535003e092c16381290052141401090231ef63cd4368807124fd008629a815300e2006478c401f9ed201c40a981291fc1004e0088005031a002420a807f0016092c7ee8fdb024a3f7a008c18d000a105403f80110026007c0108121024a017c8184021803e004c2a18073002206340028415031e) (ReplayFast.packedGroup 3 0x1ce039450c80ef00aa0394001800109ea002c0ce800880030004002800301ca03bc52b833305e2001c54084ad0c22046c0078693019e026c3f182ff02fe1cbc16b82d502c60804515808d19b9001e00080e501de295c19980570c1a29fc3628a71033e001a001c0e501de000a004c00f1501001e01c80058c86000607380008007040c076400180ca03b405d835700320394000819f002e00240c6818905c607fc0038011000500060328357001a004c0ba80ff00c602fc00d8a7f1502019407f832500c602741ab800502c60b8c00a81110002007409682a6803703b41458a3a8033)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32407 : (runProg 6 (evenMask 217) (s32407,get4 s32407 0) p32407).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3985 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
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
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h14 h20 h24 h43 h56 h64 h76 h80 h92 h94 h99 h102 h103 h108 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32407 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,Z7620,(R u1 Z3 1)⟩,⟨Z936,Z4896,Z936,Z936⟩,⟨(R u103 (R Z2026 u99 99) 103),(R (R Z5659 u56 56) u120 120),(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨Z2992,Z6558,Z2992,Z2992⟩⟩,⟨⟨(R Z139 u99 99),(R Z4285 u20 20),(R (R Z7795 u64 64) u99 99),(R Z139 u99 99)⟩,⟨(R Z1198 u88 88),(R (R (R Z5189 u14 14) u56 56) u120 120),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2323 109),Z5851,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3195,(R Z6708 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4598 u43 43) u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u29 Z1471 29),(R Z5339 u20 20),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u113 Z2519 113),Z6092,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3465,(R Z7120 u92 92),Z3465,Z3465⟩⟩,⟨⟨Z554,(R Z4789 u20 20),Z554,Z554⟩,⟨Z1753,(R (R (R Z5477 u56 56) u102 102) u120 120),Z1753,Z1753⟩,⟨(R u113 Z2714 113),Z6364,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3741,(R Z7355 u108 108),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4128 u14 14) u20 20),(R Z7707 u92 92),(R u65 Z24 65)⟩,⟨Z985,(R (R Z5076 u14 14) u20 20),Z985,Z985⟩,⟨(R u109 Z2110 109),Z5714,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3032,(R Z6590 u99 99),Z3032,Z3032⟩⟩,⟨⟨Z180,(R Z4336 u102 102),Z7835,Z180⟩,⟨(R u93 Z1292 93),Z5222,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2362 109),Z5974,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3260,(R (R Z6838 u64 64) u92 92),Z3260,Z3260⟩⟩,⟨⟨Z386,Z4672,Z386,Z386⟩,⟨(R u29 Z1501 29),(R (R Z5373 u20 20) u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2552 113),Z6148,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3546,Z7207,Z3546,Z3546⟩⟩,⟨⟨(R u80 Z712 80),Z4815,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1822,Z5518,Z1822,Z1822⟩,⟨(R Z2785 u102 102),(R Z6400 u64 64),(R Z2785 u102 102),(R Z2785 u102 102)⟩,⟨Z3800,(R Z7396 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4192 u20 20),(R Z7738 u99 99),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R (R Z5109 u14 14) u43 43),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2185 u108 108),(R (R Z5749 u56 56) u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3051,Z6620,Z3051,Z3051⟩⟩,⟨⟨(R u65 Z233 65),(R Z4435 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5264 u56 56) u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨Z2435,Z6010,Z2435,Z2435⟩,⟨(R Z3316 u120 120),(R Z6863 u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4719 u56 56) u120 120),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R u93 Z1580 93),(R (R (R Z5408 u20 20) u56 56) u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),(R Z6207 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3616,(R Z7259 u99 99),Z3616,Z3616⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4843 u43 43),(R u80 (R u76 Z814 76) 80),(R u80 (R u76 Z814 76) 80)⟩,⟨Z1838,(R Z5557 u102 102),Z1838,Z1838⟩,⟨Z2916,Z6444,Z2916,Z2916⟩,⟨Z3854,(R (R Z7538 u64 64) u99 99),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4240 u56 56) u120 120),(R Z7762 u64 64),(R u1 Z89 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5150 u14 14),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R (R Z2266 u12 12) u43 43),(R Z5799 u102 102),(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨(R (R Z3101 u92 92) u108 108),Z6662,(R (R Z3101 u92 92) u108 108),(R (R Z3101 u92 92) u108 108)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4540 u56 56) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1406,(R (R Z5308 u56 56) u120 120),Z1406,Z1406⟩,⟨(R u49 Z2498 49),Z6050,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3353,(R (R Z6991 u64 64) u92 92),Z3353,Z3353⟩⟩,⟨⟨Z510,(R Z4768 u20 20),Z510,Z510⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5443,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2664,Z6256,Z2664,Z2664⟩,⟨Z3661,(R Z7313 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4864 u56 56) u120 120),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1927,(R (R Z5604 u56 56) u120 120),Z1927,Z1927⟩,⟨Z2970,(R Z6528 u92 92),Z2970,Z2970⟩,⟨Z3882,(R Z7585 u92 92),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4024,(R (R Z7688 u92 92) u99 99),(R u1 Z8 1)⟩,⟨(R Z960 u20 20),(R (R Z4900 u56 56) u120 120),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z2030,(R Z5666 u43 43),Z2030,Z2030⟩,⟨Z2996,(R Z6566 u64 64),Z2996,Z2996⟩⟩,⟨⟨(R Z163 u12 12),(R (R (R Z4298 u20 20) u56 56) u120 120),(R Z7800 u108 108),(R Z163 u12 12)⟩,⟨(R u24 Z1209 24),(R Z5194 u20 20),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u109 Z2328 109),(R (R (R Z5859 u43 43) u56 56) u120 120),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3206 u94 94),(R Z6730 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u24 Z356 24),(R (R (R Z4607 u56 56) u102 102) u120 120),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u29 Z1483 29),(R (R Z5343 u20 20) u102 102),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2524 49),Z6102,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R Z7145 u108 108),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4796 u20 20),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R Z1761 u102 102),Z5491,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2734,(R Z6376 u108 108),Z2734,Z2734⟩,⟨Z3760,(R Z7365 u99 99),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4136 u14 14),(R (R Z7713 u92 92) u108 108),(R u65 Z28 65)⟩,⟨Z1019,(R (R (R Z5082 u14 14) u20 20) u43 43),Z1019,Z1019⟩,⟨Z2136,(R Z5722 u102 102),Z2136,Z2136⟩,⟨Z3037,(R (R Z6597 u64 64) u99 99),Z3037,Z3037⟩⟩,⟨⟨(R u76 Z184 76),Z4368,Z7846,(R u76 Z184 76)⟩,⟨Z1307,Z5232,Z1307,Z1307⟩,⟨(R u45 Z2385 45),(R Z5986 u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3293,Z6842,Z3293,Z3293⟩⟩,⟨⟨(R u80 Z394 80),(R (R (R Z4680 u43 43) u56 56) u120 120),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u29 Z1507 29),(R Z5379 u20 20),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2556 113),Z6158,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3564,(R Z7220 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z746 u16 16),Z4826,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1826,(R (R Z5528 u56 56) u120 120),Z1826,Z1826⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z6414 u99 99),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,⟨Z3818,(R (R Z7513 u92 92) u99 99),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4207,Z7742,(R u65 Z62 65)⟩,⟨(R u93 Z1088 93),(R Z5127 u14 14),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2231,(R Z5754 u102 102),Z2231,Z2231⟩,⟨Z3060,(R Z6632 u108 108),Z3060,Z3060⟩⟩,⟨⟨(R Z268 u14 14),Z4476,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1363,(R Z5278 u102 102),Z1363,Z1363⟩,⟨(R (R Z2460 u16 16) u64 64),Z6020,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3320,(R Z6877 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z489 76),Z4731,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1590 93),(R (R (R Z5414 u20 20) u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2605 113),Z6214,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3632,Z7269,Z3632,Z3632⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4847,(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1863,Z5571,Z1863,Z1863⟩,⟨(R u113 Z2934 113),(R Z6496 u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z3860,Z7543,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4248,(R Z7773 u99 99),(R u1 Z99 1)⟩,⟨(R (R Z1147 u88 88) u94 94),(R Z5156 u14 14),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u45 Z2303 45),(R (R (R Z5807 u56 56) u102 102) u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6672 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z305,(R Z4556 u102 102),Z305,Z305⟩,⟨(R Z1410 u92 92),(R Z5313 u20 20),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2507 113),Z6064,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3373,(R Z7009 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R (R Z534 u12 12) u43 43),Z4774,(R (R Z534 u12 12) u43 43),(R (R Z534 u12 12) u43 43)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5451,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2674,Z6270,Z2674,Z2674⟩,⟨Z3689,(R Z7321 u92 92),Z3689,Z3689⟩⟩,⟨⟨Z908,(R Z4869 u102 102),Z908,Z908⟩,⟨Z1943,Z5614,Z1943,Z1943⟩,⟨Z2978,(R Z6534 u99 99),Z2978,Z2978⟩,⟨(R Z3978 u14 14),(R Z7590 u108 108),(R Z3978 u14 14),(R Z3978 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4034 u56 56) u120 120),(R (R Z7696 u64 64) u92 92),(R u1 Z15 1)⟩,⟨Z970,(R (R Z5057 u14 14) u20 20),Z970,Z970⟩,⟨Z2048,(R (R (R Z5694 u43 43) u56 56) u120 120),Z2048,Z2048⟩,⟨Z3006,(R (R Z6574 u99 99) u108 108),Z3006,Z3006⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R Z4312 u20 20),(R Z7807 u64 64),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R u24 (R Z1227 u20 20) 24) u56 56),(R Z5201 u20 20),(R (R u24 (R Z1227 u20 20) 24) u56 56),(R (R u24 (R Z1227 u20 20) 24) u56 56)⟩,⟨(R u45 Z2332 45),(R (R Z5869 u56 56) u120 120),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3211,Z6766,Z3211,Z3211⟩⟩,⟨⟨(R u24 Z365 24),(R Z4619 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u93 Z1492 93),(R Z5353 u20 20),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2528 49),(R Z6126 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3498,Z7165,Z3498,Z3498⟩⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4800,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1787 u39 39) u43 43),(R Z5496 u43 43),(R (R Z1787 u39 39) u43 43),(R (R Z1787 u39 39) u43 43)⟩,⟨(R Z2757 u56 56),Z6384,(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3764,(R Z7377 u108 108),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4156 u14 14) u102 102),(R (R Z7722 u64 64) u92 92),(R u65 Z34 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5087 u14 14) u20 20),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2152,Z5735,Z2152,Z2152⟩,⟨Z3043,(R Z6604 u108 108),Z3043,Z3043⟩⟩,⟨⟨Z190,(R (R Z4406 u56 56) u120 120),Z190,Z190⟩,⟨Z1323,Z5240,Z1323,Z1323⟩,⟨(R u109 (R u103 Z2410 103) 109),(R Z5994 u99 99),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3300,(R (R Z6849 u99 99) u108 108),Z3300,Z3300⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4694 u56 56) u120 120),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1555 29),(R (R Z5385 u20 20) u102 102),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2576 49),Z6180,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3581,(R (R Z7241 u92 92) u108 108),Z3581,Z3581⟩⟩,⟨⟨(R u80 Z756 80),Z4833,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1830,(R (R Z5538 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u103 Z2829 103),(R Z6424 u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,⟨Z3823,(R Z7522 u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4220 u102 102),(R Z7748 u108 108),(R u65 Z66 65)⟩,⟨Z1102,(R Z5135 u14 14),Z1102,Z1102⟩,⟨(R (R Z2239 u99 99) u108 108),(R (R Z5770 u56 56) u120 120),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3067,(R Z6640 u108 108),Z3067,Z3067⟩⟩,⟨⟨Z281,Z4507,Z281,Z281⟩,⟨Z1376,(R (R Z5294 u56 56) u120 120),Z1376,Z1376⟩,⟨(R u80 Z2481 80),(R Z6026 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3327,(R Z6910 u108 108),Z3327,Z3327⟩⟩,⟨⟨(R u76 Z497 76),(R Z4755 u14 14),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u93 Z1594 93),(R Z5422 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2628,Z6228,Z2628,Z2628⟩,⟨Z3639,(R Z7274 u108 108),Z3639,Z3639⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4854,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5583 u56 56) u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2952,(R (R Z6508 u92 92) u108 108),Z2952,Z2952⟩,⟨Z3873,(R Z7547 u108 108),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4255 u20 20),(R (R Z7779 u99 99) u108 108),(R u1 Z103 1)⟩,⟨(R u24 Z1155 24),(R (R (R Z5174 u14 14) u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2315 109),(R Z5815 u102 102),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6680,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4576 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1420,(R Z5320 u20 20),Z1420,Z1420⟩,⟨(R u113 Z2511 113),(R Z6074 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3413,(R Z7015 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4780 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1723,Z5461,Z1723,Z1723⟩,⟨Z2678,Z6284,Z2678,Z2678⟩,⟨Z3725,Z7327,Z3725,Z3725⟩⟩,⟨⟨Z923,(R Z4875 u102 102),Z923,Z923⟩,⟨(R u103 Z2007 103),(R Z5623 u102 102),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2984,Z6540,Z2984,Z2984⟩,⟨(R Z3987 u20 20),(R (R Z7604 u64 64) u99 99),(R Z3987 u20 20),(R Z3987 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4047,(R (R Z7702 u92 92) u99 99),(R u65 Z20 65)⟩,⟨Z980,(R (R (R Z5069 u14 14) u56 56) u120 120),Z980,Z980⟩,⟨(R u103 Z2063 103),(R (R Z5703 u56 56) u120 120),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z3028,(R Z6582 u99 99),Z3028,Z3028⟩⟩,⟨⟨(R u76 Z175 76),Z4319,(R Z7825 u108 108),(R u76 Z175 76)⟩,⟨Z1278,Z5212,Z1278,Z1278⟩,⟨(R u109 Z2356 109),Z5958,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3244,(R Z6805 u64 64),Z3244,Z3244⟩⟩,⟨⟨Z380,Z4655,Z380,Z380⟩,⟨(R u93 Z1496 93),(R Z5360 u20 20),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2532 49),(R Z6136 u99 99),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3505,(R Z7177 u92 92),Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4806,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1818,(R (R Z5505 u56 56) u120 120),Z1818,Z1818⟩,⟨(R (R Z2781 u102 102) u120 120),Z6392,(R (R Z2781 u102 102) u120 120),(R (R Z2781 u102 102) u120 120)⟩,⟨Z3793,(R (R Z7382 u64 64) u108 108),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4175 u14 14) u56 56) u120 120),(R (R Z7731 u64 64) u92 92),(R u1 Z38 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5093 u14 14) u102 102),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2180,(R Z5740 u43 43),Z2180,Z2180⟩,⟨Z3047,Z6612,Z3047,Z3047⟩⟩,⟨⟨(R u65 Z221 65),Z4419,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1342,(R Z5249 u102 102),Z1342,Z1342⟩,⟨(R u109 Z2421 109),(R Z6002 u108 108),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R Z3312 u120 120),(R Z6856 u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4711 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1566 29),(R (R (R Z5399 u20 20) u56 56) u120 120),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),Z6196,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3591,Z7249,Z3591,Z3591⟩⟩,⟨⟨(R u80 Z806 80),Z4837,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1834,Z5550,Z1834,Z1834⟩,⟨(R u103 Z2833 103),Z6432,(R u103 Z2833 103),(R u103 Z2833 103)⟩,⟨Z3833,(R Z7531 u99 99),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4231 u43 43),(R Z7752 u108 108),(R u65 Z70 65)⟩,⟨Z1114,(R Z5145 u14 14),Z1114,Z1114⟩,⟨Z2254,(R (R Z5779 u56 56) u120 120),Z2254,Z2254⟩,⟨Z3079,Z6654,Z3079,Z3079⟩⟩,⟨⟨Z290,(R Z4531 u43 43),Z290,Z290⟩,⟨Z1386,(R (R (R Z5299 u43 43) u56 56) u120 120),Z1386,Z1386⟩,⟨(R u49 Z2492 49),Z6034,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3339,(R Z6970 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z502,(R Z4763 u14 14),Z502,Z502⟩,⟨(R u24 Z1617 24),Z5438,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R (R Z2653 u20 20) u56 56),Z6240,(R (R Z2653 u20 20) u56 56),(R (R Z2653 u20 20) u56 56)⟩,⟨Z3645,Z7285,Z3645,Z3645⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4858,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1894 u39 39),(R Z5592 u43 43),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2962,(R Z6518 u92 92),Z2962,Z2962⟩,⟨Z3878,(R Z7560 u64 64),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4268 u20 20),(R (R Z7786 u64 64) u99 99),(R u65 Z117 65)⟩,⟨Z1193,(R (R Z5181 u14 14) u43 43),Z1193,Z1193⟩,⟨(R u109 Z2319 109),(R (R Z5843 u56 56) u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3179 u64 64),Z6690,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4593 u102 102),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z5328 u20 20),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u113 Z2515 113),Z6082,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3427,(R Z7033 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z546 76),(R Z4784 u20 20),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1733,(R Z5467 u43 43),Z1733,Z1733⟩,⟨(R u49 Z2682 49),Z6352,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3732,(R Z7347 u92 92),Z3732,Z3732⟩⟩,⟨⟨Z931,Z4887,Z931,Z931⟩,⟨(R u103 Z2019 103),(R (R Z5643 u56 56) u120 120),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2988,Z6548,Z2988,Z2988⟩,⟨Z3992,(R Z7612 u108 108),Z3992,Z3992⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4003,Z7625,(R u1 Z4 1)⟩,⟨(R Z957 u20 20),Z4897,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z2027 103),Z5660,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2993,Z6560,Z2993,Z2993⟩⟩,⟨⟨Z141,(R Z4288 u20 20),(R (R Z7796 u64 64) u99 99),Z141⟩,⟨(R Z1199 u88 88),(R Z5190 u14 14),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2324 109),(R (R (R Z5853 u43 43) u56 56) u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3198,(R Z6712 u64 64),Z3198,Z3198⟩⟩,⟨⟨Z347,(R (R Z4599 u43 43) u102 102),Z347,Z347⟩,⟨(R u29 Z1472 29),(R Z5340 u20 20),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u113 Z2521 113),Z6094,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,(R (R Z7127 u64 64) u92 92),Z3467,Z3467⟩⟩,⟨⟨Z556,(R Z4792 u20 20),Z556,Z556⟩,⟨Z1754,(R Z5478 u102 102),Z1754,Z1754⟩,⟨(R u113 Z2719 113),(R Z6366 u99 99),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3756,(R Z7361 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4130 u14 14),(R Z7709 u92 92),(R u65 Z25 65)⟩,⟨Z986,(R (R Z5077 u14 14) u20 20),Z986,Z986⟩,⟨(R u109 Z2121 109),Z5716,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3033,(R Z6592 u99 99),Z3033,Z3033⟩⟩,⟨⟨(R u76 Z181 76),(R (R Z4354 u56 56) u120 120),(R Z7841 u64 64),(R u76 Z181 76)⟩,⟨(R u93 Z1293 93),(R Z5226 u102 102),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2365 109),Z5976,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3261,(R Z6839 u99 99),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z388 80),(R Z4675 u43 43),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u29 Z1502 29),(R Z5375 u20 20),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2553 113),Z6150,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,(R Z7208 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z715,(R (R Z4822 u56 56) u120 120),Z715,Z715⟩,⟨Z1823,Z5521,Z1823,Z1823⟩,⟨(R (R Z2786 u102 102) u120 120),(R Z6408 u92 92),(R (R Z2786 u102 102) u120 120),(R (R Z2786 u102 102) u120 120)⟩,⟨Z3810,(R Z7492 u99 99),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4196,(R Z7739 u99 99),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z5111 u14 14) u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2186 u108 108),Z5750,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3052,Z6624,Z3052,Z3052⟩⟩,⟨⟨Z244,(R (R Z4455 u56 56) u120 120),Z244,Z244⟩,⟨(R Z1358 u94 94),Z5265,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2456 u64 64),Z6012,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3317,(R (R Z6868 u64 64) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4720 u56 56) u120 120),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1581 93),(R Z5409 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R Z6208 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3618,(R Z7262 u99 99),Z3618,Z3618⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4844,(R u80 (R u76 Z815 76) 80),(R u80 (R u76 Z815 76) 80)⟩,⟨Z1856,(R Z5558 u102 102),Z1856,Z1856⟩,⟨(R u113 Z2921 113),(R Z6446 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3855,(R Z7539 u108 108),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4243,(R Z7767 u64 64),(R u1 Z90 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z5153 u14 14) u56 56) u120 120),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R (R Z2267 u12 12) u43 43),(R Z5800 u102 102),(R (R Z2267 u12 12) u43 43),(R (R Z2267 u12 12) u43 43)⟩,⟨(R (R Z3102 u92 92) u108 108),Z6664,(R (R Z3102 u92 92) u108 108),(R (R Z3102 u92 92) u108 108)⟩⟩,⟨⟨(R Z298 u102 102),Z4543,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1407 u92 92),(R (R Z5309 u56 56) u120 120),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2499 49),(R Z6058 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3355,Z6993,Z3355,Z3355⟩⟩,⟨⟨Z512,Z4771,Z512,Z512⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5444,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2668,(R Z6258 u99 99),Z2668,Z2668⟩,⟨Z3672,Z7314,Z3672,Z3672⟩⟩,⟨⟨(R Z905 u20 20),Z4865,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1936,Z5605,Z1936,Z1936⟩,⟨Z2973,(R (R Z6530 u64 64) u92 92),Z2973,Z2973⟩,⟨Z3883,(R (R Z7587 u64 64) u92 92),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4027 u43 43),(R Z7689 u92 92),(R u1 Z9 1)⟩,⟨Z967,Z4901,Z967,Z967⟩,⟨Z2041,(R Z5673 u102 102),Z2041,Z2041⟩,⟨Z2997,(R Z6568 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z164 u20 20),(R (R (R Z4300 u20 20) u56 56) u120 120),(R (R Z7802 u64 64) u108 108),(R Z164 u20 20)⟩,⟨(R u24 Z1215 24),(R Z5196 u20 20),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2329,(R (R Z5863 u56 56) u120 120),Z2329,Z2329⟩,⟨(R Z3207 u94 94),Z6740,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u24 Z359 24),(R (R (R Z4608 u56 56) u102 102) u120 120),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u93 Z1489 93),(R Z5345 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2525 49),Z6106,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3493,Z7146,Z3493,Z3493⟩⟩,⟨⟨(R u76 Z593 76),(R Z4797 u20 20),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1762,Z5492,Z1762,Z1762⟩,⟨Z2742,Z6378,Z2742,Z2742⟩,⟨Z3761,(R (R Z7369 u64 64) u99 99),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4140 u14 14),(R (R Z7714 u92 92) u108 108),(R u65 Z29 65)⟩,⟨Z1025,(R (R (R (R Z5084 u14 14) u20 20) u56 56) u120 120),Z1025,Z1025⟩,⟨Z2139,(R Z5723 u102 102),Z2139,Z2139⟩,⟨Z3038,(R (R Z6598 u64 64) u99 99),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z185 76),Z4384,(R Z7847 u64 64),(R u76 Z185 76)⟩,⟨Z1311,Z5233,Z1311,Z1311⟩,⟨(R u45 Z2386 45),(R Z5988 u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3294,Z6845,Z3294,Z3294⟩⟩,⟨⟨(R u80 Z397 80),(R Z4683 u43 43),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u29 Z1509 29),(R Z5380 u20 20),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),(R Z6166 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z7221,Z3572,Z3572⟩⟩,⟨⟨(R Z747 u16 16),Z4827,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1827,Z5529,Z1827,Z1827⟩,⟨(R Z2813 u39 39),(R Z6416 u99 99),(R Z2813 u39 39),(R Z2813 u39 39)⟩,⟨Z3820,(R Z7514 u92 92),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4211,Z7743,(R u65 Z63 65)⟩,⟨Z1091,(R Z5131 u14 14),Z1091,Z1091⟩,⟨(R (R Z2236 u99 99) u108 108),(R (R (R Z5757 u56 56) u102 102) u120 120),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3061,(R Z6634 u108 108),Z3061,Z3061⟩⟩,⟨⟨Z270,(R Z4492 u43 43),Z270,Z270⟩,⟨Z1368,(R (R (R Z5281 u56 56) u102 102) u120 120),Z1368,Z1368⟩,⟨(R (R Z2461 u16 16) u64 64),Z6022,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3323,(R Z6882 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z491,Z4732,Z491,Z491⟩,⟨(R u93 Z1591 93),(R Z5415 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2612 113),Z6216,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3633,(R Z7271 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4849,(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R (R Z5573 u43 43) u56 56) u120 120),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u113 Z2939 113),(R (R Z6498 u92 92) u99 99),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z3861,Z7544,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4251,(R (R Z7775 u64 64) u99 99),(R u1 Z100 1)⟩,⟨Z1148,(R (R Z5158 u14 14) u102 102),Z1148,Z1148⟩,⟨(R u45 Z2312 45),(R (R (R Z5811 u56 56) u102 102) u120 120),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6674,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z308,Z4564,Z308,Z308⟩,⟨(R Z1411 u92 92),(R Z5314 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2508 113),(R Z6066 u99 99),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,Z7010,Z3375,Z3375⟩⟩,⟨⟨(R (R Z535 u12 12) u43 43),(R Z4775 u102 102),(R (R Z535 u12 12) u43 43),(R (R Z535 u12 12) u43 43)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5454,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2675 u120 120),Z6272,(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3690,(R Z7323 u99 99),Z3690,Z3690⟩⟩,⟨⟨Z920,(R Z4871 u102 102),Z920,Z920⟩,⟨Z1946,(R Z5618 u102 102),Z1946,Z1946⟩,⟨Z2979,(R Z6535 u99 99),Z2979,Z2979⟩,⟨Z3983,(R Z7596 u64 64),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4035 u56 56) u120 120),(R (R (R Z7698 u92 92) u99 99) u108 108),(R u1 Z16 1)⟩,⟨Z971,(R Z5061 u14 14),Z971,Z971⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z5695 u43 43),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z3021,(R (R Z6576 u99 99) u108 108),Z3021,Z3021⟩⟩,⟨⟨(R u76 Z172 76),Z4314,Z7810,(R u76 Z172 76)⟩,⟨Z1254,(R (R (R Z5204 u20 20) u56 56) u120 120),Z1254,Z1254⟩,⟨(R u45 Z2334 45),(R (R Z5870 u56 56) u120 120),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3234 u64 64),(R Z6770 u99 99),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z366,(R Z4620 u102 102),Z366,Z366⟩,⟨(R u93 Z1493 93),(R (R Z5354 u20 20) u102 102),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2529 49),(R Z6128 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3500,(R Z7166 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4802,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R Z1788 u39 39),(R (R Z5499 u56 56) u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2758 u56 56),Z6386,(R Z2758 u56 56),(R Z2758 u56 56)⟩,⟨Z3765,(R Z7378 u108 108),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z35,(R Z4164 u14 14),(R Z7725 u92 92),Z35⟩,⟨(R Z1038 u88 88),(R Z5090 u14 14),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2156,Z5736,Z2156,Z2156⟩,⟨Z3044,Z6606,Z3044,Z3044⟩⟩,⟨⟨Z194,(R (R Z4407 u56 56) u120 120),Z194,Z194⟩,⟨Z1327,(R (R Z5243 u56 56) u120 120),Z1327,Z1327⟩,⟨(R u109 Z2411 109),(R Z5996 u99 99),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3302,(R Z6850 u99 99),Z3302,Z3302⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4695 u56 56) u120 120),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u29 Z1556 29),(R (R (R (R Z5386 u20 20) u56 56) u102 102) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2577 49),Z6184,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3582,(R Z7242 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z776,(R (R Z4834 u56 56) u120 120),Z776,Z776⟩,⟨Z1831,Z5539,Z1831,Z1831⟩,⟨(R u103 Z2830 103),Z6426,(R u103 Z2830 103),(R u103 Z2830 103)⟩,⟨Z3824,Z7523,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4227,(R Z7749 u108 108),(R u65 Z67 65)⟩,⟨(R u24 Z1107 24),(R Z5138 u14 14),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R Z2240 u99 99) u108 108),Z5772,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3068,(R Z6644 u108 108),Z3068,Z3068⟩⟩,⟨⟨Z284,Z4511,Z284,Z284⟩,⟨Z1380,Z5295,Z1380,Z1380⟩,⟨(R Z2482 u108 108),(R Z6027 u64 64),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3328,Z6951,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z498 76),(R Z4757 u14 14),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R u93 Z1595 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2650 u20 20) u56 56),(R Z6230 u64 64),(R (R Z2650 u20 20) u56 56),(R (R Z2650 u20 20) u56 56)⟩,⟨Z3641,(R Z7275 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4855 u56 56) u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5585,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨Z2953,(R Z6512 u92 92),Z2953,Z2953⟩,⟨Z3874,(R (R Z7551 u64 64) u108 108),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4256 u20 20),(R (R Z7780 u99 99) u108 108),(R u1 Z104 1)⟩,⟨(R u24 Z1158 24),(R Z5175 u14 14),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2316 109),(R Z5816 u102 102),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6682,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z332,Z4580,Z332,Z332⟩,⟨Z1426,(R (R (R Z5323 u20 20) u56 56) u120 120),Z1426,Z1426⟩,⟨(R u113 Z2512 113),(R Z6076 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3417,(R Z7017 u108 108),Z3417,Z3417⟩⟩,⟨⟨(R u76 Z542 76),Z4781,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1725,Z5463,Z1725,Z1725⟩,⟨(R Z2679 u120 120),Z6288,(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3726,(R Z7331 u64 64),Z3726,Z3726⟩⟩,⟨⟨Z924,Z4884,Z924,Z924⟩,⟨(R u103 Z2011 103),Z5635,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2985,(R Z6542 u108 108),Z2985,Z2985⟩,⟨(R Z3988 u20 20),(R Z7605 u108 108),(R Z3988 u20 20),(R Z3988 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4122 u14 14),(R (R (R Z7704 u64 64) u92 92) u99 99),(R u65 Z21 65)⟩,⟨Z981,(R Z5070 u14 14),Z981,Z981⟩,⟨(R u103 Z2065 103),(R (R Z5704 u56 56) u120 120),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3029,(R Z6584 u99 99),Z3029,Z3029⟩⟩,⟨⟨(R u76 Z176 76),Z4322,(R (R Z7826 u64 64) u108 108),(R u76 Z176 76)⟩,⟨(R u93 Z1281 93),(R Z5213 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2358 109),Z5962,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3245,(R Z6809 u99 99),Z3245,Z3245⟩⟩,⟨⟨(R u80 Z381 80),(R (R Z4660 u56 56) u120 120),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1497 93),(R Z5362 u20 20),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2549 113),Z6138,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3506,(R Z7181 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4809 u56 56) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1819,Z5507,Z1819,Z1819⟩,⟨(R Z2782 u120 120),Z6394,(R Z2782 u120 120),(R Z2782 u120 120)⟩,⟨Z3794,Z7385,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4176 u14 14) u56 56) u120 120),(R Z7733 u99 99),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5098 u14 14) u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2182,(R (R Z5743 u56 56) u120 120),Z2182,Z2182⟩,⟨Z3048,Z6614,Z3048,Z3048⟩⟩,⟨⟨(R u65 Z226 65),Z4428,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1353,(R (R Z5254 u56 56) u120 120),Z1353,Z1353⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6004 u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3313,Z6857,Z3313,Z3313⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4712 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1567 29),(R Z5401 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),(R Z6198 u99 99),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3613,(R Z7250 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),Z4838,(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨Z1835,(R Z5552 u102 102),Z1835,Z1835⟩,⟨(R Z2835 u120 120),Z6434,(R Z2835 u120 120),(R Z2835 u120 120)⟩,⟨Z3843,(R (R Z7532 u99 99) u108 108),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4232 u43 43),(R (R Z7753 u64 64) u108 108),(R u65 Z71 65)⟩,⟨Z1127,(R Z5146 u14 14),Z1127,Z1127⟩,⟨Z2259,(R (R Z5783 u56 56) u120 120),Z2259,Z2259⟩,⟨Z3080,Z6656,Z3080,Z3080⟩⟩,⟨⟨Z294,Z4535,Z294,Z294⟩,⟨Z1401,(R Z5302 u43 43),Z1401,Z1401⟩,⟨(R u49 Z2493 49),Z6038,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3341,(R Z6982 u92 92),Z3341,Z3341⟩⟩,⟨⟨Z503,(R (R (R Z4764 u14 14) u56 56) u120 120),Z503,Z503⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5439 u56 56) u120 120),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2654 u20 20) u56 56),Z6242,(R (R Z2654 u20 20) u56 56),(R (R Z2654 u20 20) u56 56)⟩,⟨Z3647,(R Z7286 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4859 u102 102),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5594 u56 56) u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2964,(R Z6520 u92 92),Z2964,Z2964⟩,⟨Z3879,(R (R Z7579 u92 92) u99 99),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4274 u20 20),(R Z7789 u99 99),(R u65 Z125 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5183 u14 14) u56 56) u120 120),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2320 109),(R (R Z5847 u56 56) u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3180 u64 64),Z6694,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4594 u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R (R Z1439 u12 12) u20 20),(R Z5330 u20 20),(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u113 Z2516 113),Z6084,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3430,Z7087,Z3430,Z3430⟩⟩,⟨⟨(R u76 Z547 76),(R Z4785 u20 20),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨Z1734,(R (R Z5469 u56 56) u120 120),Z1734,Z1734⟩,⟨(R u49 Z2687 49),(R Z6358 u92 92),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3733,(R Z7350 u92 92),Z3733,Z3733⟩⟩,⟨⟨Z932,Z4888,Z932,Z932⟩,⟨(R u103 Z2023 103),(R (R Z5649 u56 56) u120 120),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2989,Z6550,Z2989,Z2989⟩,⟨Z3994,(R Z7613 u108 108),Z3994,Z3994⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4009,(R Z7626 u64 64),(R u1 Z5 1)⟩,⟨(R Z958 u20 20),(R (R Z4898 u56 56) u120 120),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 (R Z2028 u99 99) 103),Z5661,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨Z2994,Z6562,Z2994,Z2994⟩⟩,⟨⟨Z154,(R (R Z4292 u20 20) u43 43),(R Z7797 u108 108),Z154⟩,⟨(R u24 Z1203 24),(R Z5192 u14 14),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2325 109),(R (R (R Z5857 u43 43) u56 56) u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3201,Z6713,Z3201,Z3201⟩⟩,⟨⟨Z353,(R Z4603 u102 102),Z353,Z353⟩,⟨(R u29 Z1475 29),(R Z5341 u20 20),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2522,(R Z6098 u64 64),Z2522,Z2522⟩,⟨Z3488,Z7129,Z3488,Z3488⟩⟩,⟨⟨Z557,(R (R Z4793 u20 20) u43 43),Z557,Z557⟩,⟨(R Z1759 u102 102),(R Z5488 u43 43),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2720 113),(R Z6368 u99 99),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3758,(R (R Z7363 u99 99) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4132 u14 14),(R (R Z7711 u64 64) u92 92),(R u65 Z26 65)⟩,⟨Z988,(R (R Z5078 u14 14) u20 20),Z988,Z988⟩,⟨(R u109 Z2122 109),(R Z5718 u102 102),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3034,(R Z6594 u99 99),Z3034,Z3034⟩⟩,⟨⟨(R u76 Z182 76),(R (R Z4356 u56 56) u120 120),Z7844,(R u76 Z182 76)⟩,⟨(R u93 Z1299 93),Z5228,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2381 u102 102),Z5978,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3263,Z6840,Z3263,Z3263⟩⟩,⟨⟨(R u80 Z390 80),(R Z4676 u43 43),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1504 29),(R (R Z5376 u20 20) u43 43),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2554 113),Z6154,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3550,Z7209,Z3550,Z3550⟩⟩,⟨⟨(R Z722 u94 94),Z4823,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1824,Z5525,Z1824,Z1824⟩,⟨Z2787,Z6410,Z2787,Z2787⟩,⟨Z3811,Z7493,Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4203,(R (R Z7740 u64 64) u99 99),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R (R Z5118 u14 14) u102 102),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2187,Z5751,Z2187,Z2187⟩,⟨Z3055,(R Z6628 u64 64),Z3055,Z3055⟩⟩,⟨⟨Z247,(R (R Z4456 u56 56) u120 120),Z247,Z247⟩,⟨(R (R Z1359 u92 92) u94 94),Z5267,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6014,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3318,(R Z6873 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z486 76),Z4723,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u93 Z1582 93),(R (R (R Z5412 u20 20) u56 56) u120 120),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2602 113),Z6210,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3619,(R (R Z7264 u64 64) u99 99),Z3619,Z3619⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R Z4845 u56 56) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨Z1857,(R Z5566 u43 43),Z1857,Z1857⟩,⟨(R u113 Z2927 113),(R Z6448 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3856,Z7540,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4244,(R (R Z7769 u99 99) u108 108),(R u1 Z91 1)⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z5154 u14 14),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R u45 Z2297 45),(R Z5801 u102 102),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R (R Z3103 u92 92) u108 108),Z6666,(R (R Z3103 u92 92) u108 108),(R (R Z3103 u92 92) u108 108)⟩⟩,⟨⟨(R Z299 u102 102),Z4547,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R Z1408 u92 92),Z5310,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2505 49),(R Z6060 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3357,(R Z6994 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z524,Z4772,Z524,Z524⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5447,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,(R Z6260 u99 99),Z2669,Z2669⟩,⟨Z3675,Z7317,Z3675,Z3675⟩⟩,⟨⟨(R Z906 u20 20),Z4866,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨Z2975,(R (R Z6532 u64 64) u92 92),Z2975,Z2975⟩,⟨Z3885,(R Z7588 u99 99),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4028 u43 43),(R (R Z7690 u92 92) u108 108),(R u1 Z11 1)⟩,⟨Z968,Z4902,Z968,Z968⟩,⟨Z2043,(R (R (R Z5676 u56 56) u102 102) u120 120),Z2043,Z2043⟩,⟨Z2998,(R Z6570 u99 99),Z2998,Z2998⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R Z4310 u20 20),Z7803,(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 (R Z1222 u20 20) 24),(R Z5197 u20 20),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u45 Z2330 45),(R (R Z5864 u56 56) u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3208 u94 94),(R Z6747 u64 64),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z360,(R Z4611 u102 102),Z360,Z360⟩,⟨(R u93 Z1490 93),(R (R (R Z5348 u20 20) u56 56) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2526 49),Z6114,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R Z7151 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4798 u20 20),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R Z1763 u102 102),Z5493,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2751,Z6380,Z2751,Z2751⟩,⟨Z3762,(R Z7370 u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4144 u14 14),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u65 Z30 65)⟩,⟨Z1031,(R (R Z5085 u14 14) u20 20),Z1031,Z1031⟩,⟨Z2150,(R Z5732 u43 43),Z2150,Z2150⟩,⟨Z3041,(R (R Z6600 u64 64) u99 99),Z3041,Z3041⟩⟩,⟨⟨Z186,(R Z4388 u102 102),(R Z7848 u64 64),Z186⟩,⟨Z1321,Z5234,Z1321,Z1321⟩,⟨(R u45 Z2398 45),Z5990,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3296,(R Z6847 u64 64),Z3296,Z3296⟩⟩,⟨⟨(R Z402 u88 88),(R Z4684 u43 43),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1553,(R (R Z5383 u20 20) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2558 113),Z6172,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3574,(R (R Z7239 u92 92) u99 99),Z3574,Z3574⟩⟩,⟨⟨(R Z748 u16 16),Z4828,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1828,Z5532,Z1828,Z1828⟩,⟨(R u103 Z2827 103),Z6418,(R u103 Z2827 103),(R u103 Z2827 103)⟩,⟨Z3821,(R Z7516 u92 92),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4216,Z7745,(R u65 Z64 65)⟩,⟨Z1095,(R (R Z5132 u14 14) u43 43),Z1095,Z1095⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5758 u102 102),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3062,(R Z6636 u108 108),Z3062,Z3062⟩⟩,⟨⟨Z275,(R (R Z4498 u56 56) u120 120),Z275,Z275⟩,⟨Z1369,(R Z5282 u102 102),Z1369,Z1369⟩,⟨(R u80 Z2470 80),Z6024,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3324,Z6893,Z3324,Z3324⟩⟩,⟨⟨Z495,(R (R Z4752 u14 14) u20 20),Z495,Z495⟩,⟨(R u93 Z1592 93),(R Z5416 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2614 113),Z6218,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,(R Z7272 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u80 Z827 80),(R Z4850 u102 102),(R u80 Z827 80),(R u80 Z827 80)⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5577 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2942,(R (R Z6500 u92 92) u99 99),Z2942,Z2942⟩,⟨Z3866,(R Z7545 u64 64),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4252,(R (R Z7776 u99 99) u108 108),(R u1 Z101 1)⟩,⟨(R u24 Z1151 24),(R (R (R (R Z5161 u14 14) u56 56) u102 102) u120 120),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u109 Z2313 109),(R (R (R Z5812 u56 56) u102 102) u120 120),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6676,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z323 u39 39),(R Z4568 u43 43),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1414,(R Z5317 u20 20),Z1414,Z1414⟩,⟨(R u113 Z2509 113),(R Z6068 u99 99),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,Z7011,Z3382,Z3382⟩⟩,⟨⟨(R (R Z536 u12 12) u43 43),Z4777,(R (R Z536 u12 12) u43 43),(R (R Z536 u12 12) u43 43)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5457,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2676 u120 120),Z6274,(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3691,(R Z7325 u108 108),Z3691,Z3691⟩⟩,⟨⟨Z921,(R (R (R Z4872 u56 56) u102 102) u120 120),Z921,Z921⟩,⟨Z1948,(R (R (R Z5621 u56 56) u102 102) u120 120),Z1948,Z1948⟩,⟨Z2982,(R Z6536 u99 99),Z2982,Z2982⟩,⟨(R Z3985 u20 20),(R (R Z7598 u99 99) u108 108),(R Z3985 u20 20),(R Z3985 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4036 u56 56) u120 120),(R (R Z7699 u92 92) u99 99),(R u1 Z18 1)⟩,⟨Z972,(R Z5063 u14 14),Z972,Z972⟩,⟨(R (R Z2054 u39 39) u56 56),(R (R Z5698 u56 56) u120 120),(R (R Z2054 u39 39) u56 56),(R (R Z2054 u39 39) u56 56)⟩,⟨(R Z3023 u43 43),(R Z6578 u99 99),(R Z3023 u43 43),(R Z3023 u43 43)⟩⟩,⟨⟨Z173,Z4316,(R Z7816 u64 64),Z173⟩,⟨(R u29 Z1255 29),(R Z5205 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2335 45),Z5954,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3235 u64 64),(R Z6778 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4651 u43 43),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u93 Z1494 93),(R (R Z5357 u20 20) u43 43),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2530 49),Z6130,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3501,Z7174,Z3501,Z3501⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4803,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R Z1789 u43 43),(R (R Z5503 u56 56) u120 120),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2769,Z6388,Z2769,Z2769⟩,⟨Z3767,(R Z7379 u108 108),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4168 u14 14) u43 43),(R (R Z7726 u64 64) u92 92),(R u1 Z36 1)⟩,⟨(R Z1039 u92 92),(R Z5091 u14 14),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2159,Z5737,Z2159,Z2159⟩,⟨Z3045,Z6608,Z3045,Z3045⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4408 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1329,Z5244,Z1329,Z1329⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5998,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3303,(R Z6853 u99 99),Z3303,Z3303⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4696 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1557 29),(R (R Z5388 u20 20) u102 102),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2578 49),(R Z6192 u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3585,(R Z7245 u92 92),Z3585,Z3585⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4835,(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨Z1832,Z5544,Z1832,Z1832⟩,⟨Z2831,Z6428,Z2831,Z2831⟩,⟨Z3825,(R Z7524 u108 108),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4228,(R Z7750 u108 108),(R u65 Z68 65)⟩,⟨(R u24 Z1108 24),(R Z5141 u14 14),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z2241 u99 99),(R Z5776 u43 43),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3072,(R Z6648 u108 108),Z3072,Z3072⟩⟩,⟨⟨Z285,Z4527,Z285,Z285⟩,⟨Z1382,Z5296,Z1382,Z1382⟩,⟨(R u49 Z2490 49),(R Z6028 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3331,(R Z6952 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z499 76),(R Z4758 u14 14),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1604,Z5433,Z1604,Z1604⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6232 u64 64),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3642,(R (R Z7277 u64 64) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4856,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1870 u108 108),Z5586,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2958,(R Z6514 u92 92),Z2958,Z2958⟩,⟨Z3875,Z7554,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4258 u20 20),(R (R (R Z7781 u64 64) u99 99) u108 108),(R u65 Z115 65)⟩,⟨Z1186,(R Z5176 u14 14),Z1186,Z1186⟩,⟨(R u109 Z2317 109),(R (R (R Z5839 u43 43) u56 56) u120 120),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6684,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u103 Z333 103),Z4583,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z5324 u20 20),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨(R u113 Z2513 113),Z6078,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3422,(R (R Z7021 u64 64) u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z544 76),Z4782,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1729,(R Z5464 u102 102),Z1729,Z1729⟩,⟨(R Z2680 u120 120),(R Z6292 u64 64),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3729,(R (R Z7344 u92 92) u99 99),Z3729,Z3729⟩⟩,⟨⟨Z926,(R (R Z4885 u56 56) u120 120),Z926,Z926⟩,⟨(R u103 Z2012 103),Z5636,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2986,(R Z6544 u108 108),Z2986,Z2986⟩,⟨Z3990,Z7606,Z3990,Z3990⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4124 u14 14),(R (R Z7705 u92 92) u108 108),(R u65 Z22 65)⟩,⟨Z983,(R (R Z5073 u14 14) u20 20),Z983,Z983⟩,⟨(R (R Z2082 u102 102) u120 120),Z5710,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3030,(R Z6586 u99 99),Z3030,Z3030⟩⟩,⟨⟨(R u76 Z178 76),Z4332,(R (R Z7829 u64 64) u108 108),(R u76 Z178 76)⟩,⟨(R u93 Z1286 93),(R (R Z5218 u56 56) u120 120),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2359 109),Z5964,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3255,(R (R Z6830 u92 92) u99 99),Z3255,Z3255⟩⟩,⟨⟨Z383,Z4667,Z383,Z383⟩,⟨(R u93 Z1498 93),(R (R (R Z5369 u20 20) u56 56) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2550 113),(R Z6142 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3517,Z7185,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z708 80),Z4810,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1820,Z5508,Z1820,Z1820⟩,⟨(R (R Z2783 u102 102) u120 120),Z6396,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩,⟨Z3797,Z7390,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4180 u14 14),(R (R Z7734 u99 99) u108 108),(R u1 Z40 1)⟩,⟨Z1065,(R Z5100 u14 14),Z1065,Z1065⟩,⟨(R Z2183 u108 108),(R (R Z5747 u56 56) u120 120),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3049,Z6616,Z3049,Z3049⟩⟩,⟨⟨(R u65 Z227 65),Z4430,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1354 u92 92) u94 94),Z5255,(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6006,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R Z3314 u120 120),Z6860,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z455,(R (R Z4715 u56 56) u120 120),Z455,Z455⟩,⟨(R u29 Z1568 29),(R (R (R (R Z5404 u20 20) u43 43) u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),(R Z6200 u99 99),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3614,(R Z7256 u64 64),Z3614,Z3614⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4839,(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1836,(R (R (R Z5555 u56 56) u102 102) u120 120),Z1836,Z1836⟩,⟨Z2893,Z6440,Z2893,Z2893⟩,⟨Z3847,(R Z7533 u99 99),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4238 u56 56) u120 120),(R Z7758 u64 64),Z87⟩,⟨Z1128,(R Z5147 u14 14),Z1128,Z1128⟩,⟨(R (R Z2264 u12 12) u43 43),Z5786,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3083,Z6658,Z3083,Z3083⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4538 u56 56) u120 120),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1402,(R (R Z5303 u56 56) u120 120),Z1402,Z1402⟩,⟨(R u49 Z2494 49),Z6046,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3351,(R Z6984 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z504,(R Z4765 u14 14),Z504,Z504⟩,⟨(R u80 Z1642 80),Z5440,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2662,Z6244,Z2662,Z2662⟩,⟨Z3649,(R Z7291 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4861,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5596,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2965,(R Z6522 u92 92),Z2965,Z2965⟩,⟨Z3880,(R (R Z7581 u92 92) u108 108),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4276 u20 20),(R (R Z7790 u64 64) u99 99),(R u65 Z126 65)⟩,⟨(R Z1196 u88 88),(R (R (R Z5187 u14 14) u56 56) u120 120),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2321 109),(R (R Z5848 u56 56) u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3181 u64 64),Z6696,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4595 u102 102),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1468 29),(R (R (R Z5336 u20 20) u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2517 113),Z6086,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3460,(R Z7094 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u76 Z548 76),(R Z4787 u20 20),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1735,Z5470,Z1735,Z1735⟩,⟨(R u113 Z2708 113),(R Z6360 u92 92),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3735,(R (R Z7352 u64 64) u92 92),Z3735,Z3735⟩⟩,⟨⟨Z933,(R (R (R Z4890 u43 43) u56 56) u120 120),Z933,Z933⟩,⟨(R u103 (R Z2024 u99 99) 103),Z5651,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨Z2990,Z6552,Z2990,Z2990⟩,⟨Z3996,(R (R Z7617 u64 64) u108 108),Z3996,Z3996⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4016 u102 102),(R Z7631 u64 64),(R u1 Z7 1)⟩,⟨(R Z959 u20 20),(R (R Z4899 u56 56) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 (R Z2029 u99 99) 103),Z5662,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨Z2995,Z6564,Z2995,Z2995⟩⟩,⟨⟨(R (R Z162 u12 12) u20 20),(R Z4296 u20 20),(R Z7798 u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨(R u24 Z1204 24),(R Z5193 u20 20),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2326 109),(R (R (R Z5858 u43 43) u56 56) u120 120),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3205,Z6723,Z3205,Z3205⟩⟩,⟨⟨Z354,(R (R (R Z4606 u56 56) u102 102) u120 120),Z354,Z354⟩,⟨(R u29 Z1476 29),(R Z5342 u20 20),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2523 49),(R Z6100 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,(R (R Z7144 u64 64) u99 99),Z3489,Z3489⟩⟩,⟨⟨Z564,(R (R (R Z4795 u20 20) u56 56) u120 120),Z564,Z564⟩,⟨(R Z1760 u102 102),(R (R Z5490 u56 56) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2731,(R Z6374 u108 108),Z2731,Z2731⟩,⟨Z3759,(R Z7364 u99 99),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4134 u14 14),(R (R Z7712 u92 92) u108 108),(R u65 Z27 65)⟩,⟨Z1018,(R (R Z5081 u14 14) u20 20),Z1018,Z1018⟩,⟨Z2133,(R (R (R Z5721 u56 56) u102 102) u120 120),Z2133,Z2133⟩,⟨Z3035,(R Z6596 u99 99),Z3035,Z3035⟩⟩,⟨⟨Z183,Z4366,(R Z7845 u64 64),Z183⟩,⟨Z1304,(R (R Z5231 u56 56) u120 120),Z1304,Z1304⟩,⟨Z2382,Z5980,Z2382,Z2382⟩,⟨Z3291,(R Z6841 u108 108),Z3291,Z3291⟩⟩,⟨⟨Z392,(R (R (R Z4679 u43 43) u56 56) u120 120),Z392,Z392⟩,⟨(R u29 Z1505 29),(R (R (R Z5378 u20 20) u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),Z6156,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3555,(R Z7218 u99 99),Z3555,Z3555⟩⟩,⟨⟨Z724,Z4824,Z724,Z724⟩,⟨Z1825,(R Z5526 u43 43),Z1825,Z1825⟩,⟨Z2805,Z6412,Z2805,Z2805⟩,⟨Z3813,(R Z7500 u64 64),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4204,(R Z7741 u108 108),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z5123 u14 14) u56 56) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2188 u108 108),Z5752,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3056,(R Z6630 u108 108),Z3056,Z3056⟩⟩,⟨⟨Z263,Z4474,Z263,Z263⟩,⟨Z1360,(R Z5271 u43 43),Z1360,Z1360⟩,⟨(R (R Z2459 u16 16) u64 64),Z6018,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3319,Z6876,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z488 76),Z4728,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1583 93),(R (R (R Z5413 u20 20) u56 56) u120 120),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2603 113),Z6212,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3620,(R Z7265 u108 108),Z3620,Z3620⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4846,(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1860,(R (R Z5568 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2928 113),(R Z6494 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z3857,Z7542,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4247,(R Z7770 u99 99),(R u1 Z92 1)⟩,⟨(R Z1146 u94 94),(R Z5155 u14 14),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u45 Z2299 45),(R (R (R (R Z5803 u43 43) u56 56) u102 102) u120 120),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3104 u92 92) u108 108),Z6668,(R (R Z3104 u92 92) u108 108),(R (R Z3104 u92 92) u108 108)⟩⟩,⟨⟨Z300,Z4548,Z300,Z300⟩,⟨(R Z1409 u92 92),Z5311,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u113 Z2506 113),Z6062,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3359,(R (R Z7008 u64 64) u99 99),Z3359,Z3359⟩⟩,⟨⟨(R Z533 u12 12),Z4773,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5450 u56 56) u120 120),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2670,(R Z6268 u108 108),Z2670,Z2670⟩,⟨Z3679,(R Z7319 u64 64),Z3679,Z3679⟩⟩,⟨⟨(R Z907 u20 20),Z4867,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1940,(R Z5611 u43 43),Z1940,Z1940⟩,⟨Z2976,(R Z6533 u99 99),Z2976,Z2976⟩,⟨Z3886,Z7589,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4031,(R Z7692 u92 92),(R u1 Z12 1)⟩,⟨Z969,Z4903,Z969,Z969⟩,⟨Z2045,(R (R Z5689 u56 56) u120 120),Z2045,Z2045⟩,⟨Z2999,(R Z6572 u99 99),Z2999,Z2999⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R Z4311 u20 20),Z7805,(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R Z5199 u20 20) u102 102),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R u45 Z2331 45),(R (R Z5865 u56 56) u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3209 u94 94),(R Z6763 u64 64),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4616 u102 102),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u93 Z1491 93),(R Z5349 u20 20),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2527 49),Z6118,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3496,(R (R Z7157 u64 64) u108 108),Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4799,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R (R Z1786 u39 39) u43 43),(R (R (R Z5495 u43 43) u56 56) u120 120),(R (R Z1786 u39 39) u43 43),(R (R Z1786 u39 39) u43 43)⟩,⟨Z2754,Z6382,Z2754,Z2754⟩,⟨Z3763,(R Z7376 u64 64),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4152 u14 14),(R Z7720 u92 92),(R u65 Z32 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5086 u14 14) u20 20),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2151,(R (R Z5734 u56 56) u120 120),Z2151,Z2151⟩,⟨Z3042,(R Z6602 u108 108),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z187 76),Z4396,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1322,Z5235,Z1322,Z1322⟩,⟨(R u109 Z2409 109),Z5992,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3297,(R Z6848 u99 99),Z3297,Z3297⟩⟩,⟨⟨Z406,(R Z4687 u43 43),Z406,Z406⟩,⟨(R u29 Z1554 29),(R (R (R Z5384 u20 20) u43 43) u102 102),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2575,Z6178,Z2575,Z2575⟩,⟨Z3575,(R Z7240 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u80 Z755 80),Z4831,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1829,Z5535,Z1829,Z1829⟩,⟨Z2828,Z6420,Z2828,Z2828⟩,⟨Z3822,(R (R Z7521 u64 64) u92 92),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4219 u102 102),(R Z7747 u64 64),(R u65 Z65 65)⟩,⟨(R u24 Z1099 24),(R (R (R Z5134 u14 14) u56 56) u120 120),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z2238 u108 108),(R Z5768 u43 43),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3066,(R Z6638 u108 108),Z3066,Z3066⟩⟩,⟨⟨Z276,(R (R Z4500 u56 56) u120 120),Z276,Z276⟩,⟨Z1370,(R Z5283 u102 102),Z1370,Z1370⟩,⟨(R u80 Z2476 80),(R Z6025 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3325,(R Z6900 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u76 Z496 76),(R Z4753 u14 14),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u93 Z1593 93),Z5418,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),Z6224,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3637,(R Z7273 u108 108),Z3637,Z3637⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4852,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1867 u99 99),(R (R Z5581 u56 56) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2946,(R Z6504 u92 92),Z2946,Z2946⟩,⟨Z3868,(R Z7546 u108 108),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4254 u20 20),(R (R Z7778 u99 99) u108 108),(R u1 Z102 1)⟩,⟨(R u24 Z1154 24),(R (R Z5163 u14 14) u102 102),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u109 Z2314 109),(R (R (R Z5813 u56 56) u102 102) u120 120),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6678,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z329,Z4572,Z329,Z329⟩,⟨Z1417,(R (R Z5318 u20 20) u102 102),Z1417,Z1417⟩,⟨(R u113 Z2510 113),Z6070,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,Z7013,Z3385,Z3385⟩⟩,⟨⟨(R (R Z537 u12 12) u43 43),Z4779,(R (R Z537 u12 12) u43 43),(R (R Z537 u12 12) u43 43)⟩,⟨Z1712,(R (R Z5460 u56 56) u120 120),Z1712,Z1712⟩,⟨(R Z2677 u120 120),Z6280,(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3707,Z7326,Z3707,Z3707⟩⟩,⟨⟨Z922,(R Z4874 u102 102),Z922,Z922⟩,⟨(R u103 Z2006 103),(R Z5622 u102 102),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2983,Z6538,Z2983,Z2983⟩,⟨(R Z3986 u20 20),(R Z7599 u99 99),(R Z3986 u20 20),(R Z3986 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4046,(R (R Z7700 u92 92) u99 99),(R u65 Z19 65)⟩,⟨Z979,(R (R Z5064 u14 14) u102 102),Z979,Z979⟩,⟨(R u103 Z2061 103),(R (R Z5702 u56 56) u120 120),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3026,(R Z6580 u99 99),Z3026,Z3026⟩⟩,⟨⟨Z174,Z4318,(R (R Z7822 u64 64) u108 108),Z174⟩,⟨(R u29 Z1266 29),(R Z5207 u20 20),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2337 45),Z5956,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3242,Z6798,Z3242,Z3242⟩⟩,⟨⟨(R u24 Z372 24),(R Z4652 u43 43),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u93 Z1495 93),(R (R (R Z5359 u20 20) u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2531 49),(R Z6134 u99 99),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3503,Z7175,Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4804 u102 102),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1791 u39 39) u43 43),(R (R Z5504 u56 56) u120 120),(R (R Z1791 u39 39) u43 43),(R (R Z1791 u39 39) u43 43)⟩,⟨Z2778,Z6390,Z2778,Z2778⟩,⟨Z3769,(R Z7380 u108 108),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4174 u14 14) u56 56) u120 120),(R (R Z7729 u64 64) u92 92),(R u1 Z37 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5092 u14 14),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2171,(R (R (R Z5739 u43 43) u56 56) u120 120),Z2171,Z2171⟩,⟨Z3046,Z6610,Z3046,Z3046⟩⟩,⟨⟨(R u1 Z207 1),Z4418,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1341,Z5245,Z1341,Z1341⟩,⟨(R u109 Z2420 109),Z6000,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R Z3311 u120 120),(R (R Z6855 u64 64) u99 99),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4707,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1565 29),(R (R Z5397 u20 20) u43 43),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2579 49),Z6194,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3589,(R (R Z7247 u64 64) u92 92),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z805 80),Z4836,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1833,(R Z5545 u43 43),Z1833,Z1833⟩,⟨(R u103 Z2832 103),Z6430,(R u103 Z2832 103),(R u103 Z2832 103)⟩,⟨Z3830,(R Z7530 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4229 u43 43),(R Z7751 u108 108),(R u65 Z69 65)⟩,⟨(R u24 Z1111 24),(R (R (R Z5144 u14 14) u56 56) u120 120),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2253,(R Z5777 u43 43),Z2253,Z2253⟩,⟨(R Z3075 u64 64),(R (R Z6652 u64 64) u108 108),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z287,Z4528,Z287,Z287⟩,⟨Z1383,Z5297,Z1383,Z1383⟩,⟨(R u49 Z2491 49),Z6030,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3333,(R Z6958 u64 64),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z501 76),(R Z4761 u14 14),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1606,Z5436,Z1606,Z1606⟩,⟨(R Z2652 u20 20),Z6238,(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨Z3644,Z7280,Z3644,Z3644⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4857,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1871,Z5591,Z1871,Z1871⟩,⟨Z2959,(R Z6516 u92 92),Z2959,Z2959⟩,⟨Z3877,Z7559,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4264 u20 20),(R Z7784 u99 99),(R u65 Z116 65)⟩,⟨Z1190,(R (R (R (R Z5179 u14 14) u43 43) u56 56) u120 120),Z1190,Z1190⟩,⟨(R u109 Z2318 109),(R Z5840 u43 43),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3158,(R Z6688 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u103 Z336 103),Z4588,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z5325 u20 20),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u113 Z2514 113),Z6080,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3424,Z7029,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z545 76),Z4783,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1730,Z5466,Z1730,Z1730⟩,⟨Z2681,Z6350,Z2681,Z2681⟩,⟨Z3730,(R (R Z7346 u92 92) u108 108),Z3730,Z3730⟩⟩,⟨⟨Z927,Z4886,Z927,Z927⟩,⟨(R u103 Z2013 103),(R (R (R Z5639 u43 43) u56 56) u120 120),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2987,Z6546,Z2987,Z2987⟩,⟨Z3991,(R Z7611 u64 64),Z3991,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4126 u14 14) u20 20),(R Z7706 u92 92),(R u65 Z23 65)⟩,⟨Z984,(R (R Z5074 u14 14) u20 20),Z984,Z984⟩,⟨Z2083,(R (R Z5713 u56 56) u120 120),Z2083,Z2083⟩,⟨Z3031,(R Z6588 u99 99),Z3031,Z3031⟩⟩,⟨⟨Z179,(R Z4334 u102 102),(R (R Z7831 u64 64) u108 108),Z179⟩,⟨(R u93 Z1287 93),Z5219,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2361 109),Z5966,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3258,(R Z6831 u92 92),Z3258,Z3258⟩⟩,⟨⟨(R u80 Z384 80),Z4668,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R (R u93 Z1499 93) u94 94),(R Z5370 u20 20),(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨(R u113 Z2551 113),Z6146,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3545,(R Z7206 u99 99),Z3545,Z3545⟩⟩,⟨⟨(R u80 Z710 80),Z4813,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1821,Z5514,Z1821,Z1821⟩,⟨(R (R Z2784 u102 102) u120 120),(R Z6398 u64 64),(R (R Z2784 u102 102) u120 120),(R (R Z2784 u102 102) u120 120)⟩,⟨Z3799,(R Z7391 u64 64),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4184 u14 14),(R Z7735 u99 99),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z5101 u14 14),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2184 u108 108),(R (R Z5748 u56 56) u120 120),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3050,Z6618,Z3050,Z3050⟩⟩,⟨⟨(R u65 Z232 65),Z4432,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1355 u92 92) u94 94),Z5261,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2424 109),Z6008,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3315 u120 120),(R Z6862 u64 64),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨Z459,(R (R Z4718 u56 56) u120 120),Z459,Z459⟩,⟨(R u29 Z1569 29),(R (R Z5405 u20 20) u43 43),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2589 49),(R Z6206 u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3615,(R (R Z7258 u99 99) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4842,(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1837,(R Z5556 u102 102),Z1837,Z1837⟩,⟨(R u49 Z2895 49),Z6442,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3852,(R Z7536 u99 99),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4239 u56 56) u120 120),Z7761,Z88⟩,⟨Z1140,(R (R Z5148 u14 14) u102 102),Z1140,Z1140⟩,⟨(R (R Z2265 u12 12) u43 43),(R (R (R Z5798 u56 56) u102 102) u120 120),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,⟨Z3089,Z6660,Z3089,Z3089⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4539 u56 56) u120 120),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1404,(R (R Z5307 u56 56) u120 120),Z1404,Z1404⟩,⟨(R u49 Z2496 49),Z6048,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,(R Z6987 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z505,(R Z4766 u14 14),Z505,Z505⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),Z5442,(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,⟨Z2663,(R Z6252 u92 92),Z2663,Z2663⟩,⟨Z3651,Z7312,Z3651,Z3651⟩⟩,⟨⟨Z883,(R Z4862 u43 43),Z883,Z883⟩,⟨(R u109 Z1917 109),Z5601,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2968,(R Z6524 u92 92),Z2968,Z2968⟩,⟨Z3881,(R Z7582 u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4280 u20 20) u102 102),(R (R Z7793 u64 64) u99 99),(R u65 Z128 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5188 u14 14) u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2322 109),Z5850,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),Z6704,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R Z4596 u102 102),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 Z1469 29),(R Z5337 u20 20),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u113 Z2518 113),Z6090,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3462,(R Z7106 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z551,(R Z4788 u20 20),Z551,Z551⟩,⟨Z1736,(R Z5474 u102 102),Z1736,Z1736⟩,⟨(R u113 Z2713 113),Z6362,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3739,Z7354,Z3739,Z3739⟩⟩,⟨⟨Z934,(R (R Z4894 u56 56) u120 120),Z934,Z934⟩,⟨(R u103 (R Z2025 u99 99) 103),Z5656,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨Z2991,Z6554,Z2991,Z2991⟩,⟨Z3998,Z7619,Z3998,Z3998⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32407 ok32407)
