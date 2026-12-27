import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s22293 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819754091852234776) (lf 90117) (lf 90117)) (node (lf 7010591510958326464662) (lf 1130537656821645332) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1810587) (lf 91269531746326) (lf 1810587) (lf 1810587)) (node (lf 3162407) (lf 9003074066341757288518) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 131951865233436) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362592287) (lf 1062940781927301158) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 108863999754296) (lf 1892515) (lf 1892515)) (lf 3440987)) (node (node (lf 1368227) (lf 8855301942174068244526) (lf 1368227) (lf 1368227)) (node (lf 12101460473106039095364) (lf 1130538760359821392) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 110016382146554406048989228) (lf 1153040262869221412) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 89620667269148)) (node (node (lf 61026184060943) (lf 639052) (lf 61026184060943) (lf 61026184060943)) (node (lf 8117540287063797563540) (lf 90169483231246) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134705476960436) (lf 7674728341350577111096) (lf 134705476960436) (lf 134705476960436)) (lf 1008913530995081268))) (node (node (node (lf 4764852231) (lf 131948912115736) (lf 4764852231) (lf 4764852231)) (node (lf 106115288719541) (lf 16845832248) (lf 106115288719541) (lf 106115288719541)) (node (lf 761941) (lf 1107967979624464406) (lf 761941) (lf 761941)) (node (lf 3359031) (lf 9003074071839315427408) (lf 3359031) (lf 3359031))) (node (node (lf 47832447049751) (lf 963857187447865374) (lf 47832447049751) (lf 47832447049751)) (node (lf 141300197744825) (lf 129752774836272) (lf 141300197744825) (lf 141300197744825)) (node (lf 15906709733) (lf 127556637229126) (lf 15906709733) (lf 15906709733)) (lf 3195245)) (node (node (lf 10846928735012479320070) (lf 100067638165556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 61028331806791) (lf 140754334613612) (lf 61028331806791) (lf 61028331806791)) (node (lf 131957436268774) (lf 7674737338654227218470) (lf 131957436268774) (lf 131957436268774)) (lf 86866653634590)) (node (node (lf 1369155863667154990) (lf 131955757547606) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 119311441748167) (lf 1153012773601722382) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815033) (lf 9076843020541638803512) (lf 7986815033) (lf 7986815033)) (lf 13086851144))) (node (node (node (lf 11610988683) (lf 7084261378811794538524) (lf 11610988683) (lf 11610988683)) (node (lf 2056381) (lf 16846323828) (lf 2056381) (lf 2056381)) (node (lf 15101321375) (lf 11006246948) (lf 15101321375) (lf 15101321375)) (node (lf 3293509) (lf 8781713156148537688168) (lf 3293509) (lf 3293509))) (node (node (lf 1261056277933662230) (lf 8855247897879028072492) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 1613893) (lf 936856485035114564) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 135254426697816) (lf 7449927751) (lf 7449927751)) (lf 3391869)) (node (node (lf 127555698213028) (lf 8265006136212335362102) (lf 127555698213028) (lf 127555698213028)) (node (lf 53331750395977) (lf 108861046964236) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129454063665) (lf 140749836845104) (lf 62129454063665) (lf 62129454063665)) (lf 107213927055404)) (node (node (lf 64325255864341) (lf 1044920335097200652) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106603593) (lf 82473304375316) (lf 48934106603593) (lf 48934106603593)) (node (lf 141303419248833) (lf 8781587035567761784900) (lf 141303419248833) (lf 141303419248833)) (lf 622659))) (node (node (node (lf 1712271) (lf 105563585773596) (lf 1712271) (lf 1712271)) (node (lf 532541) (lf 1130531060825522212) (lf 532541) (lf 532541)) (node (lf 141302345441489) (lf 118758396592166) (lf 141302345441489) (lf 141302345441489)) (lf 3178833)) (node (node (lf 990895282651873420) (lf 11543347244) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 126458200121538) (lf 1044943975603830854) (lf 126458200121538) (lf 126458200121538)) (node (lf 7584161865) (lf 1153012775078117412) (lf 7584161865) (lf 7584161865)) (lf 105564055535640)) (node (node (lf 90673421238057828838834188) (lf 117660629778496) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 64327403610181) (lf 1044912086343614476) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011597586640) (lf 1062963868517138480) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 107214061240366)) (node (node (lf 9002857885867424645268) (lf 1130531059349127182) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123709622509781) (lf 7674674278363839266836) (lf 123709622509781) (lf 123709622509781)) (node (lf 3277077) (lf 1153052359644790852) (lf 3277077) (lf 3277077)) (lf 774704900767711256)))) (node (node (node (node (lf 1597579) (lf 1080962874132037656) (lf 1597579) (lf 1597579)) (node (lf 9076653868811560468630) (lf 1130504671606538262) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 108861718052886) (lf 1826971) (lf 1826971)) (node (lf 3309863) (lf 8560262142076933308496) (lf 3309863) (lf 3309863))) (node (node (lf 117110136283283) (lf 8855211861385427648542) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953575607) (lf 1098969578946330662) (lf 12953575607) (lf 12953575607)) (node (lf 1990851) (lf 135252279214136) (lf 1990851) (lf 1990851)) (lf 3375457)) (node (node (lf 10773348927599370608674) (lf 954858784151928878) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 42336231399437) (lf 1130534362850115672) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080994218402152620) (lf 936839987327270950) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 954852741669879836)) (node (node (lf 855780147877691534) (lf 1080987063388209228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9003002018649834291348) (lf 108861181181966) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986667575) (lf 7674737348549831868472) (lf 7986667575) (lf 7986667575)) (lf 13087703092))) (node (node (node (lf 1006739467) (lf 117653516173336) (lf 1006739467) (lf 1006739467)) (node (lf 105565532897460) (lf 13288824902) (lf 105565532897460) (lf 105565532897460)) (node (lf 761885) (lf 7969876227838769135638) (lf 761885) (lf 761885)) (node (lf 3391803) (lf 8707908156658962727000) (lf 3391803) (lf 3391803))) (node (node (lf 118209782145171) (lf 116558836432926) (lf 118209782145171) (lf 118209782145171)) (node (lf 140750441922748) (lf 138005084799024) (lf 140750441922748) (lf 140750441922748)) (node (lf 16443613413) (lf 135253218738246) (lf 16443613413) (lf 16443613413)) (lf 3244399)) (node (node (lf 12282355879) (lf 1080962874132201524) (lf 12282355879) (lf 12282355879)) (node (lf 52232104501263) (lf 1130538762775740532) (lf 52232104501263) (lf 52232104501263)) (node (lf 131957436235950) (lf 8707800042780114944038) (lf 131957436235950) (lf 131957436235950)) (lf 10940039198)) (node (node (lf 92487031301390908245950482) (lf 10403020812) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122610110881943) (lf 1044913185855242254) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852466233) (lf 9076897063737167347768) (lf 7852466233) (lf 7852466233)) (lf 116553870278723))) (node (node (node (lf 1171471) (lf 7084324429206577840156) (lf 1171471) (lf 1171471)) (node (lf 2056383) (lf 2097403) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 114360215797796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3342663) (lf 1153056760107286632) (lf 3342663) (lf 3342663))) (node (node (lf 221195) (lf 100067101294636) (lf 221195) (lf 221195)) (node (lf 97926681079912863791333380) (lf 1130531062973005892) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6912794663) (lf 135255500439656) (lf 6912794663) (lf 6912794663)) (lf 3506557)) (node (node (lf 11745468587) (lf 963870381587398710) (lf 11745468587) (lf 11745468587)) (node (lf 12396716473473078755400) (lf 135249326424076) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 141303419363565) (lf 1044942872669356080) (lf 141303419363565) (lf 141303419363565)) (lf 1008900885470511148)) (node (node (lf 101716973740197) (lf 1130534357749841932) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332287348761) (lf 107762072190996) (lf 53332287348761) (lf 53332287348761)) (node (lf 141303352131776) (lf 8707836088069808390212) (lf 141303352131776) (lf 141303352131776)) (lf 1597518))) (node (node (node (lf 10134659219) (lf 85767142080540) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 1130537657895387172) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214564942032) (lf 17181229094) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3277139)) (node (node (lf 10551960982613777399830) (lf 116559775957036) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 126458200121538) (lf 1071965573368102982) (lf 126458200121538) (lf 126458200121538)) (node (lf 131957033582820) (lf 7231952429390097743908) (lf 131957033582820) (lf 131957033582820)) (lf 117660831105048)) (node (node (lf 846771849111306380) (lf 622664) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632852) (lf 7969876222341210996748) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 1044953867785797680) (lf 16577880275) (lf 16577880275)) (lf 107214061289518)) (node (node (lf 65424767508503) (lf 1071941932995690510) (lf 65424767508503) (lf 65424767508503)) (node (lf 15034163414) (lf 1153029266679037972) (lf 15034163414) (lf 15034163414)) (node (lf 3391773) (lf 8781587036667273412678) (lf 3391773) (lf 3391773)) (lf 1080949679992307736)))) (node (node (node (node (lf 1409392645) (lf 1008906378532012056) (lf 1409392645) (lf 1409392645)) (node (lf 3825655861) (lf 1130531059885998102) (lf 3825655861) (lf 3825655861)) (node (lf 1663131) (lf 129752439291926) (lf 1663131) (lf 1663131)) (node (lf 3408175) (lf 9076770976141740277840) (lf 3408175) (lf 3408175))) (node (node (lf 116560313360530) (lf 98966650126366) (lf 116560313360530) (lf 116560313360530)) (node (lf 12819292319) (lf 107762541953072) (lf 12819292319) (lf 12819292319)) (node (lf 7315726437) (lf 118760409858116) (lf 7315726437) (lf 7315726437)) (lf 3490145)) (node (node (lf 12148121765) (lf 11677581358) (lf 12148121765) (lf 12148121765)) (node (lf 59928820162573) (lf 1071984265065775208) (lf 59928820162573) (lf 59928820162573)) (node (lf 131957302001836) (lf 140748628820006) (lf 131957302001836) (lf 131957302001836)) (lf 1080949679992627228)) (node (node (lf 1071961176664227982) (lf 14227767374) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 65426915254295) (lf 129751902421006) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928128694) (lf 8560226100085774745656) (lf 135805928128694) (lf 135805928128694)) (lf 13087719478))) (node (node (node (lf 13624270987) (lf 1008922871206674456) (lf 13624270987) (lf 13624270987)) (node (lf 516147) (lf 14496235547) (lf 516147) (lf 516147)) (node (lf 1826911) (lf 8560181045397803286550) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 1153049062452035672) (lf 3408193) (lf 3408193))) (node (node (lf 117659959222418) (lf 783720897994670124) (lf 117659959222418) (lf 117659959222418)) (node (lf 565315) (lf 1130522266074546232) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 129756331606096) (lf 16443547813) (lf 16443547813)) (lf 3482023)) (node (node (lf 12416508069) (lf 12080218164) (lf 12416508069) (lf 12416508069)) (node (lf 100949364644900102929465358) (lf 81373255860236) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856946257) (lf 8781623047872106397734) (lf 62129856946257) (lf 62129856946257)) (lf 878297596391964716)) (node (node (lf 12282388627) (lf 747682759690207244) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 7969885230639977381902) (lf 122609976533143) (lf 122609976533143)) (node (lf 1693417238545760312) (lf 8560181070686570725444) (lf 1693417238545760312) (lf 1693417238545760312)) (lf 589891))) (node (node (node (lf 9961448981879698046982) (lf 6715398554930970476572) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1400987) (lf 137999715532836) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 130852890460196) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391821)) (node (node (lf 1269899) (lf 105564659515436) (lf 1269899) (lf 1269899)) (node (lf 14228693186) (lf 1130534361507938372) (lf 14228693186) (lf 14228693186)) (node (lf 15638257831) (lf 17181802604) (lf 15638257831) (lf 15638257831)) (lf 89620666875928)) (node (node (lf 15772016811) (lf 123157516910646) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 9002749775282748817420) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363537) (lf 936857579513495600) (lf 141303419363537) (lf 141303419363537)) (lf 1080971124496269356)) (node (node (lf 134702591025301) (lf 16845488142) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288981) (lf 134150351650836) (lf 6510288981) (lf 6510288981)) (node (lf 3293443) (lf 1153040265016705092) (lf 3293443) (lf 3293443)) (lf 14362001443))) (node (node (node (lf 14161207443) (lf 10469605404) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 882796796832153638) (lf 12953559213) (lf 12953559213)) (node (lf 1892581) (lf 14496235568) (lf 1892581) (lf 1892581)) (lf 3473749)) (node (node (lf 999886538786652302) (lf 123156845821996) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 48933703852103) (lf 140754334302278) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040943819) (lf 1153022670682914852) (lf 16040943819) (lf 16040943819)) (lf 548888)) (node (node (lf 8707709974640019669132) (lf 1080980466318344264) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 9002902897670079692812) (lf 117112149942421) (lf 117112149942421)) (node (lf 958565) (lf 1062977062656868400) (lf 958565) (lf 958565)) (lf 11677491246)) (node (node (lf 93696104730989123407855638) (lf 9932333076) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778323) (lf 1153035863748902932) (lf 778323) (lf 778323)) (node (lf 3359007) (lf 8781623065464292442182) (lf 3359007) (lf 3359007)) (lf 10603446296)))) (node (node (node (node (lf 4630683653) (lf 12885426200) (lf 4630683653) (lf 4630683653)) (node (lf 35737953542169) (lf 16845668388) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510321741) (lf 747680004737122326) (lf 6510321741) (lf 6510321741)) (node (lf 3244337) (lf 9003056057440805912656) (lf 3244337) (lf 3244337))) (node (node (lf 30238650343447) (lf 100066161770526) (lf 30238650343447) (lf 30238650343447)) (node (lf 1441187619047702584) (lf 138002668585008) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315693605) (lf 135253084520516) (lf 7315693605) (lf 7315693605)) (lf 3309923)) (node (node (lf 1026919682631049378) (lf 123156980039726) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100344827885064449117683724) (lf 1130538761970434152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13503521126143666995246) (lf 7305793449980110340134) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 774708756708950046)) (node (node (lf 62126769446957) (lf 117661971955796) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 7305649321597894688782) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986913385) (lf 8707836081472738623544) (lf 7986913385) (lf 7986913385)) (lf 12885450816))) (node (node (node (lf 42333143932933) (lf 1080981565829988376) (lf 42333143932933) (lf 42333143932933)) (node (lf 1564861) (lf 16846225512) (lf 1564861) (lf 1564861)) (node (lf 6376054863) (lf 1153051257046138902) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 1153052360986968152) (lf 3547567) (lf 3547567))) (node (node (lf 48932092846103) (lf 8855220876281263800364) (lf 48932092846103) (lf 48932092846103)) (node (lf 1614019) (lf 1130537659237564472) (lf 1614019) (lf 1614019)) (node (lf 7449944167) (lf 127557845188696) (lf 7449944167) (lf 7449944167)) (lf 3506553)) (node (node (lf 1515685) (lf 116560312827956) (lf 1515685) (lf 1515685)) (node (lf 62127843434573) (lf 7969669056758351577100) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856716849) (lf 1153052357631524902) (lf 62129856716849) (lf 62129856716849)) (lf 864785697394393132)) (node (node (lf 31339638579221) (lf 1130511268005314572) (lf 31339638579221) (lf 31339638579221)) (node (lf 9076798002144061571222) (lf 8781623034677966864398) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 208914994790460) (lf 1153030369411907652) (lf 208914994790460) (lf 208914994790460)) (lf 123156241842252))) (node (node (node (lf 11745353871) (lf 810733699934355484) (lf 11745353871) (lf 11745353871)) (node (lf 1548349) (lf 891802896575283236) (lf 1548349) (lf 1548349)) (node (lf 141302345490641) (lf 11140464678) (lf 141302345490641) (lf 141302345490641)) (lf 3359055)) (node (node (lf 85837127663780156267462668) (lf 954857684640301100) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 47834058006599) (lf 140754334285892) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781959) (lf 17181868148) (lf 16577781959) (lf 16577781959)) (lf 98966985670680)) (node (node (lf 59926672416805) (lf 12885524544) (lf 59926672416805) (lf 59926672416805)) (node (lf 16309215443) (lf 828739301008605196) (lf 16309215443) (lf 16309215443)) (node (lf 141303419314385) (lf 1071965570347876400) (lf 141303419314385) (lf 141303419314385)) (lf 810743601377476654)) (node (node (lf 9002857885867424759972) (lf 891797947900542990) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 936830091722620948) (lf 5973385241) (lf 5973385241)) (node (lf 3547567) (lf 1153049061109858372) (lf 3547567) (lf 3547567)) (lf 15033172035))) (node (node (node (lf 29139004465171) (lf 8855392004271011168284) (lf 29139004465171) (lf 29139004465171)) (node (lf 12684992669) (lf 1130517866820010022) (lf 12684992669) (lf 12684992669)) (node (lf 1876131) (lf 16375513136) (lf 1876131) (lf 1876131)) (lf 3473751)) (node (node (lf 319523) (lf 819750794525327406) (lf 319523) (lf 319523)) (node (lf 57729796874309) (lf 1062963871671484496) (lf 57729796874309) (lf 57729796874309)) (node (lf 7584194605) (lf 8560181053094384680996) (lf 7584194605) (lf 7584194605)) (lf 878297595318222876)) (node (node (lf 26941189349391) (lf 15033172040) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704738771093) (lf 9076770938758344933388) (lf 134704738771093) (lf 134704738771093)) (node (lf 134706416615636) (lf 140753326932016) (lf 134706416615636) (lf 134706416615636)) (lf 98966985834548)) (node (node (lf 101717107859607) (lf 1130504671472320532) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827037) (lf 8781713109969049321492) (lf 1827037) (lf 1827037)) (node (lf 3178789) (lf 8781695123058330501190) (lf 3178789) (lf 3178789)) (lf 810743593928343576))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 864790088797028376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 9076653869361651925158) (lf 10403102742) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827027) (lf 10066722838) (lf 1827027) (lf 1827027)) (node (lf 3211559) (lf 1153051260267364422) (lf 3211559) (lf 3211559))) (node (node (lf 83418980840614172431630340) (lf 7084324430306089467934) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228309039) (lf 1130533259983028262) (lf 4228309039) (lf 4228309039)) (node (lf 1990891) (lf 114361557975096) (lf 1990891) (lf 1990891)) (lf 3490139)) (node (node (lf 1400995) (lf 105564793733166) (lf 1400995) (lf 1400995)) (node (lf 5302231115) (lf 1044953871208480856) (lf 5302231115) (lf 5302231115)) (node (lf 132507057873069) (lf 1153051257985663012) (lf 132507057873069) (lf 132507057873069)) (lf 85767007789084)) (node (node (lf 61026049777679) (lf 1080980466318344268) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406036) (lf 91268994875406) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 7969876246530466807864) (lf 2023543) (lf 2023543)) (lf 1080962877555081268))) (node (node (node (lf 2617434119) (lf 589848) (lf 2617434119) (lf 2617434119)) (node (lf 12416639157) (lf 13153894427) (lf 12416639157) (lf 12416639157)) (node (lf 6241820701) (lf 9076626829067826954262) (lf 6241820701) (lf 6241820701)) (node (lf 3408183) (lf 1153051260938453072) (lf 3408183) (lf 3408183))) (node (node (lf 84023517546404981246148614) (lf 1080950779504328734) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 141300197728441) (lf 138004682096688) (lf 141300197728441) (lf 141300197728441)) (node (lf 16443580645) (lf 129755660517446) (lf 16443580645) (lf 16443580645)) (lf 3244397)) (node (node (lf 10847144912193109418018) (lf 8265006135112823734324) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 44535523106831) (lf 1130537662861443182) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317913796782) (lf 7969885243834116915238) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 107212987547678)) (node (node (lf 1369155863667154988) (lf 131956428636256) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 119311441748119) (lf 882783596853985294) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986683961) (lf 9003074058645175894072) (lf 7986683961) (lf 7986683961)) (lf 10939383880))) (node (node (node (lf 95118293049483) (lf 711654508132024348) (lf 95118293049483) (lf 95118293049483)) (node (lf 1564851) (lf 16509747227) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 101166076067876) (lf 14967038111) (lf 14967038111)) (node (lf 3162439) (lf 1153051262549065832) (lf 3162439) (lf 3162439))) (node (node (lf 1269787) (lf 98967589650476) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 1130517868833275972) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449927719) (lf 17181638744) (lf 7449927719) (lf 7449927719)) (lf 3416479)) (node (node (lf 1400875) (lf 105565330604086) (lf 1400875) (lf 1400875)) (node (lf 62127843418185) (lf 114358605185036) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510992464) (lf 891820483057057840) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 94568939372588)) (node (node (lf 64324987297813) (lf 1062934733606715404) (lf 64324987297813) (lf 64324987297813)) (node (lf 5973401685) (lf 90169885884436) (lf 5973401685) (lf 5973401685)) (node (lf 17248944352) (lf 9002947964452679057476) (lf 17248944352) (lf 17248944352)) (lf 1597516))) (node (node (node (lf 1712269) (lf 954848888547246108) (lf 1712269) (lf 1712269)) (node (lf 4094074925) (lf 1062939682415673380) (lf 4094074925) (lf 4094074925)) (node (lf 9445746397716005191888) (lf 129753513033766) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244369)) (node (node (lf 8117414155484147122316) (lf 1080958476085739564) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14362927298) (lf 1130531063107223622) (lf 14362927298) (lf 14362927298)) (node (lf 13282160193960349040712) (lf 828752495148138532) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 4832387096)) (node (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135043605) (lf 1098955282677366796) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 1071971067906097200) (lf 7852679251) (lf 7852679251)) (lf 95668450983982)) (node (node (lf 1499191) (lf 1062927584632987662) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 7305793440084505690132) (lf 123159866687700) (lf 123159866687700)) (node (lf 3277079) (lf 1153055658179723332) (lf 3277079) (lf 3277079)) (lf 819740897712504856)))) (node (node (node (node (lf 1335443) (lf 12080021528) (lf 1335443) (lf 1335443)) (node (lf 1515577) (lf 1130511268676403222) (lf 1515577) (lf 1515577)) (node (lf 2056403) (lf 114359276273686) (lf 2056403) (lf 2056403)) (node (lf 3326247) (lf 8707836094666878156880) (lf 3326247) (lf 3326247))) (node (node (lf 117110136348821) (lf 94568603549726) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953575599) (lf 1130537658029604902) (lf 12953575599) (lf 12953575599)) (node (lf 1990819) (lf 17181376568) (lf 1990819) (lf 1990819)) (lf 3408225)) (node (node (lf 10773348923200854310916) (lf 11677564974) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928551710733) (lf 1130538760896692312) (lf 59928551710733) (lf 59928551710733)) (node (lf 1080994218402152620) (lf 972868784883105830) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 954848888547205148)) (node (node (lf 1071961176664260774) (lf 15033172044) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 114358739402766) (lf 1761367) (lf 1761367)) (node (lf 65427854778423) (lf 8707755016679445807160) (lf 65427854778423) (lf 65427854778423)) (lf 864791194952532022))) (node (node (node (lf 9597722763) (lf 131948912164888) (lf 9597722763) (lf 9597722763)) (node (lf 516157) (lf 16845946950) (lf 516157) (lf 516157)) (node (lf 15101305045) (lf 8560172038198548529174) (lf 15101305045) (lf 15101305045)) (node (lf 3440955) (lf 8781695132953935151192) (lf 3440955) (lf 3440955))) (node (node (lf 118209782210711) (lf 117658348077086) (lf 118209782210711) (lf 118209782210711)) (node (lf 140750441922744) (lf 138005219033136) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676933) (lf 17181491270) (lf 15906676933) (lf 15906676933)) (lf 3285391)) (node (node (lf 15503581351) (lf 12080185396) (lf 15503581351) (lf 15503581351)) (node (lf 61028197523471) (lf 140754334695542) (lf 61028197523471) (lf 61028197523471)) (node (lf 131407344877742) (lf 8781587019075087368230) (lf 131407344877742) (lf 131407344877742)) (lf 10603749406)) (node (node (lf 12282405043) (lf 16845471756) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 140747018207246) (lf 135804250415303) (lf 135804250415303)) (node (lf 7047159865) (lf 1153056756886061112) (lf 7047159865) (lf 7047159865)) (lf 116561319460936))) (node (node (node (lf 25840603750407) (lf 774704902915325980) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466539) (lf 747687708499165220) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 118758262374436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375433) (lf 1153052362329145452) (lf 3375433) (lf 3375433))) (node (node (lf 1286299) (lf 864785691555921964) (lf 1286299) (lf 1286299)) (node (lf 97926681115941660810297348) (lf 1062957274601717828) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 17181769832) (lf 16040927463) (lf 16040927463)) (lf 3539325)) (node (node (lf 11611234443) (lf 12214435894) (lf 11611234443) (lf 11611234443)) (node (lf 16175079633) (lf 6789140486433576091660) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107217) (lf 1062957271447273520) (lf 132507192107217) (lf 132507192107217)) (lf 1008913530458210348)) (node (node (lf 99517816152213) (lf 1130537656284774412) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973401673) (lf 114359142055956) (lf 5973401673) (lf 5973401673)) (node (lf 141303352131776) (lf 8781623064364780814404) (lf 141303352131776) (lf 141303352131776)) (lf 1080980466318344259))) (node (node (node (lf 12013707411) (lf 954848888547278876) (lf 12013707411) (lf 12013707411)) (node (lf 499757) (lf 1130538757407031332) (lf 499757) (lf 499757)) (node (lf 1153045214564909264) (lf 13153894448) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3293523)) (node (node (lf 10551960982613777399822) (lf 8855401020266358947884) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 44535120453701) (lf 1130534361642156102) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 7305739405685070168100) (lf 7449976939) (lf 7449976939)) (lf 123158389325848)) (node (node (lf 1062952877763674276) (lf 131948912164936) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 102762974726248130400518164) (lf 8707745985290935238668) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9224480056519836713138) (lf 1071975465952673840) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 1008901984982138926)) (node (node (lf 65424633258023) (lf 1130534357884059662) (lf 65424633258023) (lf 65424633258023)) (node (lf 15034163412) (lf 7674737328758622568468) (lf 15034163412) (lf 15034163412)) (node (lf 3440925) (lf 1153035867104346182) (lf 3440925) (lf 3440925)) (lf 10469212184)))) (node (node (node (node (lf 2483134469) (lf 12214255640) (lf 2483134469) (lf 2483134469)) (node (lf 35737953558553) (lf 1130534358420930582) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956932425629850) (lf 135249997512726) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522863) (lf 1153040265822011472) (lf 3522863) (lf 3522863))) (node (node (lf 954862087519248530) (lf 819741998432305182) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12819226783) (lf 138001863180336) (lf 12819226783) (lf 12819226783)) (node (lf 7047258181) (lf 127556503011396) (lf 7047258181) (lf 7047258181)) (lf 3514795)) (node (node (lf 15369347237) (lf 8855392014166615818286) (lf 15369347237) (lf 15369347237)) (node (lf 59928551661581) (lf 1130534363923857512) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 7969822193439333613606) (lf 1957999) (lf 1957999)) (lf 10940022812)) (node (node (lf 35737416622125) (lf 14362001486) (lf 35737416622125) (lf 35737416622125)) (node (lf 65426781003847) (lf 130851414065166) (lf 65426781003847) (lf 65426781003847)) (node (lf 1112522164304265398) (lf 8707800052675719594040) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 1008913531800387648))) (node (node (node (lf 7453250302387237781643) (lf 1080980466318344216) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516123) (lf 14496784472) (lf 516123) (lf 516123)) (node (lf 6510338135) (lf 8560226081394077073430) (lf 6510338135) (lf 6510338135)) (node (lf 3440961) (lf 9003074076237361938520) (lf 3440961) (lf 3440961))) (node (node (lf 117659959279767) (lf 783720898263105580) (lf 117659959279767) (lf 117659959279767)) (node (lf 581699) (lf 1130531062167699512) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 130855843250256) (lf 15369543845) (lf 15369543845)) (lf 3252619)) (node (node (lf 1368229) (lf 1080962874132250676) (lf 1368229) (lf 1368229)) (node (lf 1712209) (lf 6124985642184786214924) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 9076770953051996094502) (lf 62129856946225) (lf 62129856946225)) (lf 810742501865848876)) (node (node (lf 16308953267) (lf 85221546786828) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 7969930266636251168782) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056435) (lf 8707755023276515573828) (lf 2056435) (lf 2056435)) (lf 1597512))) (node (node (node (lf 9961593105863866925062) (lf 783712102304301084) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056363) (lf 1130504672546062372) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 134151425392676) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3440973)) (node (node (lf 1286173) (lf 94563100852268) (lf 1286173) (lf 1286173)) (node (lf 15302435010) (lf 1130537660042870852) (lf 15302435010) (lf 15302435010)) (node (lf 16577847527) (lf 135255903092846) (lf 16577847527) (lf 16577847527)) (lf 94568939094040)) (node (node (lf 1417261) (lf 131953610063926) (lf 1417261) (lf 1417261)) (node (lf 102158438002440724053245970) (lf 1153011673955860492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 141303419347177) (lf 972886377069330480) (lf 141303419347177) (lf 141303419347177)) (lf 11544059948)) (node (node (lf 103915996881045) (lf 738675560569667598) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287332377) (lf 135249863294996) (lf 53332287332377) (lf 53332287332377)) (node (lf 3449251) (lf 8707908145663846449220) (lf 3449251) (lf 3449251)) (lf 14362632278))) (node (node (node (lf 7748434236364146507923) (lf 1080949679992717340) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559197) (lf 1130511269750145062) (lf 12953559197) (lf 12953559197)) (node (lf 1925349) (lf 15570108464) (lf 1925349) (lf 1925349)) (lf 3539285)) (node (node (lf 999903581552459926) (lf 131952938975276) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874311) (lf 1130522267685158992) (lf 57729796874311) (lf 57729796874311)) (node (lf 1941613) (lf 7305793448880598712356) (lf 1941613) (lf 1941613)) (lf 1597464)) (node (node (lf 1062952877763625100) (lf 14227767368) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 134705007239381) (lf 1153030365653811212) (lf 134705007239381) (lf 134705007239381)) (node (lf 958549) (lf 1071984262045827120) (lf 958549) (lf 958549)) (lf 13087653934)) (node (node (lf 101717107957927) (lf 1130493676355878932) (lf 101717107957927) (lf 101717107957927)) (node (lf 778315) (lf 9002983966861419020308) (lf 778315) (lf 778315)) (node (lf 3408159) (lf 9076770970644182138950) (lf 3408159) (lf 3408159)) (lf 94563234840600)))) (node (node (node (node (lf 4630814725) (lf 116553870278680) (lf 4630814725) (lf 4630814725)) (node (lf 4362543157) (lf 16845684774) (lf 4362543157) (lf 4362543157)) (node (lf 794717) (lf 6789149499130388987926) (lf 794717) (lf 794717)) (node (lf 3309875) (lf 9076843033735778336848) (lf 3309875) (lf 3309875))) (node (node (lf 47830836387863) (lf 105563719991326) (lf 47830836387863) (lf 47830836387863)) (node (lf 1441187619047702576) (lf 138003205521456) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852564549) (lf 17181474884) (lf 7852564549) (lf 7852564549)) (lf 3178857)) (node (node (lf 1368103) (lf 131953073193006) (lf 1368103) (lf 1368103)) (node (lf 100344827939109294114947084) (lf 1071986464089030764) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 110620845065368920025317422) (lf 7674728331454972461094) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 878296495940796446)) (node (node (lf 11216124835161333678124) (lf 123159530176596) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215151174) (lf 8781388847497343172622) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913369) (lf 9002983986652628320312) (lf 7986913369) (lf 7986913369)) (lf 13087801408))) (node (node (node (lf 42334217805837) (lf 14362001432) (lf 42334217805837) (lf 42334217805837)) (node (lf 1548467) (lf 15838961772) (lf 1548467) (lf 1548467)) (node (lf 6376054815) (lf 1153052356557783062) (lf 6376054815) (lf 6376054815)) (node (lf 3178821) (lf 9076897081329353392216) (lf 3178821) (lf 3178821))) (node (node (lf 48932092846101) (lf 95669054717996) (lf 48932092846101) (lf 48932092846101)) (node (lf 1630403) (lf 1130538758749208632) (lf 1630403) (lf 1630403)) (node (lf 7986815079) (lf 129756868477016) (lf 7986815079) (lf 7986815079)) (lf 3187075)) (node (node (lf 15637880997) (lf 117659824472116) (lf 15637880997) (lf 15637880997)) (node (lf 53331750412361) (lf 90169349013516) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722695761) (lf 936849882931986480) (lf 62129722695761) (lf 62129722695761)) (lf 94568939323436)) (node (node (lf 29140480991253) (lf 891797947766325260) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 1153049057485979662) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 208914994659388) (lf 7969930296323065118788) (lf 208914994659388) (lf 208914994659388)) (lf 123158389325900))) (node (node (node (lf 95668115988618) (lf 8264952078723155656732) (lf 95668115988618) (lf 95668115988618)) (node (lf 4362575925) (lf 1130512369127571492) (lf 4362575925) (lf 4362575925)) (node (lf 123709890961617) (lf 107763280150566) (lf 123709890961617) (lf 123709890961617)) (lf 3408207)) (node (node (lf 846763051944411276) (lf 963864884029259820) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56630151028807) (lf 936857584546742342) (lf 56630151028807) (lf 56630151028807)) (node (lf 16577781927) (lf 17181884534) (lf 16577781927) (lf 16577781927)) (lf 107214463729688)) (node (node (lf 59926672416781) (lf 12885540928) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 882782497342357516) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731837160) (lf 140750776483888) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 864786796906020910)) (node (node (lf 9002857885867424759956) (lf 1130517865209397262) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510288969) (lf 1044916484390125588) (lf 6510288969) (lf 6510288969)) (node (lf 3244301) (lf 8781713136357328388164) (lf 3244301) (lf 3244301)) (lf 15033983072))) (node (node (node (lf 29139004497941) (lf 116558702215196) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564735) (lf 1130522264866586662) (lf 1564735) (lf 1564735)) (node (lf 1925351) (lf 16509747248) (lf 1925351) (lf 1925351)) (lf 3490135)) (node (node (lf 352291) (lf 819750794927980590) (lf 352291) (lf 352291)) (node (lf 57730333745221) (lf 1130533262801600592) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129722466349) (lf 8707755005684329529380) (lf 62129722466349) (lf 62129722466349)) (lf 810737553593761820)) (node (node (lf 61026184060971) (lf 16107044936) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510330671253) (lf 1153049057351761932) (lf 121510330671253) (lf 121510330671253)) (node (lf 134706416615604) (lf 1108016358136594480) (lf 134706416615604) (lf 134706416615604)) (lf 98966985867316)) (node (node (lf 135802102669479) (lf 1130511268542185492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810643) (lf 9003083046053221351444) (lf 1810643) (lf 1810643)) (node (lf 3195173) (lf 9076843028238220197958) (lf 3195173) (lf 3195173)) (lf 819750793317302296))))) (node (node (node (node (node (lf 1204363) (lf 98960878764056) (lf 1204363) (lf 1204363)) (node (lf 9076626847213796245654) (lf 16845553686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 101165136543766) (lf 1827019) (lf 1827019)) (node (lf 3227943) (lf 1153052359779008582) (lf 3227943) (lf 3227943))) (node (node (lf 99516339626131) (lf 774706002426953758) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309023) (lf 1071947981182058534) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 118759604551736) (lf 1925315) (lf 1925315)) (lf 3539291)) (node (node (lf 1466531) (lf 1080959575597318190) (lf 1466531) (lf 1466531)) (node (lf 15772246155) (lf 1130531064315183192) (lf 15772246155) (lf 15772246155)) (node (lf 132507057823917) (lf 1153052357497307172) (lf 132507057823917) (lf 132507057823917)) (lf 107212853313564)) (node (node (lf 91277957943850287122169870) (lf 14227767372) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9002984002601856041108) (lf 9529851918) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986896951) (lf 8707746009480191049784) (lf 7986896951) (lf 7986896951)) (lf 12080930868))) (node (node (node (lf 4764917767) (lf 117653516156952) (lf 4764917767) (lf 4764917767)) (node (lf 12953526455) (lf 13154607172) (lf 12953526455) (lf 12953526455)) (node (lf 761933) (lf 7305793441184017317910) (lf 761933) (lf 761933)) (node (lf 3424567) (lf 9076870055333542608976) (lf 3424567) (lf 3424567))) (node (node (lf 100615985488019) (lf 10603823134) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115624304824) (lf 134148203610139) (lf 106115624304824) (lf 106115624304824)) (node (lf 15638241477) (lf 130855172161606) (lf 15638241477) (lf 15638241477)) (lf 3309933)) (node (node (lf 10847144907794593103878) (lf 105565196386356) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 61028331806735) (lf 1130538762373087342) (lf 61028331806735) (lf 61028331806735)) (node (lf 1080995317913796782) (lf 7969930279830390702118) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 954849988058832926)) (node (node (lf 1466419) (lf 698136016963354636) (lf 1466419) (lf 1466419)) (node (lf 122610110881991) (lf 891790796242944014) (lf 122610110881991) (lf 122610110881991)) (node (lf 7852597337) (lf 1153051259327840312) (lf 7852597337) (lf 7852597337)) (lf 5235081283))) (node (node (node (lf 11611119757) (lf 86871887822876) (lf 11611119757) (lf 11611119757)) (node (lf 1564843) (lf 16846340214) (lf 1564843) (lf 1564843)) (node (lf 123160269340830) (lf 107763145932836) (lf 123160269340830) (lf 123160269340830)) (node (lf 3227975) (lf 1153052362060709992) (lf 3227975) (lf 3227975))) (node (node (lf 237595) (lf 819749695416352812) (lf 237595) (lf 237595)) (node (lf 42336097181701) (lf 1130522266879852612) (lf 42336097181701) (lf 42336097181701)) (node (lf 7986798663) (lf 129757942218856) (lf 7986798663) (lf 7986798663)) (lf 3441021)) (node (node (lf 3154485291) (lf 963870381587365942) (lf 3154485291) (lf 3154485291)) (node (lf 62128917192781) (lf 127552744914956) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312605488510795824) (lf 936856480001851440) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 107213927071788)) (node (node (lf 93091568025198314593337380) (lf 1130533258238197772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106603545) (lf 9932505108) (lf 48934106603545) (lf 48934106603545)) (node (lf 17248944320) (lf 1153035866970128452) (lf 17248944320) (lf 17248944320)) (lf 131954482479182))) (node (node (node (lf 13959807116) (lf 1080949679992668188) (lf 13959807116) (lf 13959807116)) (node (lf 4094074909) (lf 1130533259848810532) (lf 4094074909) (lf 4094074909)) (node (lf 1013431976714764496) (lf 130853024677926) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3162451)) (node (node (lf 1302559) (lf 11543363628) (lf 1302559) (lf 1302559)) (node (lf 15436669122) (lf 1062958374113345606) (lf 15436669122) (lf 15436669122)) (node (lf 16175145191) (lf 891802890870849572) (lf 16175145191) (lf 16175145191)) (lf 116559171977240)) (node (node (lf 130304812884133) (lf 131954281152576) (lf 130304812884133) (lf 130304812884133)) (node (lf 102762974726248130400632900) (lf 140746883989516) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16577896691) (lf 1098992666072973360) (lf 16577896691) (lf 16577896691)) (lf 107214061273134)) (node (node (lf 31339772698647) (lf 1062934733740933134) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687700) (lf 7674728321559367811092) (lf 123159866687700) (lf 123159866687700)) (node (lf 3424537) (lf 7969930297422576746566) (lf 3424537) (lf 3424537)) (lf 85766739034136)))) (node (node (node (node (lf 1597587) (lf 864791188308672536) (lf 1597587) (lf 1597587)) (node (lf 35737953558581) (lf 1130512368188047382) (lf 35737953558581) (lf 35737953558581)) (node (lf 1728667) (lf 118757322850326) (lf 1728667) (lf 1728667)) (node (lf 3309867) (lf 8781623070961850581072) (lf 3309867) (lf 3309867))) (node (node (lf 98966516703378) (lf 783713201815928862) (lf 98966516703378) (lf 98966516703378)) (node (lf 12953575583) (lf 1130538757541249062) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 108864805060676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440993)) (node (node (lf 10773348927598900822020) (lf 963865983540903982) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 59928820162629) (lf 1062977065811017832) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957302050988) (lf 1044926379994775590) (lf 131957302050988) (lf 131957302050988)) (lf 1008895937198424092)) (node (node (lf 1071952929991475342) (lf 16107044940) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 65426915254343) (lf 118756785979406) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259798) (lf 1153030368606601272) (lf 135805928259798) (lf 135805928259798)) (lf 12215148598))) (node (node (node (lf 13624254603) (lf 639000) (lf 13624254603) (lf 13624254603)) (node (lf 499763) (lf 13959913552) (lf 499763) (lf 499763)) (node (lf 15101304989) (lf 9076680872263355498518) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 9003056061838852423768) (lf 3350935) (lf 3350935))) (node (node (lf 100066162565266) (lf 123155906297886) (lf 100066162565266) (lf 100066162565266)) (node (lf 140750441906360) (lf 1130511270958104632) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906676901) (lf 118761215164496) (lf 15906676901) (lf 15906676901)) (lf 3342703)) (node (node (lf 127005875364007) (lf 954862082686812212) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929465414) (lf 9002650696090946486284) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 8560262118987189125158) (lf 1974385) (lf 1974385)) (lf 13087522846)) (node (node (lf 12148170899) (lf 738675560435449868) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 1153022669206519822) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693418338862825528) (lf 7674737355146901635140) (lf 1693418338862825528) (lf 1693418338862825528)) (lf 131948912115779))) (node (node (node (lf 43433863536647) (lf 8855211860285916020764) (lf 43433863536647) (lf 43433863536647)) (node (lf 1466523) (lf 1130494776941264932) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 127554355527716) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3424585) (lf 1153055660864077932) (lf 3424585) (lf 3424585))) (node (node (lf 1302683) (lf 8265006130714777223212) (lf 1302683) (lf 1302683)) (node (lf 97926681115943859833552900) (lf 1130533261996294212) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 134156257230956) (lf 16577798375) (lf 16577798375)) (lf 3383707)) (node (node (lf 15772000427) (lf 12214452278) (lf 15772000427) (lf 15772000427)) (node (lf 16107962577) (lf 7231862344203410636812) (lf 16107962577) (lf 16107962577)) (node (lf 141303419363561) (lf 1071964470836232240) (lf 141303419363561) (lf 141303419363561)) (lf 1080958479508570156)) (node (node (lf 103916265447589) (lf 140747891376140) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106505241) (lf 118757188632596) (lf 48934106505241) (lf 48934106505241)) (node (lf 141303352131776) (lf 9002983993249698086980) (lf 141303352131776) (lf 141303352131776)) (lf 14228414548))) (node (node (node (lf 14161191059) (lf 963856087936237596) (lf 14161191059) (lf 14161191059)) (node (lf 499741) (lf 137999849750566) (lf 499741) (lf 499741)) (node (lf 1153045214430691536) (lf 13288128560) (lf 1153045214430691536) (lf 1153045214430691536)) (lf 3391829)) (node (node (lf 86441664369572064459407374) (lf 117659287601196) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933166964805) (lf 1130537660177088582) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040960235) (lf 8560118002699601379364) (lf 16040960235) (lf 16040960235)) (lf 131952334995480)) (node (node (lf 1062944631225090188) (lf 639048) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311307530437) (lf 7969885229540465754124) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007157) (lf 1108004263508508720) (lf 2007157) (lf 2007157)) (lf 1080959579020197934)) (node (node (lf 65424633159703) (lf 1098963530759962638) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 8560181044298291658772) (lf 778333) (lf 778333)) (node (lf 3490077) (lf 8560262136579375169606) (lf 3490077) (lf 3490077)) (lf 963857187447488536)))) (node (node (node (node (lf 4630618117) (lf 105558351282200) (lf 4630618117) (lf 4630618117)) (node (lf 4362543159) (lf 1130538756467507222) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 17181098006) (lf 1810525) (lf 1810525)) (node (lf 3178801) (lf 8707908152260916215888) (lf 3178801) (lf 3178801))) (node (node (lf 116560313417877) (lf 819741998700740638) (lf 116560313417877) (lf 116560313417877)) (node (lf 1581121) (lf 108862053597232) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 129755526299716) (lf 7047258149) (lf 7047258149)) (lf 3539297)) (node (node (lf 15369412773) (lf 116559910174766) (lf 15369412773) (lf 15369412773)) (node (lf 100344827939109294114947140) (lf 1099005862830047336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129856700463) (lf 9076626837863919976486) (lf 62129856700463) (lf 62129856700463)) (lf 10469531676)) (node (node (lf 62125695688749) (lf 15033172046) (lf 62125695688749) (lf 62125695688749)) (node (lf 47834326425623) (lf 135249460641806) (lf 47834326425623) (lf 47834326425623)) (node (lf 135805122822326) (lf 9076734934150581715000) (lf 135805122822326) (lf 135805122822326)) (lf 1080969474624847936))) (node (node (node (lf 1155085) (lf 14227767320) (lf 1155085) (lf 1155085)) (node (lf 417835) (lf 16846094424) (lf 417835) (lf 417835)) (node (lf 6510338127) (lf 8560262110191096102934) (lf 6510338127) (lf 6510338127)) (node (lf 3506497) (lf 1153051261475323992) (lf 3506497) (lf 3506497))) (node (node (lf 31337759301653) (lf 783720898397323308) (lf 31337759301653) (lf 31337759301653)) (node (lf 614467) (lf 1130533261190987832) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 135253889826896) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3424633)) (node (node (lf 1515687) (lf 12080234548) (lf 1515687) (lf 1515687)) (node (lf 44535523156041) (lf 7231790286609372577804) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856913489) (lf 1153040263003439142) (lf 62129856913489) (lf 62129856913489)) (lf 819749701120606252)) (node (node (lf 16308920467) (lf 1130504670935449612) (lf 16308920467) (lf 16308920467)) (node (lf 9076798002144061571270) (lf 8560262105793049591822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056427) (lf 9002902928456405270596) (lf 2056427) (lf 2056427)) (lf 13086867532))) (node (node (node (lf 10671480971) (lf 95667980976156) (lf 10671480971) (lf 10671480971)) (node (lf 2056347) (lf 882795697320525860) (lf 2056347) (lf 2056347)) (node (lf 123710025179345) (lf 135250937036836) (lf 123710025179345) (lf 123710025179345)) (lf 3457357)) (node (node (lf 10478164998020038606868) (lf 1080958476085690412) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 125358554259650) (lf 1130538759554515012) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040911047) (lf 17181818990) (lf 16040911047) (lf 16040911047)) (lf 107213926793240)) (node (node (lf 33538393350181) (lf 12885491776) (lf 33538393350181) (lf 33538393350181)) (node (lf 14430150867) (lf 9002758782482003574796) (lf 14430150867) (lf 14430150867)) (node (lf 132507057856721) (lf 1044943972181000240) (lf 132507057856721) (lf 132507057856721)) (lf 11543273516)) (node (node (lf 134702322458773) (lf 747682759824424974) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 17181081620) (lf 5973385289) (lf 5973385289)) (node (lf 3482023) (lf 8781695121958818873412) (lf 3482023) (lf 3482023)) (lf 14362001475))) (node (node (node (lf 1220629) (lf 10469621788) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 891803996086911014) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 15838576688) (lf 1990885) (lf 1990885)) (lf 3408215)) (node (node (lf 999903581552459918) (lf 6715425586424339398702) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57730333745223) (lf 1130531063778312272) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315742797) (lf 8560172045895129923620) (lf 7315742797) (lf 7315742797)) (lf 774708756574732316)) (node (node (lf 1433647) (lf 1080981565829988424) (lf 1433647) (lf 1433647)) (node (lf 134704738771141) (lf 7969930265536739541004) (lf 134704738771141) (lf 134704738771141)) (node (lf 958517) (lf 140753058463792) (lf 958517) (lf 958517)) (lf 819754099167117364)) (node (node (lf 101717107957911) (lf 1130494775867523092) (lf 101717107957911) (lf 101717107957911)) (node (lf 778267) (lf 8781695095570539806740) (lf 778267) (lf 778267)) (node (lf 3440927) (lf 1153040265150922822) (lf 3440927) (lf 3440927)) (lf 1080958476085461016)))) (node (node (node (node (lf 1543626759) (lf 117653516124184) (lf 1543626759) (lf 1543626759)) (node (lf 3825639449) (lf 1269808) (lf 3825639449) (lf 3825639449)) (node (lf 6510321693) (lf 828744798566744086) (lf 6510321693) (lf 6510321693)) (node (lf 3391797) (lf 1153049061915164752) (lf 3391797) (lf 3391797))) (node (node (lf 47832447000599) (lf 963857187447832606) (lf 47832447000599) (lf 47832447000599)) (node (lf 1441187619047669808) (lf 127553751547952) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7852564517) (lf 114362497499206) (lf 7852564517) (lf 7852564517)) (lf 3211625)) (node (node (lf 30239724199943) (lf 7084369478396991160372) (lf 30239724199943) (lf 30239724199943)) (node (lf 100344827939107644646129676) (lf 1130534364192292972) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 132507192090799) (lf 7969876236634862157862) (lf 132507192090799) (lf 132507192090799)) (lf 86866250981406)) (node (node (lf 1369155862660497452) (lf 131955623329876) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 103366625961301253300994070) (lf 1153011674090078222) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913337) (lf 9076770962947600744504) (lf 7986913337) (lf 7986913337)) (lf 10939367496))) (node (node (node (lf 9887797121270128132100) (lf 15033171992) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1548459) (lf 16846258284) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 1153056754604359702) (lf 6375989279) (lf 6375989279)) (node (lf 3195205) (lf 1153055659521900632) (lf 3195205) (lf 3195205))) (node (node (lf 10330573028832560988180) (lf 810742496027377708) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1663171) (lf 891820488761327684) (lf 1663171) (lf 1663171)) (node (lf 7047274567) (lf 130856380121176) (lf 7047274567) (lf 7047274567)) (lf 3219847)) (node (node (lf 1908901) (lf 123157382692916) (lf 1908901) (lf 1908901)) (node (lf 62127843434569) (lf 9395634188) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695729) (lf 1062950674377408560) (lf 62129722695729) (lf 62129722695729)) (lf 107213927022636)) (node (node (lf 31339638464533) (lf 936833944040112140) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 1153051256509267982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 208914457788476) (lf 8560226106682844512324) (lf 208914457788476) (lf 208914457788476)) (lf 131948912148547))) (node (node (node (lf 1171597) (lf 98966515908636) (lf 1171597) (lf 1171597)) (node (lf 4362575917) (lf 1130522264732368932) (lf 4362575917) (lf 4362575917)) (node (lf 141302345474265) (lf 108862791794726) (lf 141302345474265) (lf 141302345474265)) (lf 3457359)) (node (node (lf 990878240020267148) (lf 1008900880974053420) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217785703672605851654) (lf 1130517868967493702) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503777959) (lf 7305658340891777351716) (lf 15503777959) (lf 15503777959)) (lf 100059182293016)) (node (node (lf 59926403915789) (lf 8265096213702441074752) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309182611) (lf 891789696731316236) (lf 16309182611) (lf 16309182611)) (node (lf 1085498367919587536) (lf 972891874627551280) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 95668450951214)) (node (node (lf 9002839869819446395028) (lf 1130522263255973902) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288921) (lf 7231952420594004721684) (lf 6510288921) (lf 6510288921)) (node (lf 3244303) (lf 9003074065242245660740) (lf 3244303) (lf 3244303)) (lf 16107044931))) (node (node (node (lf 46731190542357) (lf 117658213859356) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362592311) (lf 1044926383417786406) (lf 4362592311) (lf 4362592311)) (node (lf 1990887) (lf 2097200) (lf 1990887) (lf 1990887)) (lf 3359067)) (node (node (lf 417827) (lf 100067235512366) (lf 417827) (lf 417827)) (node (lf 57730333810761) (lf 1130534362313244752) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315693645) (lf 8560262117887677497380) (lf 7315693645) (lf 7315693645)) (lf 89620667236380)) (node (node (lf 26941189316623) (lf 123151745400908) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704470204565) (lf 1153055654421626892) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416484532) (lf 140753461166128) (lf 134706416484532) (lf 134706416484532)) (lf 98966985883700)) (node (node (lf 135802102669463) (lf 1130512368053829652) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810635) (lf 1153055654958497812) (lf 1810635) (lf 1810635)) (node (lf 3227941) (lf 1153049061244076102) (lf 3227941) (lf 3227941)) (lf 954858784151683096))))) (node (node (node (node (node (lf 1335435) (lf 1008905279020367896) (lf 1335435) (lf 1335435)) (node (lf 9076653869361651826838) (lf 137998776008726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 107762206408726) (lf 2056415) (lf 2056415)) (node (lf 3260711) (lf 1153056757825585222) (lf 3260711) (lf 3260711))) (node (node (lf 117108525670547) (lf 774706002561171486) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228243487) (lf 1130534359494672422) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 129754720993336) (lf 1925283) (lf 1925283)) (lf 3318163)) (node (node (lf 1351717) (lf 11677532206) (lf 1351717) (lf 1351717)) (node (lf 128656485138570) (lf 1130533263338471512) (lf 128656485138570) (lf 128656485138570)) (node (lf 131957302051044) (lf 828753594659766310) (lf 131957302051044) (lf 131957302051044)) (lf 85767142006812)) (node (node (lf 131403384938639) (lf 14362001484) (lf 131403384938639) (lf 131403384938639)) (node (lf 9003002017000365523092) (lf 107761669537806) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986798647) (lf 1153029269094957112) (lf 7986798647) (lf 7986798647)) (lf 12080144436))) (node (node (node (lf 4765048839) (lf 622616) (lf 4765048839) (lf 4765048839)) (node (lf 12953526453) (lf 16845930564) (lf 12953526453) (lf 12953526453)) (node (lf 6241755165) (lf 7674728322658879438870) (lf 6241755165) (lf 6241755165)) (node (lf 3359035) (lf 1153055658985029712) (lf 3359035) (lf 3359035))) (node (node (lf 118208171532435) (lf 10603839518) (lf 118208171532435) (lf 118208171532435)) (node (lf 1153027620231151800) (lf 134150821412912) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15638241445) (lf 134153707094086) (lf 15638241445) (lf 15638241445)) (lf 3211631)) (node (node (lf 10847144912192639614982) (lf 954862082686779444) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43435743043599) (lf 140754334629998) (lf 43435743043599) (lf 43435743043599)) (node (lf 131957436268718) (lf 8560226090190170095654) (lf 131957436268718) (lf 131957436268718)) (lf 1008893184392585246)) (node (node (lf 3691421747) (lf 1130484879725854732) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 972855590743572494) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852597305) (lf 1153052358839484472) (lf 7852597305) (lf 7852597305)) (lf 13086867528))) (node (node (node (lf 94568470126730) (lf 6420241642551826022428) (lf 94568470126730) (lf 94568470126730)) (node (lf 1564827) (lf 2097307) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 108862657576996) (lf 1843297) (lf 1843297)) (node (lf 3293511) (lf 9076897090125446414440) (lf 3293511) (lf 3293511))) (node (node (lf 253979) (lf 8855256905078282829868) (lf 253979) (lf 253979)) (node (lf 97926681115943860034904130) (lf 1044942876092203076) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7986798631) (lf 130857453863016) (lf 7986798631) (lf 7986798631)) (lf 3473789)) (node (node (lf 90068884478223274941366282) (lf 12214403126) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12396716473473078771784) (lf 129751768203276) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 132507192107241) (lf 972885277557686320) (lf 132507192107241) (lf 132507192107241)) (lf 954857684640227372)) (node (node (lf 93091568025198314593337364) (lf 1071941932861472780) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510288983) (lf 101165002326036) (lf 6510288983) (lf 6510288983)) (node (lf 17248813248) (lf 8560262135479863541828) (lf 17248813248) (lf 17248813248)) (lf 639043))) (node (node (node (lf 1543675923) (lf 10469572636) (lf 1543675923) (lf 1543675923)) (node (lf 499765) (lf 1130534359360454692) (lf 499765) (lf 499765)) (node (lf 1153045214564942040) (lf 135251071254566) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195219)) (node (node (lf 10551816850382935736334) (lf 8855392013067104190508) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 126458200121538) (lf 1130533262130511942) (lf 126458200121538) (lf 126458200121538)) (node (lf 16175145189) (lf 1098968476816900132) (lf 16175145189) (lf 16175145189)) (lf 116561319460888)) (node (node (lf 130303739076749) (lf 131948912148552) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762089264516544363790356) (lf 8707691942095406694412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443662547) (lf 1107999865461932080) (lf 16443662547) (lf 16443662547)) (lf 95668451000366)) (node (node (lf 65424767508519) (lf 1130533258372415502) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564376788) (lf 8560172037099036901396) (lf 14564376788) (lf 14564376788)) (node (lf 3375389) (lf 8707800060372300988486) (lf 3375389) (lf 3375389)) (lf 1008892084880637976)))) (node (node (node (node (lf 106663500726410) (lf 954863182198259736) (lf 106663500726410) (lf 106663500726410)) (node (lf 31339772813337) (lf 1130522263792844822) (lf 31339772813337) (lf 31339772813337)) (node (lf 2056395) (lf 127553416003606) (lf 2056395) (lf 2056395)) (node (lf 3457325) (lf 9002983999846767853648) (lf 3457325) (lf 3457325))) (node (node (lf 116558702747794) (lf 95668115193886) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819292335) (lf 138001057775664) (lf 12819292335) (lf 12819292335)) (node (lf 1876069) (lf 114362363281476) (lf 1876069) (lf 1876069)) (lf 3473761)) (node (node (lf 88255274414894044026257412) (lf 1080959575597367342) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535388872717) (lf 1130533264412213352) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307833233580) (lf 1107976775717486630) (lf 130307833233580) (lf 130307833233580)) (lf 1080953531236483100)) (node (node (lf 1071961176664260750) (lf 1080980466318344270) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 48934106488855) (lf 127552879132686) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259766) (lf 7969930289725995352120) (lf 135805928259766) (lf 135805928259766)) (lf 12214362166))) (node (node (node (lf 11476787339) (lf 963886874261880856) (lf 11476787339) (lf 11476787339)) (node (lf 499739) (lf 16846028880) (lf 499739) (lf 499739)) (node (lf 14832803997) (lf 7674737329858134196246) (lf 14832803997) (lf 14832803997)) (node (lf 3375425) (lf 9076843038133824847960) (lf 3375425) (lf 3375425))) (node (node (lf 117658348609682) (lf 131951999451166) (lf 117658348609682) (lf 117658348609682)) (node (lf 1597507) (lf 1130512370469748792) (lf 1597507) (lf 1597507)) (node (lf 16443547845) (lf 127557308317776) (lf 16443547845) (lf 16443547845)) (lf 3457393)) (node (node (lf 1035927981531652258) (lf 1080962874132234292) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 100948774286038799349235726) (lf 1152999579327774732) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946281) (lf 8707836071577133973542) (lf 62129856946281) (lf 62129856946281)) (lf 783720904101576748)) (node (node (lf 16308936883) (lf 1130493675819008012) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 7969876223440722624526) (lf 135804250415255) (lf 135804250415255)) (node (lf 1693418338862694456) (lf 7969885260326791331908) (lf 1693418338862694456) (lf 1693418338862694456)) (lf 1335368))) (node (node (node (lf 43433863667727) (lf 94568469331996) (lf 43433863667727) (lf 43433863667727)) (node (lf 2056371) (lf 90170355744804) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 129753378816036) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3457353)) (node (node (lf 1269907) (lf 8855301941074556616748) (lf 1269907) (lf 1269907)) (node (lf 125358554259650) (lf 1071964473856475204) (lf 125358554259650) (lf 125358554259650)) (node (lf 15638257863) (lf 135255768875116) (lf 15638257863) (lf 15638257863)) (lf 123158389325859)) (node (node (lf 11745452171) (lf 117659958689846) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 7305649320498383061004) (lf 1728595) (lf 1728595)) (node (lf 132507192074449) (lf 140750642249776) (lf 132507192074449) (lf 132507192074449)) (lf 1080958476085649452)) (node (node (lf 101716973625493) (lf 10403037198) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 127553281785876) (lf 5973401625) (lf 5973401625)) (node (lf 3260675) (lf 9076770969544670511172) (lf 3260675) (lf 3260675)) (lf 14227767363))) (node (node (node (lf 12013723795) (lf 1080949679992700956) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 1130504672680280102) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 13959299120) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3424597)) (node (node (lf 855771350710796430) (lf 8855446056262632734764) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 57729259987013) (lf 1130538759688732742) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726091) (lf 8707691955289546227748) (lf 15906726091) (lf 15906726091)) (lf 1335320)) (node (node (lf 1062952877763674252) (lf 1008922871206674504) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 134704738771155) (lf 8707754992490189996044) (lf 134704738771155) (lf 134704738771155)) (node (lf 958579) (lf 140751984590896) (lf 958579) (lf 958579)) (lf 11678277678)) (node (node (lf 93694038668630720082395158) (lf 140747018035214) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 8560226080294565445652) (lf 761931) (lf 761931)) (node (lf 3522845) (lf 8707836089169320017990) (lf 3522845) (lf 3522845)) (lf 1080950779503951896)))) (node (node (node (node (lf 2483200005) (lf 1008911876090232856) (lf 2483200005) (lf 2483200005)) (node (lf 3825655833) (lf 11007123492) (lf 3825655833) (lf 3825655833)) (node (lf 6510321749) (lf 6789140491931134230550) (lf 6510321749) (lf 6510321749)) (node (lf 3211569) (lf 8781695128555888640080) (lf 3211569) (lf 3211569))) (node (node (lf 1237015) (lf 8855256897381701435422) (lf 1237015) (lf 1237015)) (node (lf 11806208975238779568176) (lf 138001997414448) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315693637) (lf 130855037943876) (lf 7315693637) (lf 7315693637)) (lf 3260771)) (node (node (lf 125906229502117) (lf 117659421818926) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344237589254090412032012) (lf 1130537662458789992) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 61029808201775) (lf 1153022670817132582) (lf 61029808201775) (lf 61029808201775)) (lf 13087506460)) (node (node (lf 62126769446959) (lf 16107044942) (lf 62126769446959) (lf 62126769446959)) (node (lf 65426781003799) (lf 6789140487533087719438) (lf 65426781003799) (lf 65426781003799)) (node (lf 1112522164304265398) (lf 8560262128882793775160) (lf 1112522164304265398) (lf 1112522164304265398)) (lf 12886237248))) (node (node (node (lf 42333143932939) (lf 1008923970718318616) (lf 42333143932939) (lf 42333143932939)) (node (lf 11584834534455200006170) (lf 15570526312) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 6510338079) (lf 9076843001849941131286) (lf 6510338079) (lf 6510338079)) (node (lf 3522881) (lf 9076870059731589120088) (lf 3522881) (lf 3522881))) (node (node (lf 48929945346069) (lf 7895990184446622285868) (lf 48929945346069) (lf 48929945346069)) (node (lf 680003) (lf 1130534360702631992) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 17181573200) (lf 1892455) (lf 1892455)) (lf 3449251)) (node (node (lf 1908903) (lf 8265096207105371308084) (lf 1908903) (lf 1908903)) (node (lf 53331750412365) (lf 7305577262904345001996) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856913457) (lf 1153051258119880742) (lf 62129856913457) (lf 62129856913457)) (lf 864785690750451747)) (node (node (lf 1482805) (lf 882790748511567884) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 8707836058382994440206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 208914994790492) (lf 9076689904751377694788) (lf 208914994790492) (lf 208914994790492)) (lf 116553870311491))) (node (node (node (lf 11745222795) (lf 810733699665920028) (lf 11745222795) (lf 11745222795)) (node (lf 9224227824150015983770) (lf 1130511269615927332) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 141302345490649) (lf 17181212708) (lf 141302345490649) (lf 141302345490649)) (lf 3490125)) (node (node (lf 10478164998020038606860) (lf 11543314476) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1630279) (lf 140750642962500) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 135256305746036) (lf 16040911015) (lf 16040911015)) (lf 95668450738200)) (node (node (lf 26941055082509) (lf 105558351380544) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916691) (lf 1153012773467504652) (lf 14295916691) (lf 14295916691)) (node (lf 141303419347153) (lf 1062958370958917680) (lf 141303419347153) (lf 141303419347153)) (lf 13087637548)) (node (node (lf 6936804533563976614036) (lf 882790748645785614) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48933972287513) (lf 891794094777827348) (lf 48933972287513) (lf 48933972287513)) (node (lf 3514795) (lf 9003056050843736145988) (lf 3514795) (lf 3514795)) (lf 14362894422))) (node (node (node (lf 15944596496403) (lf 8265096193911231774748) (lf 15944596496403) (lf 15944596496403)) (node (lf 12685058205) (lf 1130512369261789222) (lf 12685058205) (lf 12685058205)) (node (lf 1876163) (lf 15972810800) (lf 1876163) (lf 1876163)) (lf 3424599)) (node (node (lf 303139) (lf 98967723868206) (lf 303139) (lf 303139)) (node (lf 48933703852101) (lf 1062963868517138459) (lf 48933703852101) (lf 48933703852101)) (node (lf 7584194637) (lf 8707745998485074772004) (lf 7584194637) (lf 7584194637)) (lf 783715955829489692)) (node (node (lf 26941189349415) (lf 14362001480) (lf 26941189349415) (lf 26941189349415)) (node (lf 119311307415701) (lf 8707836057283482812428) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 1071986461069115440) (lf 7852433461) (lf 7852433461)) (lf 864790095440904244)) (node (node (lf 105015777091751) (lf 137998641790996) (lf 105015777091751) (lf 105015777091751)) (node (lf 12765570287955020955674) (lf 1153049057888632852) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3473695) (lf 8707908146763358076998) (lf 3473695) (lf 3473695)) (lf 11543085080)))) (node (node (node (node (lf 2617368583) (lf 123151745351704) (lf 2617368583) (lf 2617368583)) (node (lf 4362543129) (lf 2056240) (lf 4362543129) (lf 4362543129)) (node (lf 6241820749) (lf 936831191234248726) (lf 6241820749) (lf 6241820749)) (node (lf 3424565) (lf 8781713142954398154832) (lf 3424565) (lf 3424565))) (node (node (lf 47830836371475) (lf 10603790366) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187618913452080) (lf 138004279394352) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 6778560549) (lf 118760544075846) (lf 6778560549) (lf 6778560549)) (lf 3309929)) (node (node (lf 56628540203047) (lf 8264961099116549947444) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114897932) (lf 1130537662727225452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507192058031) (lf 8560172046994641551398) (lf 132507192058031) (lf 132507192058031)) (lf 86866519416862)) (node (node (lf 11216124835161333678124) (lf 123159664394326) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103367511432038939215151126) (lf 7969741115451901263886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986815065) (lf 9003056044246666379320) (lf 7986815065) (lf 7986815065)) (lf 5100863555))) (node (node (node (lf 10537246859) (lf 16107044888) (lf 10537246859) (lf 10537246859)) (node (lf 1548443) (lf 16846274670) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 91270471270436) (lf 15101321431) (lf 15101321431)) (node (lf 3227973) (lf 1153056759033544792) (lf 3227973) (lf 3227973))) (node (node (lf 10330573028832560988180) (lf 7822230229749414133804) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1728707) (lf 1130512371275055172) (lf 1728707) (lf 1728707)) (node (lf 7047274535) (lf 134154915053656) (lf 7047274535) (lf 7047274535)) (lf 3375485)) (node (node (lf 1908921) (lf 131953475846196) (lf 1908921) (lf 1908921)) (node (lf 62128917192783) (lf 107761535320076) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722499121) (lf 1107986671322202160) (lf 62129722499121) (lf 62129722499121)) (lf 94568939356204)) (node (node (lf 64325255864357) (lf 1130517865075179532) (lf 64325255864357) (lf 64325255864357)) (node (lf 1777753) (lf 1153052356020912142) (lf 1777753) (lf 1777753)) (node (lf 1711431637323710524) (lf 8707800059272789360708) (lf 1711431637323710524) (lf 1711431637323710524)) (lf 131954482479180))) (node (node (node (lf 14026924173) (lf 100066027552796) (lf 14026924173) (lf 14026924173)) (node (lf 4362575901) (lf 1044925283906158628) (lf 4362575901) (lf 4362575901)) (node (lf 141302345474257) (lf 114360350015526) (lf 141302345474257) (lf 141302345474257)) (lf 3539279)) (node (node (lf 990895282651873428) (lf 1080958476085723180) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 98531217821732469624815622) (lf 1130522267014070342) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908841) (lf 8781397866791225835556) (lf 1908841) (lf 1908841)) (lf 100066497314840)) (node (node (lf 90673421238059478307651596) (lf 116561118134336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1744981) (lf 972854491231944716) (lf 1744981) (lf 1744981)) (node (lf 1153054011731804368) (lf 1044949469739221040) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 95662344003630)) (node (node (lf 9002857884217955877012) (lf 1044920335231418382) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 5973286937) (lf 7305739396888977145876) (lf 5973286937) (lf 5973286937)) (node (lf 3326223) (lf 1153051260133146692) (lf 3326223) (lf 3326223)) (lf 711654505045000216))) (node (node (node (lf 46732801155093) (lf 123155772080156) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362592303) (lf 1130531060959739942) (lf 4362592303) (lf 4362592303)) (node (lf 1892547) (lf 107764488110136) (lf 1892547) (lf 1892547)) (lf 3391835)) (node (node (lf 1351843) (lf 8265006131814288850990) (lf 1351843) (lf 1351843)) (node (lf 99135754527527676485877828) (lf 1130537660848177232) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315497005) (lf 8707836070477622345764) (lf 7315497005) (lf 7315497005)) (lf 85766739353628)) (node (node (lf 61026184060967) (lf 131948912164940) (lf 61026184060967) (lf 61026184060967)) (node (lf 9003002018649834406084) (lf 82472901722126) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 1108019656671526960) (lf 1103514964915290292) (lf 1103514964915290292)) (lf 954862087988478004)) (node (node (lf 135801968320663) (lf 1044920335634071572) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056413) (lf 90170020102166) (lf 2056413) (lf 2056413)) (node (lf 3309861) (lf 8781713137456840015942) (lf 3309861) (lf 3309861)) (lf 11677319192))))))
set_option maxRecDepth 524288 in
private def p22293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d4e1aa83b482e714b4290416d82da08f40b94f3389aa0b92170c2bb05c112ae25582d29cdb0a3c7364f15836e0242305c62d0c1507ce0f982569def134c2c64e5f81f205fc29b8ef68cef3bd4271439f87ee19dc1cf466d9cbe138a170c4d905c10dee361866c86e30dec1b842cb85620b2a093c0f9024d301607c84bf1e6507fe08081ff1e291a0607c8c048cef19dc35b86809ea300b42094f4f892612e429b84e29e9b136c2c64f4b89da141a7a4c53d09c5028e01180a29e8f0cac27585330a351a8635e86a08d531acc3544f4582b6125c18985009de703e47794f438a36182c31686ac9e8312941bb82d48c4f1b343138236978f133c5e34f3f894213b42a3850a9e7b130419582dc871307947914385870a0fec1c444c5804e131279dc42f01b93bce09281a10c033bcc3004f39847a062279bc4750b193cd6144820104760a92799c1e5024d0b4e15c82d283fb0ebc0fe80b2898b131478e8f0181f23c02280c4eb0a013cc623f8481001d3cbe0fa82569e3b3c743234f01898e3c02796c54709961492795c5470a493ca62a685269e4f17a42f94f258a9a13a2791c0f90992049a790c52d09d13b6e1bb8eda9e3f05d402d44c5856613141c682de9e3b1a1c3044edd89a6165c1d4c4830a550e8e1d483a30825397e321869a980b05fc09243bd890615e21ddc3bb08060ef2303c4af06ea0b52103c2b91cbd07860f681e0840b081412182068bc703dc76e41e181f20782028c0f902fa049402885dd8c0a1acc2ee41e1897e008c09340a381f2019c05a81e5024e028c30386ab0bc507760f0823b03b92f36215843f08c90b861d582e0978f12942744bc199b2315c0e18bd487df0a0421b83ee8b0316045e68c85016a30322c0c581178e02e45e04581817602dc602457d80d20232288c58108ea15f2286c51108e61432360c6c70c1f1ac4307437186e2104a308c1850d821b0c3084f1b89da148a2b2c5650af504be1488293025d3c6614782009e2f01a40574d6388e211cc29145958116076a2c8c59108fa16526b0cd611ac614bc6af4e77819a39dc2094f0d810e3c3278ac4db025d3c4e1458eb69e2309140b5446d847a0914154446b88da0fe423546258d6e1892787c58910253c3621780de9e17163c2c681ff076d3c260fe83b681c3032c0704f078516148a782c1030296003a781ce5101193c060f381269dff0a2c1524da989920b7615982dc9b3b36a42d385a51b3936a66d485ab1c753bf626a85209df70acc01382de9b2f16742cd8d969df3040426b848c8c331acc30c4ef789c6049477ac5290d353bce35d86148cc3190c3304ef182920622500cab9037a2802777c3651ddb1b14337c6b70cdd0b5615c82d48ad312342d9856908253bae07b8ea5021d3ba613f82969dcf097c14c46b58d8a16bc2e9c5d30d693b9620d85b685930ac41644b358026006c59a46438d76190a085c0f702153b8e26584e88acf16cc2b34ee18562124c17c82c89dbf176c2fe45678ace104a76ec1bd092a005c0864edb80d2023a1f7c3ef08993b660638285013203a276bc0c7050e013c0754e1b84fe386a76ac26b09fe16f21f7c29b063f1a44349863481e70334079431986320fbc18f42ad9d5217d2155c2ad04720aaa769c4f1060d179635b85e485d30aec1d984d905d13b1e24a810a9a2b0aec76341b38366095a173c2bb099e0b9a689cd130b3e3452699c5ab0b4234ca70dc2610535365670d8d8f1b22167c6ca4e1b9da638242d18e1a9da716ac2d08e109da301a405842e385760b8a767c2b91d9b03fc00742cf89560b3a4f5c14902d127a64f589e908253b2e25982d28c831a1c32045fb8d7a17ea171c3ad05c53b2626782e49d8f0eb4173403381a200ca760c2bb05c50b9615d82e489bb135426e818a9d770aec76045f19d7617c2762c32f0bef17542fb4ec3865e196435f4ec189ba0b9275fc101025d3af603480ac9d771b343444eb9810e003a75bc149031d3ad615d82e89d673aac2274eb1857613741744eaf84e60aa22edc6b30bb53a9e0658ea68cb31b3432c45e18d561782351c6b30d453ab62b285788c7b1af431e465d8bd21a2a2eac5d50cb93aae72c868a8cf71a4c33d4ea98ba619da753c27301c13a9632086870bfd3a8e1388e829d43187c35b85ea9d3f18f435e869c9d3b15d413385ba9d3713b42844e998c3e1adc3624e978292062a74ac4cd09d125c61ec89709d2711f424185209d2311c42398520838b06940e24e8f853e1b22746c03509e63a0a745c4d30b1d1abe2ea86ae9cdf09a47374e899cb23a02743c27105493a061328e809d0b040c08282569d0705240b74e81885215d42dd4e7f9cce0a6273ec6310bd31b0c2f44e7b9cce0a5a73cc11104ea05a273bc07101e51876361861c9ceb0af415f84129ce7069c0e34e7180ea15b41c14e6f885213e42de4e6d835639ae0a4827504ad39a6062842901a9399e72c86309ccb038406e82770121398e21485ba9cc3128c2744e5f895e0b5231bc5f90a531aec30045278a4e11ec29445d98bb218da309c5d90c253976034800e81eb033407a4e5b86aa0e0a72cc6c30d81395e3178e558d9a17c2729c03502dd394611385ed84de0a922ebc27502d50a7e2eb85ec81bf032c06f429d853e08ac14e4e4f818a107412f80d488a7031c21b828101d1114622983ed08a1) (q (ReplayFast.packedGroup 6 0xc0c4b582c3131d21ce439830311e63dcc4bd487391c6263c43984ff04d63e227c8c5731cc53e3e04580de9f1b25c47c5c2270555241648982c312093e2621285730b7e1b1c32a831b06320c0c161896a9f0f0a2c154436f86de104a4b8c97113193e162168cf49f0702740f84971932e23cc49f826b09fe1094181833312e215d42df86c70caa3dde7bb831a990b069c313497184d613fc2128333085a09cc07080350636195436385750b7d20ae21f882a90cb0164359482b87c2119a32fc059031d184e309865e8b5b16b42e986c48fd31fa42308f7e8fd30a247bc8333044a0a941388273131a20ac3f48c85043a24fa415c8650fd1202626c82e48fd31094404882b0fea1fa474e830309fe25c2316c62d0d9121961ef8967084a2192494c6c50ba616c2432c92910ca3e061338e9d00f61b2414f80d49eff08941554f7d860e104a4bac4ff1daa25c601d88398d8e195418d4833808a0382410c83910420f54419483987be25c22b3c56710420f2c41c4567879e0f7c4ba402f9efa05bc0b6802f029a12c412883070ace15ea7bec4a90af63dee24185069ef30a2411085ec9eef00ec4404f75825206227b9c4ff084a3b54363865506360c5401d82c310f125fe2168ea690e7238c4bf803b10e53dc621680e09edf127c7ac4ddd894612946ee4f6d8992049244ec36311393dae29685269ed309cc1524ebf893e3afa7b3c44301e90ec61d88eb49ecb12547ac4f63892a12e429b8f411eb10e961d283a108253d861bb82d08cdb12e429a83210cd93d7e24e8f588d03130c3404f5d837e12740864f5b8a820bcc271466d8cda0b7274fc2c91d3e138a7acc01302ae042a7a4c02303ca049a7a3c47105c93d1613a8e829e8317ec34e84e2868f0c8c1a34f2589963c9278ec271054a3c56122816e9d7f006c165810d06be3c525c0c4bf1701188e31181f08d331324013817f06421a62676c4bd05e60b74321869b19d9061e0c384d71d7d2e5e5cb89449e170a241534ef5889a18ac3454ee38356075a769c47b0a0d3b1e14682a89ccb0dfc0484d338bd2393a689c23d01c107d60fa80b0980b008c60246cd803e1b325c0cc3f0a822e02044c08900e5251600a8ee2913b126c16548939126227404c89449127027404d889299db33b42714cf982fa0492104c239041117760be85dc99eb09cc06f4cf3851a03ba676c48f05a524360d6807291f7243405088fa99d7311c1758c448cc7198c31f420786fa081a674c4a505a5337652c8a5b082531461258208988717443044b979d3e1a0a5c0cef50d051a5e67a8cf905f233ca322c6450d2e04fc6214697989219147608c5119d21a5c09a8b97064633aa34bcec118921a5c1918b80973300b4769469799f22e6466e8ce50d2e12fc61f85290d36138c341849119e612ac67d4ce99d82344c09a8b9719da33ac67180210a8212f416e86430d36138c341848f05a633a2689cec11d8d31466998c48903b0f1c1ee881c987f007c0be84bf02491a0e24984e28cc3135475a4347897a150416e8661068d19166248ec10c8a1a0c68949339e3a3c8a341c137041631245c08c47188230fc010832302fa1324732812505d6181462286a90c0e3d0425581dd18a62f0c62781c10a7e1a0c4998c510a9a315a689cc490c8a3b045c08d13188e0c8c732c1371d8d19167608d330c8a3992771c30f1dc119165c08c4706461912699cec11a6533d617982eb19e93b1e5c08c47187e3104626c021099205f434cc6991b5119165c08c4d188e310401084bd0a821912732cc4b0b56313272fc2d3070d365e14782029a6731341798c469a27312c1788c46973700fc00746cd9eb213240be86988d873a4477146bd9d263bda35dc5c105551ade14886b3888203d2358c42d04ee038206ec42d01b91aae19183211735177602985dd02491a66324860b0249191616e86450cc60d1c22383e88d2f33942a08cf88bc31784001469389b63c2a028c01f00a11a460658e648d0f12fc72f468589223d22341c4c11e8d19fe6998d128cfb14cc7a24389804e0e22335c5991b2d18e607b8ec681ab031406a40e7818e039a075c0c701d5042607b8108821f03dc087410d81ee043206bc0c501ad036606280d8858f0ac416342cd85620b32076c0c701d903a606380e8824303e409042df85660b7a092c0f90249048e07c81228bdf18e42f746658d26199232bc6930d2118b634986568bbf18b42ef461b8d0e186a2e8c6870ba1191e34386468cab1ac432a464f8d62193a326c6b70c99187e35b861e8c571b0c31545cf8d86173a328c6c30ca1199e36686668c431b34310460d8d561832331c6b30cc50d4e35e83528c531aec314446f8d3211ba334c69708dd0fde34283f68ccf19f41fb46658d060fda315c67f07ed0d4e33383528c5319941a9461b8cd60d4a306c66906a508de31582368b9f18a411b41a98c3606a20a3c60d028d000e2e780028ba317440014f598992009c19182dc9e77032c79d4f3d80423cf25e6c3e117993c8e0138f22825f04040974da9804e36a259ac01716693b4e15e8ed29daf10f476b4f5785163a1a167c2b9059d01ce06780728ad716cc2b54307857a0c1a06dc0cb01b5037606580dc81c7032c071411981fe0462168c2b905a103c606680f081df03340774e6384da398a765c2b91d953d5612582450405) (ReplayFast.packedGroup 6 0x104406780d11fb21c6c58d817f150204047e9800e8e373f6406880cd00b6033c068840d0202003c15c871a882310447eb89c28823055c0ad8a62881b10340c0817d150910362088409080210344ea89bd82fe27a24d9c0d1019a016a16ec23f04a205bc55082dd1365030e11f825102de030c55089b30f420b76527815d019e03443a1831305ba2a423d0c9b31542033c06880ff1d9e003c54882bb06262a543d082ef027a2a72198ca7102fa275a061c0c3047e09440b78ad7019e0344198815902b626b407f8ecf001e26dc15d89bb15ca1cf44de8b0d85d61e82572c15b136209441238061031226940be84ff0ec90cc611f825102de2b5c06183090e620cc24f2c28105311d0e06780d10e7e1d04007473d8e7a0c4418689b68e7b26f41898ac08e63033c06880610e86003c3a287410e621cf23a1c7430e7e1cec398c33514590cc612880cf048e034406681891fb21c6c00787430e320cc439f471b819a1d143a0871b0663013c4eb831313490c2606880cf05bb0ae4007847905a5030e11f825102de2b5c06780d10186003c23c82dd05a62b2a16eca8101fe298c4e184811ede17e429482dd05ca2b9216ec0d1019a132401382dc818708fc128816f15ae2a044e1851301a2033415c82bb15962b9400a84c9004e030c5318157093e042c18485f88187030c09e8b0c861314a416eccf9024a3c7c4f240c395020aec572802709920ae4565801504a2030c065824705de124c7ef86410c8e0b2c164894505ba0b7c20f830906a210e4315865b066201240be81890df200ec3984fdf8992182434f8c3f1eb6279457cc06115f12b5e06780d10202003c56b89c31fbe04cc5314fdf82ae3f4e7e9813716193f4e15d8ae505723f4c5654ad785720aec7ee815909321d0456b89b71376006c7ef89c10a7a12f41778fe19e8218e27efc2b902b21d0456b89b7061a3f7c4de4ad782b20ae4189831115822b5c5638fdf8a9e13dc3a84ad782b20ae429e87510aa22b5a7eec2b91fba056c3a08313026629527eec13313593f5611f825102de270c4d98fd51fb7271c4e18491047e09440b789b3019e091c06889b1031605fc7ec8159135a03fc767800f136e0aec4dd802705de1a1a7ecc0cf01a21cc4397800e9fab033c0688101001e0ae44db81331faa3f5e0ac89ac9fab0aec4dd8fd385de1cf27e8c03b01ad3f3e2da84f108253f3621780310056104c12080e09f9710744b84fc9814e003a7e3c14f031d3f161488443015603ca7e1c43312c13f0619785d50cf13efe0758fbd8be211327d3c437113520de1ed83cb106d3a6e2a58e9a907313bc1834191884a20e47d3418d832209140c64ed588323b521b8c41906e23b527ddc3510ccd199633285bc9eab3d540c54fb988363a72039c35b00e53e767ce86c49f6f10f44b646138b860aaa0c2c04f030a184c198486580ea21927dac4250b791ad635a8e629f6700d47d741bb845a07ba06cc1bb01b13ec67d38e8f01b120ae215882a9f5f01d406d4fad8252062a7d5c41707a211227d4c3d106d1057e0a2819502bd3e9e27f84250b7d3e962128ed49f4701d41b34fa186060c6a7cfc43f08d13e7633783689f37174423745038a0a140c2464f998d963e427bbc5751eed3e5e11282a49f2b010400746658cca1b2273dce7b0b753e4e2bb81c69f1b0a5c7c4ce670b7918b631683149ef70c0c18a4f77834e071e13381c69ee718942fa4f11895e0b4a6c1c2791b053a661ab80728ce717bc3394d83885a20ca0e3c1c70c3e1b142dd499d84da10a44cbc4f30b79263e08881d8918f09c47c348658ada076a410c46b005f0d2c01747f586060cc23f4c4751ef5159e2b98575124d0dc6364865708910d3e2108e9c81db0a4c432402f805e117c215845b1042330a017c7f504e21fa4199883306e2159c076846108b20d3c49f898d1102254c4cb88af04ce069c74e82110aea0c0c14686c50d8e1acc30f865500be00bc0e388c700ea02041c2899c869f031c2b3893f131a22044a9899704ce069c74e8303087a08442ba86bf0d8a1b1c333861f0caa0d3c0e388c700ea02041c0899c81db0dc43fa827110661fa41998f871d8e0aa413d893f131a22044bd8953132e246c4578303009e03b44d0882b133a14442ba8081012a2f42076c43d01420b6476280ec92e301ec06a48f38942141c328c47b09d1159e212842910dd0e6e74c81c686e33e2c4c687f504e220cc19987e908c211641b8899706061094440899d12f60b0c1ea85731cc61b1c32a88c719210dc64cb89530606109413888331102031413686510cea0dc42b68e630d7e1b1c3648655053e231c1cd8381069e0d54333843913410e6e03a80d486e30c0c212839b1d96231c32a86c70b7a13cc0b6816b0082092c1288253029a0c1c1b881de873725ec1bf834f06aa159c4d0843905b216241cd4651860610943288e5911e6231c73184390ada26841aa837e92d73c4415248c78582231c279831491e739643288425018a09b4731862b0b7a15b41a784f306fe231e1608ecb062e00d40b647f58fd20ccc4b88f8d08c2117c28687f5131921ce21085730b751fd613784250fea3e3c4798ed50d8e19544cb84ff084a0c0c7bb47f590e6038406f803505a220844b588c711aa239c3fa82c30ae6085c6e681d11b0525ae21284ff1daa372436386550636))) (q (ReplayFast.packedGroup 6 0x6b40074b118c6239644d841af835e095a2c9c47508e2164a0b8c17103bd2c3635185fc9607095c742814d0919045e08b816c95f31aac76c4ae9887a03aa0e4c1c904ad038e04580e2839f073c0b649df885e277a572c27d1cfd2b862ec829895b70a040754ad78522095a52ac27714a92b3e27b8fb482e3092c0b84acb84ee037a563c275022e147e0a4816a8a3b147428f848c9583032c7e64abd882e3ea2336c2f30cd929f625e8f5a94eb0be45cb4a7185f22e0241bc3df106d25c61328970931f09d44c741f580de07d240ec3db1039298e00f8cf88c370adc30d4629856e18a2306c2b70c190d4e15b8352835303f40d4414781f6051a501c269140526b613689ac8f43134c3d04a5f804e3db252cc4a11bb9227600c889c876313541d8483384f220ca52ac42f1f1d292e14686b294770cac29984c1030213ac28d4a379b3a16642d0859f1b3528ce20c8345089d280e2138fd093ff109c14c8e7d1fa127a620e826507ba113432e8fca93bf037c070802b1d71219613684290bd2396406a88651cc52766210807d04da03524ebc12b0a3e3a5a4e9c2750196011473683ff01c5273e04c8452939b10cc20e844c938f091411c816a810700a40088082938710ec04d80e8938311044ddc5c108d126de1478f7487ef0c0c20f83f69367092c11d811102d526c61308872935b10a406b451989d614624d4c43906a23f041ce48fb8c7a17ec75f47a78036127c16547a3836e144233bc677024910265128a3305da28a2200c40108111da604c8a02881323ec51d89a9095610245148a2d0f460c8c3b489ce8f47033c06887a30f4e003a204c40915b60bbc56049a980c6030a47dc8fb146d269600d849f021523ee51d88fb0942293c27448fb9476154c523488d89260b223d0c4ed0a92148a3c9ceb30b791da602e80c28ecf060c19588fb11191d9606780d11d991d8e214826d0b791d8676b86ab9cae0a622f0c4290b790d1e1798346881b3d94126c71b0339020e2f08082848f006c24f86ab1edd030e06780d1018611dc23c800e8187030c1268251019e08fc0688763001e12141238555027a2b2a123c0d1019e1d8c007848501860934123850b0aae291a123c0d1019e1d8c00782bb149e030c12684ab143a094411f824702a605a40998765081a2af4538876703162b3c030817f0ec2275a3b2c251048e1d9415d8ae114fa0944123818b162201840bf89df0ec30cac3b4440d85760944123879303160184206876105de29d44ec8ae9082330fc29b860108211e4e527876784a2091c3b2c54b00c2062478d45dd803e17723b1c0c3049a2874128823f0196091c07f8101090e05a42858e9b0aae062c030840d1fb21bdc3b1803b13991cc63d08a248d573a9416446419eca12547a0440985e60be455e424d849a040411f8251026605a406180cf01a2003c198c477090a143a126c331081209347998a28866309445728a2d143a030c12381890d561cc4206875d0eca1d9c7b285ff0c8212ac4a283308ecf277c0be8a7c8ecb292c0be89d28ebb13b47964731943a1aac12382510312093411f8ae502d21cc4240872f02ae0b9452c4731849a033c0688ad7001d1aae12689bb0803293c172424d945a287412880cf048e03442008731031209344d889a5064605f43b3800e849b09443988401047e2b940b48a2d143a030c12382510312093406780d1149e003c243875d0a561032126c0cf01a20bac3b28a4f001e121c1268f2b081a1cbc3b381570d551d9652a89d714e2055c39dc32302fa22d2398c401047e09445728169145a287406189a908121cc43b2873b05e60bac563473b819e034439d800e8ecb033c068800f049a1cee39d8157142d093611f824d05e60bc41678a5f16060dd41bb8157162a27fc0ef81c30e651cc606184a113d2270a204c251048e26ca200c23f04a22b940b48a2d143a030c204824708020ae423b84850a1614b439889b7136226b417580270992006c34c89c71e7e15244e086830d3a1a6c31e85fb0a52190c7708639024a36a40c98337055211a43c947318eca08fc1288ae502d20ae45168a1d0e62298c0ab8a548ecb121411f825115ca05a406184770572142c2968a2d143a091c0c48af90eca103479f8b0d14fa29c425e82f3172d2c36264817d13ae0bac5cb89de8ecb1d943b4830f0646275a57cc9b1134a0c8c0be876895cb28b406880cf01fe003c56b89a901a2033c07f800f1d9e298c5124ad7857628a2565c1690a152a860b4850c9367062c4d94651894219442854a9d9dbe00f254ac6370d012a460138686950b13b477c4a8183f6163a531c30f1619293e06780d11e6127a6128824701a2033426584d10316016a4eac4a10aaa13a24e1c54709d12306014803c8f4328a41778a368e8711841a6473d89ee2302352c6a50c820b2238dc5fb0c2d1be621b8fbe882306040ce42dd80ee1742061c23f04a205bc06780d101860b7407f81070f42003c20886f902b63f747ed813d13811be612880cb048e270c58d813303162a040bf876500761be2208ca3b047e09440b780d1019e0b7407f800f0f42041c06182471fba062c38d42dd818608fc128816f019e091c06882dd08221d0c4ea818f0316040400782b913d21cf452789c70a661d447ea89c10ab22732527c2b9062628924f4c2b913862b2c1878af893ab) (q (ReplayFast.packedGroup 6 0xae4259848d09a62ae282bc5a115192ae655c8b298b56167c55d4ab996522ac455d86070b322ae2594c5a7165241562d08b0a9653181c2d08b28964f2c9c5578aeb1e9e169c2d58abf15da181c56f4b27897a415455b86850b4e2c745918b2715a2181c2d58b08964f124c2d58a7d16122bf48088b26a0ab12f429b8f4f09c6123c24882d3155a29cc56685ab0d322b1456c901115852c1e2558b06a0a713245318637134919de0138676a0a30564085471b803e05f433b41a382b2269438d81a2a09f12bc72d4793868a13dc3c9504d84e6036a33bc4bf0ced412e10a8ff0a093110414680f29dd7026476c820f1f35127624f8eea821f005c24e810e9df7298c46085db0c09384e0f18f228c03384c6f58db905ee37d20cdc02702fe1a04300819a9c273bec6e882eb1c253bee16b82f120911a962648efa8cfb0c4c00a86a50cf941266e282ed1bd5411e0df8dc2a08b006c087452581da14924c1c2731ee5239e47384ff13053bae77582cca0870f742284b1b851a2c6a820c099050a20ba72dc42b07c2396a0b8c275022205c2793c42908923aac73149c392e23c9c4e1503f84c2066427c8f891fc51ae614c831f08a119ee33d86b8a07b32bc1738c9ca07310cc1e3844c9f3b0d3c2bb8f9ca023155c3a1434780420d1a7e5c2651f950d760da835c847f094420084f3047e05ba332c2610cc91e4e20d87929ad7097c81c4d31819e4042685c27f04fa23f25cfcd0b173e2ee40bf8ba69a1734c46b58d0aa07709ac2dd50399fa2035a81bc437086622aa747ce8f1f4940be14089c29ca721944d6824b1ca53b9e1408ee68be317c4227438787ba0f6c411437386e60e1a121c243047207625a1c313168527fe07f902e81c709dc071408986ae022208fc0cd023d09a613489fea06b0afc244847f0b1e0ed2819ccf901bd40c612f80d6a05f040c0b5502d89e610021dec4a9077a143a815c2270b8d3ef672b8fe29cef0f4c48a488384ee39dc0ed81d901fe33e2420c26113c90dce76581dc835b220c5018840811306b404441d59d960e040ea837e86df0dcc1b74b0384ea2c0a0c8c573032107361ee81cc8be317c4074482f886e3ef407441cd878e0f4441741c9839a072258ace85162a095a632c18102fa3192698c18102fa34c26b5c1831ad511f623e84710af13f7e1308fdf1d9940a64d882611cfd409e21b8281204b113c2f880ea87eb18bc1fa86269f7f10dc1408fbe832313fc1358190a04710bc4194e7d940639f47f15021850222b280ac2871385178613685e91cb226b42f08035202917d614285f4a03f085c0604d118aea34427b9c42f01c13cb61428f729dd3399c7744b1b88862c6a43bc07b10ed34462b989368b7313e42dc4625830634422dfc2610b790e6e1cd85be8ad313642b445f58bea1894796501d850a254280dc14504c6173a763c2731d8d16e62ba85b89e5b069c1078f2c8b7f099c2df43a988fa0ea24c4c005012123be7488f4a91bb23bc27b88dc91df26244774e8984ca3a22089c11302d940662ba8cd8a02f02045e841f1841e07c280ac4f302d932161418c849d433a844b84ff99d1a18c24a0c9411ff2248a4a0c21b04222502809c129051e3a5a1aec35d0ad53e3e2ba8f8ea02316cc0da8256a01f12042438520a01b15dc210807f038d402e1448f9690ef01fc43b500984ce2b3a803c2191fa225c2802c0ff020205027fdcffb1231400e146900184e20aa27c0c4291f013ffe2948a5e98870acc6214ffd84fa2542153c289044a0a9a7fdcf4113453fe610a891e9887009c6218a5e95af2b5c2f54e899d1218c410d82989fef17bc3658e9c9feb129c0b64f93885202047c94ff38c623fc613e82989d1b09b421485e91cb226b474685bc9ee7028421d81f11ee603a27f7c4a30af53e3e214826d1f1e26b27f6c2bf05720dfa7f5c9511fd316244cf4dab9e4e280a4b7c5911b55207e40f83df07b225ba40fc83107aa207a408cfe9102225027f4c963042620f2671c26f1dfd262627f898896b312a428446c19a7a338c0ae8b5882c31b040b040e78b9e039a7f3c47b0a113f96052800e835f16cc0d74f838b123e0a7f1c25d05353e6e2fa8ad78bca02f23ddc7b90f76003a08fc1ab15ad047608f811d1f353f7e733829a9fbb399c7314fdb884601f41ec836a9faf0a3407a4f6d80fa3db22f6c28d0bd93e3e2f78f8e9fab0a1c4564fd3812e02f27e8ce7d05313f062118fc09f9b108c12f8fc180fa03527dac47f090a14827d4c00d011d39a61368e689f3306ac1004ddd84da10a46ee4f8f8d9616fa62ccc59170a060c63b4f75899a163a7b6c26d1cd217bc7cc4f5b997632f42978cb89e8314544ca41cb8396095a79fc6210bcd3cc61458e509cd70a4c7354ac78a0a2b1a796c09903e1038e21780e29e57109418885bc9e3f0a3c0a482750222088c094816b1d2e151c0a04ee184fa084c14c4edf835a01a40eb4ecf8496077a766c2610b753afe2e38c8a9d67171c5244ea58a4e31da74dc11102d9039e2f980e69cef041458a412d825a3a5a6eec5bd1d1e26b26d4c5b5029a095a588c26116220a6a6cec0cf035a39aa6cdc42904da03547478e6299f302140074b978af20772408c21f042a20425c0c281043e1aac4e1459584ee165258dcfc901e51d2e0798e7701611d263a4874b0919237627c88dc962b) (ReplayFast.packedGroup 6 0x13cc74d874881fb3a3c50140fb81f603f42e74a9f832e386a316c4290c5a1d8a516ca9f145a28bc55a8cb6957309bc0d5822110c907de55c81f70572116422f8a27144a39d255cc2b9191d2ade23f84890b192ad622e84571ce917ae2f5866f06cd2ace13782a895630c4464a4aaf84da17a472c8f2b13590cfe19f87b5068a1f1219fc337067e1efa556c30f061a37721b1c5e91cb239a41b18e62955715b403a8d9a953f1184523846108aa116c5248e7483ef0ae464d41f383ee07ca54dc4711fcd2a4e24a84e2951709cc7c34a8184e6277a123c30f048d0b2624b82c894db176c31f82cc942b285465c8cad05e6327a1c1c3811e220e0a510c5a7194d285650a8caf05ea327250ac2fd05e23282509c42b08c9284624a8a7c941f006c1654a0d84da39fc3b14a0b964a168455b49fd888e170a4fdc5990b4a2c041d58af289af16d412982490a42149c26b818893ef152452449f589ae14aa164c0150591136e2d984db150127763a18b20926725b428a897a91f311842ac85c2913b03e4621441195e62c2403089dd1536104453d4809830222e23d0c24104921a1623082a50b8d19fe2a08535154519861d785b31e990eae2d983aa8c77166454545978b6a14aa1d5c4d9075616322b4cafd1e662b72262c4d515c512ce2d9858d0b1e0e2c0f189330d490ba61d7858c85930c4c164412386ea15e2090c24104920a942e241158b663dd2051c13302720454090812305d2202405144b189622b1417c8af28147028c12782490402101c20583b70b21028e17080a309660b8416980a3959a093c1248201098a0bbc5058a73155a16cc2d3858f0b222b4c238838b0af2028c1bc89fa898b2b341278249040216cc5578a77141a16441c580a313fa169c2c78aed08e2130e1bc857889630bec17e8ac285d3048409c8a210b422912091c12305c60ba21b0cb2906c10ba609c812305d204841b0812302720ba45948120824704540918120824f049c51543b9944e0bbc51543b387660bcc17c8abe87672b741778ac286c34154558425584aa0bbc17a8ac484ab2b7c17d8abe824f0bd451a412394560bbc7658a26824304f451c4115827204cc09e8249049e18ec2948115156629fc54f81271422048c571812105c22c6410187a11a29048e08a813d0c7614a40998a7f153e190c0138a5f1e461a94340817503c623e41c58edd1625048608a813d0c7614a409c8ab3026629fc54f8127142216cc09189e102fa007c53181211e0212dc0f183b31631048e09e81330272045454f8ab5057618ec2948ab314fe16d4129840f04aa101c12483ff01fe3ccc0c58b1300c2130c0bf812306c2079c2b48b1886c32c4c5648b05153e0ffc20584ad09622c3c58b837f06c214cc2ae8912824f16d40118f4903ca1a0425b812115722c4a08ac63b0c8614a409c81330b6a092412789f7022a080444e84bf0cfe049c2d98407081628241dc8a15101228341db80270b2e1a042698a128773283c203840b0b06079c26283b9024628340bf8661142519fe25f867f14121a1450a81e71e46048c506817f1e66284a342c2e1141a009c52f86a50d0205d41c58edd142519fe25f85b5024f008c7a481e1024a1a0455b8abb02ea2b6208ac133027218ec4fb86850d3a18f409384b7097e04545664127826604e431d89f70a5216cc33f889d024e078c47c89f509b20ece1d9859693eb190c2948681024e078c09281750b2216d41c582df14d923e609c8a210c7614a47808a44913b04cc50d4115849e0924099813905d2080c15d85b50b660ffc20580ff15aa123453984b1022a2a2c44e89f51da201a41d68e648cff19fc17488f894db2b6457548f9826629b233fc133027219fc47c9057004e16845774a6d9456009c50d48f9955e009c537467f826604e447c82e30cfe0b8c5498a6d15752a4e17181e70b562c2a47cc24f049204cc09c820304a62a4c47c8f3303152a4e09981390c7627dc2da817515262a340bf8b2509aa14aa549c13905c629b62d0859f156127de29489f714d9281e54785a1155527de5478c05140e168455585ab15360b841d78a971c26164231dc139027a18ec5938a9f151e169c55484b10b422aac2d58a9b0c0e2a4c756849306be0b2c1bc801913ed2c9e09e813302721a6c3428a3895e311c42c64ad989a614aa56ac5b50b6603fc15c84b309192ae60ba852a8f4329fc0f38253049213543d04ab5857629fc55985b504a6103c2d98255080e09241ff824f01fe12cc2b4848d1632080c26a81e70f43062c589817f11f11a162da840f04aa101c1ff80ff0f420aec34284b30ad22ae2342c5b50d0a29bc55684bf1e9e1a0c55b852d1df91a1615d85b5081e16cc12a840707fe03fc3428569091a135455a85a115a92ad67a785a116491a1625684b10d0a12fc2d38a8a8d0b1a142d38b1e8f4316d45939059159a1e840ba8ab515b229cc82b868309a605ca56cc68515b22b9c55f86830b56150456f8af120222b7256cc5b314be182432386a507162b642d08ef715a92b6634284930d0616ac53e85a10a5a1af45958cce956b2b342da8aad0d0614b429e8e910a0e2ad23d0cacd0f422ab47b58682959b12f425f8a768f4316d4342905b09a6148c2968683159a1e8456c505b8d0a168456a8ccf15de124c2d58a7d16572c2c5809011165541662da85b301fe)))) (q (q (ReplayFast.packedGroup 6 0x15343a4479b9b2236041778d888ee71dcc3e147498e921eca28dc7c30a361dce19b87c88a3732dc204c409086a1f22204cfb514421e6c51285510a96106c2a784090d161a5472c85d90a3609d4514828104fe09f439687730f2203340a489b31cd928a63cd82610b760a642b685f1841617c2204c333089210243d94a21944a09bc510463784de18da512cfb50aa211dc24487890af64062510cfb50aa2121423f8f870a5515562aa8fca8dd31f2438b86f30f1210d4374407980b201e24eac30f061a2d1a4e1cc8f168632c23ebc7910b121f5a4d9c0a302d523066e28deb05de38723e2c2c5026a3d5a1dcc2bb05720ee451c47bf80121c5a3ddc68b1cb2146a3c0c0a304a609040b54751a05e395c4f2474995a60aec15c8c8f193a0bbc65745d18572174464d47318caa1a3a157c3eb055d0c7e18f82988e470cdc22746e787ba0f4437346eb886a10dc39146e9889619747e546db850e270a36ac3dd078e1ba2367c477091215ec52a85788d5b011403246a7801a09e402290230122036a350c3391f4118fe73389e48c6f088478541db84de076a300c1a70422162479645ff84c239ea2f8c9b3131d076e0d5822103b5177e1308ee08bb70cdc1b845d1857632ac4ea82ef1995155632e845087ef17bc1fb451b8f863e943ab44eb89d61efc27f875089d713dc27c874089830abc3d9449d851a3d9a1d3cd5719ca05745ae42c585163bc2157c2af09820bc424e83a713aa0b12029c0290d5a177c02943a7855e130417a849d074e11fc23b82b915b2324a260c2b9093a0aec646449d855e0bb417d82f70576275465044098572102417682f51bb1102615d82b91b720bec6fe43a7855e0aec65582b905da326a1b7c42d08cd0b3624c9050858b0aec15c82c51b620bf46d642c585ea0bc46de42af85760ae420482c5059a04dc1b783a71a3a1274300852d1b760b342a68553055e372419084eb0bb5127620482b9058a2b1416643a788120b141758cac858b0e9c162813d1a02102428d802709820e9c162849d0572374471a83630bf214a43408e390a9e3ed228dc3a7058a04dc69a44c19ade0e9e162847f08ee2b621b1c15913490b760ac9052858b127420482b900c20d8c29685551b8e2ed471484970ba215447158d69098213ac19581811476176c16e86a71a5a0b142fd813320a233f21b1c2b908120d8c03082b9093a10245da8e291f6a38ac19587c50a660e9a16ece2909d6176c28d8d2d0d4e04cc35082dd0a01176e2608ad48aab102417782b91921127620482b9093a15542ab83631c611746718840905de0ae46e8449d88120ae424e8c9118960bbc09e8cb8893b11dc204847f0572127427483a6893b102415c8363090a11dc285806102a6102415c8cb919222e3409b905318c1102615d8c9e874f35a41778d4686df35741758d4686c70bbc64842dd99fa056471442cd859a36ec1778e08859b0bcc1758dc6855f38341758dca83ef006c24e40f7886e0a142f84079852603d2008c7b305760ae4008400985760ae43d980090023004407b8079081228a41758a2c81ef0aec51582ef05d6275451c407980f2004415e82bf01ee07dc22b845d082507de15d8abf13aa285207bc2bd057e116422f841280f3004415d8cab15920bb45168cc2802307dc15d82b9144e326c6468a2505e22ad464840098f660aec15c8aad13aa00246468c8f19260bd416682dd08a21a2c2f48e591cd2398c3b1856d09e6004403a803505720aec64682af00c231ac5c3815b004200a41d380f70ba201e403b86db02e21b5207bc0f901ee0dba16ec2cd00120ae415d8c8d155a27546498c8f055e1b3c0308c6b170e008401486eb074e0d8c5e4801105b90d8e3d982b900120aec6468aad13aa324c17a8c9106c61e04166803501a63ea41bc8748874f18242ff8c3f1eca0dbe62d813318890d8e00482b901a606dc1b18bc900f61baa1b1c00d01190b3600482b9155a323c0318b3e80131ecc55689d506de0bbc65780630f662ab44ea836f05de2d146658caf090a11dc639800902a6056c66285570a1100263d9836f05de2ab44ea8caf00c22e3c6658b45074e0054176800d001223042ed863f059a1a2c22887ba859b39641b18e6309360b321d3c48508ee0c4c66285570a0d0dbe55689d505763274650849306de32040318061027204d46368b411712311c62e8c3f0c6e3d621b7c7b305762ab44ea8ca105f6327c51582b90e6211dc15e8489144215e41b785a119520e9c55b4a2185762ab44ea8a211941275623f84770576275464e8ad9195527565768aef13aa32da54ac6371eb9275623b847f18fa13a44ea813d026e153c6688c5718d2335424b8a9495df2bb423f847709d23c942ac8553196631bc658813d026e125c6248c5f152b006c0138a9520a12bb623f84770572326c6478ad98ab213a255fc2f705d6327a556c7b315a62b2415d82b9158a14b42a6855315b22ab41758ca318da329424b813d19d6006c0ac8abf20a12b6656982bb057232346358c97192a0c8426084eb026e316c56ac02702fe3d0c3404ad385760ae45698c8d05e6324a569c2eb05f23282564c2bb0572326c1758caa958b11fc23b84e8957f2c342804749890a11fc23b800d091200243dd8abf0d920a7c7348a0300ea1d2413a81111d9e39e255fc48508fe11dc24487631f4a) (q (ReplayFast.packedGroup 6 0x12a617284b509aa157425886e7150d126602e82c711a628f4517831113550eae4f3815911ad0ba657a8afb14f2125429e871a82e7292409f801903a20434129824905d204d41d584b70952135c57a8b0f15c6056424c817303121cec4f044d7949204fc00c810d03a20ba409a83ab096e12a42da8253049212540b981890a56131623882d282e7181c2da805d058e0b4c168847106ee13142fe86190b2e05d40b9819c898b3d6408489cb0386269a254c253049215740c585c5052a131425484b0898b2bd45878ae31626056429f819a896f29fc53b82f314f10eae50a82e983a204341298249026a0eac57a8b0f14fe056429f8f330aba2c4c0c582e8896b2bd4587853f02b229fc129824913c206240be88b91e6615721d5c135096a29e417e8a7b0756181c31d8a8c896b074409a810d04a6092425a81891e6612c62ae84b1096e103c45c890f0daa056419289e6881f103c20383ff081605f44de44b787662bf440489da896b094c1248f330aba062c254c05d095212c633f853d15f512a616388df117205fc58e8afd062227221d9ca2515f50b1e05182c70de62992163c15902ae2712086c241095626ca00cc13f1472006452480a30b6a0b1c6248ac30036127c2588afd096a0ecc7a7869d0bf6143c08684a90aea2bfa1d9c4b115fa12d41d985b513f62bfc254850e896b14dc0518c491586006c0a986390bfa186409a8a7902fe0672258c5490962028c129824115410b1e00c8a490146094c1208a27058e152455084b180ba135a163ca3f03a212e417c84930a8216d4549869d0bf626940a9850f09521b3c52041d18146286200cca27027e028c3418019096a074416384b118922bfc35389fb076512c600482c70a7a028c2da85b3061a0be44b386a70f3a1574534848d09a6166453542c78012028c129824102d616d42d98a6115ea0564186853f11a6237c39f82eb0aba131424641d18012028c129824102d616d42d984b7091a07445308af502b20c3439f41d1820212ec25f82c714f20c343ce4019827e1a0c0518253048205ac0e88019097612fc16384b1061a234c0ac8a6b09b62932258cb0109b629e2163c2f9076612c41d58b0083a3028c129824102d604fc53086eb15e9006624b80a30a7a006417782f91892289400d86390bf217f429486a303a20c4c4df805d13b6298c09a8a7883a328942808568803314f424b80a30d4e312418680a309c63a7c34e80190c7a27cc16381d106be1442353c53d092e006c0ac8fe08d07028c57d8a65161e150400d849f05f21a9c38286830d3a18f42fd8a0f021a0d7c3d14705897612fc66784db15051a9e0048b0f014616d42d984b5163e1a9c25b84bf091a040454146a78146299424f801b0d061a9c34e46f382b626ba375c159061a2382374c993122e14544d046e79266241a36ac0a314ce056458e46cf80361a9e31e85fb141e15dc08642e982fe22e2100c5b30492093c1018201099a0ba2261c0a30b66090412784a309863fba1bfc35507c20dfa312c149051e095c20084f30c4a05aa068c009051e39b46ce80d1001d1a5e136803b1f61092e125823d03ad10360ab840c8cfb1a5c624465f80122e6a312c0090ec917462e8862516ea0c345b4462586220c4c6dd45d19c162ddc1878dc889d7097c82544858cde194a1dcccb30772327223bcd330d15102602c82931d6d0fbe12d821905310cfe12e89e4855f0a4c32f41cf84c20fba008c44300f100263d9800915921742004c0110012171a006c0490811002600482af04e2121423b800d008a141c78a81ce801b1c5c006872d067e13ac00887db001a1bac227868b0bd21a2472a86f31db23f2c3c88f790f1113ae00480110fb6105420e841910661c120e7c009055e121423b80451ed21a9c8268507039d0cfe1578011067e1f6a006c2af00221f6c19f800d055e121423b84ea801b0a340048271054a00443ed8717083a0894113800d0dd113ae2838009008a3a6c353449b87ba1552244cbab0c4a35f223fc28b1d2d10266328c58857b01140b440f7813203da15dc271201500363ed83bf001a0af215cc28d1ca10abe00887db0012102423f82bb09120ae43df80451d4e1b3c3538f7920460fe42c782af057a13ac81a87d71c6e373c6b68e3b1c7e2de424d867d199e155c3b98e1089d7004400487bf20460faa15ec2bb077e13aa004c009057913062f4868b20850af615e8716888b08742d842bd888a0af400882af09821f6a275d0350da9130623b84890af21eac3738573197d111600882bd07d50afe2e18ec6857b0afc2178a5508ee00443ed841b01960af473a8431066612242bd8fed077e1eec224400d8fb611fc244858f001a110c36a87d71981003615d800d015a0eec22243b986562e2a198c3dd08990afe00887db0ee60afc1988cb0857f1d5c27f87c2857b130415e82bf09d60ee43d944eb848209242ac82a8857f121423b850f09d6277215ec0110fb6121423b850f08120aec51087450f6a1d0451282bd02b22a5c1908aa2857b028c20383ff08120aec15e82bf14ce0c8466e4a25814631240ac8a988f6b102415d82b9066e2bf45618add06560c4c4ed805d137d1d163da84ff0e8928863b98afa9367094c4d947c9864a32923a4c42106a201fc7ce451b814605a2204c40900221f6a261c4c303ad10267da84090a36) (ReplayFast.packedGroup 6 0x178c368c00b011911163a982a5021a09bc1399005088a120423c84e8888b401426f86bb0db21bec38686fd0aea0f6c20d903b0d8a174c22286d08db31e14005808d01fe1bbc03d86d88dc31b840ae815b19cd1b865a8815916c51b665e281591785178e2f18bd08a5715d4295459f80b20622086c401021a3a122ccccef1a7a055c5b3410d84e609bc23c800b091604341518f030b3e15ec2cc410d890e0404081848b01fe401415586d91fde043402e8c75190e313c6318ccd03122e440df817d0eb1167e139826f00160a8c78186e10e66167c6ee46e188f2122c2bd80ff1781166607f85988db3121c155810d091603fc5a38c87189e15a47f78733037e333236ac103020a09c44ff902d04ad1b3e2ba87828d571b6404086d08d4b01ec38446a3890e11e413c869f8a0e27fa349c101020a365a342c4f90de91a0e2f08ff28cff0a043944677869e399c1f7466d80fa01fc37d466184ca401a324c649041e083437046498db2084c3bb464582b22cf2321c4f90f0518ee2ba87328c1715d436c45e38e661b4c03d86f48b4310dc21e89948b3f121c23c80ff0a1e15a22cccbc10df5165e27c86ec8ad31564627815718e915660ae815b188114ae2b9877e83e3069c0f8451d86721fd2284c18f058e0622281cad71cd1140635580e889df108431544e584fe064c73e44db81360f2441744d78526016407744c389fe12da24cc3c90899037e139842d1ee2126406f44bb85d203d225cc3c9139912668248499149512de1308f89053512d603a85e91cd112ce72a84528963096c2149006895f3e6c07444a9843e09843a841e98bd239647348e710b7505967e88fc082c7058c0b2825683cb07a40f28d0e83cf30840f38c188597005416544998056002224ac0f5092308e4070448d803e1a0220bc4170899020e73480831359119613088731cce177a208c43f1ea5103e277802d060d00260048e5c8817002454043b380122c6a1d5c00920650d860048882868f0024581432580122c52191c00919f10c860048fe485d300244ef42c780122a1212ac0090a05093e004851c848300247e4420180123ae20e8c0091f29066e0048f0482e7002477c412180121232007c009001d0456172847b060d00960128bb9064637c2012c321064a2ec200cc17304aa048400c811503363aec26f81d104020ba405180631456286451f8a2f140a1254012866c8403048416341d1858e198475d8a0706c2093c5058537068e1a740e885fb00ba09041ff8f63136a178c4d382011372038476d4361849e281c51f8537068e0d84515434781462a4c1a343618d36190c79e89d085d30ba450f434794a6168453542559492006408a819b048209243428254858f16d44fa4121949200640cd8115024214b475d824104921e8415285c7088e05d40518a1f14562864517840d068e26ac02e89d084ab3aec51582f3145d093e25d84b91649066e0b981150032066c2d9840708161a4c1b0420180d223ea0cdcebb02e7045426f801901460502093c1270e7a22f2093c4ff09f224ba08aca390032292405182410492093c152811503b2130c0b941159472292400c824904820a940b98a490492006412082a50b8a0454004855311f216cc2da812709ce139424641278146094c120816b0ef21dec399877d066a0eca08ac24904820a9412985b3036e3fbc0cd8255026e23e42e285c70402153408a818b001206dc093813704020b1c05185b50b6609041ff84e509ce1234005808d012203841f0805d0c8a0eac5048a6f157607b420788fc875706fc52042c780d202c45e6809084ab092412082a502e5066e0518a8f14a206fc5544173880e0ffc2e285c70ab21192093c0a3024e294c53481c113e5049e50081bf038627e2086c4a10219048e7b68972821b154c2844019803204fc51c4019821a04fc00c8a1f1e66048c03182e88247292400c8f33026a287c093852d0e86048a093cf3300c2018c0518a1b13562864207840c824714dc29e8b09163a0bec2558ad0821b04345228a49003204340b98a1f026a28ac17a81230666049c2c8819b075e0954208419b880e102c1db874308c214b42ab85c7052a28fc50d82c70335049e524801902e6049c23082250b8d048e2d98407081615443a18b0b1d163c2477b410d9492006450f8173021a04d412982490756048c24884990aa2062c575817f117512663a1859f15bd12460518a5b02b22b9c2ab850c8247287c00c8a4905ea048c12a84990e8509560518a5d02b21242086c241136604342ab874304a912662ab82c780c60b1a248cb0704a9048e1778a490032287c09a83ab09c21664093874308c215442e3829503362c8c0918ad0875729dc17a82ef14f629cc091863a82e7287c09a81731456286c0138583026a2b3450f80191492028c203840b0756162435289770c92191c1da860b0d3e1d0c340852d0aa22a4c53343ab8b3e292400c8947044a171c2308a3482e7028c5228a1b02e61254249849114ae12ac5324173945612cc54884d3147d048e2d984af0245006650f8019095605ca174c1d1147e28e47b189aa82e704d40b9813f00320744086825304920ba40ba818b1e66235c1d98159161e2b9c54184950a8219da174c13f003207440b9810d09320eac17484a9096205f436688b102b22b9a258ca7f14ee1504010832319d9))) (q (ReplayFast.packedGroup 6 0x5c7b08017040e335c2d28cc0802f005c63d41259d76319a00bcecb18aa004c633859719922f4c00b84ab199e14f416685fb0d3a165c6648135191216ac25e8a9305ea0492126c2cd02b209322d5cebb1951165e2cb8ecb18a9165e2b2813718cd15960098c7a824b330430385a719ad004e0098ca9024a32642a3c4c505c904962a38b95024a091e0308cb4824b151c5ca8565048e04922b2c01319520be42b24547802632a42a38cb514e215967648cc88a8f151c0318b488a8f007c0098ca91ede17e42948681091b3ccc66940138026151c64c82eb0919151e67485470027004c246454799920bcc246c48d1969127e294849180ba30fc5ca401389921b345ca80131992124409240138d9a2e54009812580ba2d22009c69919a613240138107006a055c24f80130bf214a409281750eba05b446a854d19b5004e00984cb059a3d7c6678cd70a8e398224fc4c90922332426582471932129479044918a821902246c4c900c601845a48b9502ae004c53190530c0632642fd8ce90c723322240c13318f6319c02e848d1729118e2d58c88882303c407783f909210eae06781d1047d0dfe0a489b682e70a3c0a481891d6e16cc2da878102e6141474840b784be18bc3188e550bd2114c05b80d482c7028c0b1431f884e1a5a0f5c0cd1cd5079e215846283930f8420841c388560dfa08ec49f2089043e0e1810e81f303e408e41bd84ee0eaa0dcc2630b7105ee10b8f8282ef2954168415581460722082c31f0899024e2a982a12009002e3a980930015040e2cb8bbf02fa34e2049c271020603fc0b4804504e227fc279810301fe05a401a815480171d4c08180ff001627fc0b685d704f21e1401a81050e25002e005875301261e5a0aacddd0e25024e279810301fe055415e8713021a024c3b58ddd0ec600d43648169053e09d40f387848127040c07f82bd0125055607f8103057a182c389825904ea1e140aa827f032e10a480386ec82ab03fc08182bd021a1c4c3b587630d920a7c0f3409384fe1c4c12f80c509e6040407f8763141a1afc364820b053e1b3c7348785037206f4313817702f633842a48cde8017002c0498796820b10a47fb89ac81271d4c080847f09021e0413889f70c15002e3a9810301fe0af4389800b04be03fc0f585e10c6219fc14c400b841603fc08182bd03d60a5423c81010016041480280190c4a055404686931e32024c2b280af075e33a41c24625820a09d431286848c87178431842bd84f20af2305c48708f21a7a2bfc013153a042a14dc00d053514ae01a852a83c301740b4402380461a0466981e1198d14ae2138d6a896b1b54073448185161b5214dcb83172605fc5c241e588c231f2049c7850016024c389852b08f2122c2bf90170f99043624087130c160794368808f021a1a9407f878d04be09f47f884b50c8504363428295020203fc35582391f321b5c14d810d06962f32047c4790016122c07f808f172d0796240871308f2002c24581e50c161b3c389460b8e261204305827d0da51b5e13e867f01561e32369c20b0e261a943c6460b8416097c14c86430c6215b42f48e6900ea396c30541ed8ada07b2368c4810e2611e4005848b03cb15ec0468e5b03c90a6e214825f053612d47ef46cf84ea1aaa308c1450a2a184473741e58a5607946cd410d8202040c086900f031512d62b68631096a0772355c10501fe07660ec81d79556075a240c71309021a9410f86ee8d4b097c352863113ca0a64394827f01da1dba352c42901fe17a472c8e691cc63a7403a856d0f0a088c0ee4481891612042c6871304be041407f87d30f1a1a14214827d0b1213ac6b58a0d0c8618c42b685750bd21e14734807503be09d43a9815d18a91a1610a878c8c7f098410d863f1d3919de20d86490c8b3aac81c4569878e20ba2acc569168e15643228b3a846319dc118900c8cdb069c806464988363b32321cfdd053118ee1e785890b5d059612f81648c17097c14c86310bd21bbc7e687cc8bc70f4420b4463887e0f842314237883611320f6c0751cb507ae08081030526167a0f3c6d71f961bda0f2c1e50d561b920f2c66d0d4a1dfa0aac6490eea1e2c10c86de821b0434397875b03321db2086c10d0e72065c3a6410d832606543ca40e78bc6039c086828b05120a3413d82390902002c245858f0ea61dbc0aa80ad0202089c0f241558e52031c0a28101020a03fc11381d70c161bbc3d780750132085c1ef8c1b182e308c05f81eb02aa179411b41e58c7607940f38c1c83cb07b40f28d068c7734fc0f28c208c17002c05645e3821a0a243c640e7821a0a34394810d05161dbc3a981450f0a098c144878d034e031c13d86ef0132178c305804901cd182e145876f05121e34377809900160a340568101180205f45bf45e385121e34377809900160a340568c028b2f144c244818102fe2e82222c5750f09043600c84790916043422285e30c7609bc13982a30af61b4407f860b0dc2018c09f84f30ac2165c5fe864300f61a14387460b89e6182c27f84f90d9e04fc2b08333005e1ee43bd849b0e0118ee2f1810d0206041412b80ff142e056450e45e38206002c08285e31ef209bc369873504ae033438c80ad0ed1178e23c81010206122c08285e304ae030c2bd805d03123f6431d8aa7151205f44f645e388f2122c139857b0c76) (q (ReplayFast.packedGroup 6 0xc7438e83c306290c7600f83c10e560c5617f84e3003e0acc15a8a4b2092012404b89a90f8d0bfe3d887c7066a1f0200fc01f0f320c543e7871508560c741b386f1077e03143d882ff0faa10a4231872b13820d943ee4367818a1ec417f87d508d613b43e383cb085212fa1b2c4bf0f8d0c76199802f077a1f0218ac3010f9e034c52a831509da120437887b10f0e0f2c10e84e10aea10ec1d6867b0b610c56139842d01a60acc15a831508ce11ac24086f10f6210c419983cd075a1f1c33c85d5065e013c7c38770862b29542168cf505fe0ac4159837906ee1e1c2ba8ec11b690c063ea82ff86de0f843e782ff06de0efc24542ff8f820bfc19984e306de0f841df843f060210b44bf8cf51b0611a401a80750b820c543d483430f950c5615882b7056a107c1b386710cde1954362831d09ee3e943a7430185fe1bfc19a870685ff0dbc1f083bf05620acc17f83150e161bfc1b286710c9e0c0218cc41f062e12141b3431586de0f8416882b1062a118464743159b06138c4bf803504e6037c216836f07c20efc21f8f8708d200bc757827b0632194c326831505620acc25a431985620ad418b8319083e13ec3a342ff89c60dbc1df843f05620acc25d86710c9e1c0c216879f05fe13843de802f137512ee381836f07c21edc271842d19ea01d41b783bf05620adc2108366893f0dec1b2c2b1056e0d921b7c01f0f3210fc24f836f0b8213b43d884e109760f7c378449f893e1f0425e83bd0e29127e3e0849f097912ee15882b3097513b62e087dc897b00bc4108bcd0b821f2c38884bd0915138e00f879886530adc1598328803f007c3e044bf856e0ad425f84390cce192a0f6ce590bd239a40f68e62897f0ac415984e1067a0bfa23cc01908250c5623c871c803f12fc00f83150f621f741a58bcd0faa1f1c1e58335195912fe3e783b3055a1f3a25ec3d50f590ab61ea87b0803f12f400f8715097e1f541df86f1055a1cac52a8787043e360c07687550ee210942ba819304fe17fa00fc4bf0faa0c543ee83bf084e097c1a586f1055a087c39580ed0ee209fc07e8299141a35ac3aa863109e600d400f8ecb0bc112fe1f084bd877e0ecc3e744bb992232e45e38c9e88f31d7c23c87a4855b10ec1d682ad205d12d627082fe862b0ac415a84f7084a098456786c70caa0c5424fc343093d0ef615882b50779127e19c87a488f3013c23c4493884601f42f58fcc89231644103448d842a40a2194c3290cea0e72245c42905620adc7c885731ddd1206240872a890f110421684688903037c38a447985660ad421e8ec501d5022e0458e5a88cb087c4204463818e0adc15a843b079e18ac33a83ac888b13dc332440b89ee1d8a1dec4f70c590ece15882b70ae6108477789b086cb15cc2108364875b0adc159809b07390eae1ee8814836306c40074231843608c21cfc9711e7e07c2194c2b5056e18aa193c279008a3a0a191c215042e0844401432184c22b9476642e984aa344c0194125803e049216fc441040203ca048c00f011a02440218f72859b09e407042cb80b20632164c2c905961f94040881a859701ec03f88628593215c402807d124d001e00383aa8543001c25d40df800e037a068c00701a10956003865e8013001c004424f800e102a123c007076506f600381bc8483001c1914201800e0c820e8c00705d104860038254821b001c1274101800e090207fc0070401039e00381d08127001c090400f800e003a005c3f901e5001e08080930016295400382230f2e1bbc3c684650f99002e23c848b0af61114243847901fe31e4629800b02b2054c2878ccc8127039c35180e702a6002c13889ff143e31f404984b48203040407f810d01ce09c40a989ff0016287c63e84b5054205042a9860a821b1c4c123810d0f2d091e07f85c718fa315c005815702b23772103c589002504964ea8b3e811f00a42bf402389ee283200fc9c313aa2ac200bc21d0aea368a003c4790916001c2bc8361011d004e1038cc9002e326400f82f9196a0bbc6548f3319a6091c17d8cc10026315463d8537004618143548cdb2022333c0998c6702fe1462011c2071992005c64c801f05de32a40098c5518f63ccc17d8cc1024a0eb460980230266319a092c2071992005c64c801f05de3b04654401398f6081c66480171932007c1778ca900260492123c207199212fc092401f8592007c6338247195231ec1038cc9097a005c64c813318aa1a9c66781351912169c66b8cdb05961a74508901119690b2e31e85fb0f4e26941af815307790b261038cc9003e319c660813508c5091e00f812482cf06c4039401f8aca315400b8c99040e33242498a430592333c2568c7b003e32a45488cd309da0b3465a854b048e2e541658b4902ce142a165c493187e009c25f86090c8e0b7c301863d189a0c9c194817d002a00a4165888d113a014420f83c306a2027c1cf424798f6007c6548247059b081c66484bf002e32642498a7d0a821a6c53a849f1691007e63d801f059a2e5200fc0171932081c6648493003e1a1c24642cd8aca315463d8207199212fc00b8c991e66334c29b8f4f0d3614a42408b4914ea091a164c207199212fc00b8c9909260b34271869d0d3618f429482c91692124463d42cd840e332429e8c7a840f04dc633813d040d005e00b8ce91991081e2b28c54802f) (ReplayFast.packedGroup 6 0x342c073814702ce18d432b8e7708a1059e1f785df11e9051e3fe87f906421fea073cfc5007e10640e383f3083210d4391820d0d2a17641308298815702ac07384ef083210d4391868b1cb2051c7d28846828f106421a87230d1617a424240e784c209fc24a844a815705c43ff80ab0bea1392055c855083210d439186950bb21a2c72c85e90d120c0c0a9838b018a097c72790311f9a25c403a8077006e16fc76685df0cce13d42b1861b028e06a43138d0b11ee02ac0b380e682e3145c0b8454586ca1a2a28bc27f09c9070612f849482e320b413f8419086a1c8c3f5868b0d2a09842f48e590bb2393c81885bf1d9a0a6403a803509e615b40e08171101513be45a80fd10a51396130849587ba087c35c446f84fe11ba242ca03117511be0c98fe288971fdc27287ea87fb097c7f840038006111c2e3803f0bad0f8e02f85b08493145412440e79cb21d8c27980e704ea13ba026c4f50c3611ba001c95b12b2240c40c838b07c60f7418184350836112c344868b0cb217a472c83fd018a09b45018fc101ae035439b8039006e01dc2de8ef50b7613d427e856f0c1a12140018517009a193a1feced510910f8e21a841b0e461a2c2f48e590afe21843b183e31359092627d8494838f110c0e3824900aa074411c8101820203ca0e3c03f1f8a08341b38813101620d43fb8577034e09e40228faf038d017e221835504922b0402f831c86cf09841b3432993623aac2bc403f88860ca41fe803f062e040407843fd88860ca418c8101062e0ff224ac1950a890ff607a824507fa125232dcde91c2e0bbc6e044899cb21222329c4cf076912d651b8e2c8913267425a404393ae052409889eb0a3e010c69881208207040c244464f886a1fd2236c13908da05a2326c22b01d505ae0a482711e260b142a4813102d5192e416894d07ba106c820415582aa05a2323c4a11fe9191641388a52082252a320cfb9112118f61ee87f0876f07fc1db450782de12b428346398a663832316c4711da518ae6b086251c2a14dc70f46258a6614f470b44ad82de12b40b44267914a22bc44888a7086a099a305c5e51fa5178e2f18cca8b73013c2dc46099ff213aa08ecc9b0bf60472303c4470b8d17fe1ee88268bef09f444c45f584fe2442197c43506060cdc19745eb8d1639642bf45e385de32aa2edc5c719b1175e7e2832384520c8c64545d59d7634922dcc437204916c61918229190513c627885a780620c1a191c5a7064516966d4830686470c8c2d245a78646169a054c0a9001d16ae08885d68b4f087c10d88008b4b203410e891c89df066c0b7422f845e13ba1b4c57306d1072e05181ca841b15ac409820d101515ae109821912410fce1f9893487fb0ff4019435986b215aa1adc00506b63df2021c043001d165e1ee882c87a30f441ee88348aff256420c8e9d12490fce4a6856513210c86106857706410fc61e88345083215cc27b8ee50d8a1b1c364866f0caa195c22483f307e20c6c7d98abc8af310d419b8faa8acb083c33641f383e606cc086818a8a330f4c4cc450f839a267a285c2150d0513b60d382111f25138e14584bf8b863aba25ec41b089e12ee7558fa4896b17a4729449f89ee13e446d448b84fa253a0d9c5b30365020e14088aa803f007c04140f9803e03e2001c01f000511be00f846e890b007c3344481851609c40a48f2f1ead049609289c288cf326c231c461192100ae13b802a887710a44b8442384fe245a20bcfe900251046728893a87c700d42798e9a84cf099c3c943db886a264a1e5c21315f10f061bd893a877f0f642b989291f2107de2ba857303ed00ae7b8829105be00ac35943bd851208947b443b3887a14540278ed70bee14721d6c5f51db1076613a8111035607621cec3e519850d9608885e0856f087c08242b590e63aac2f142b18502064c7de8ed6855b1704545401f855a0ac4156801f083a0adc15a80c506ca3bd21bdc22119c50de618b80f486df01ec10e8e72862b19cc7ed4233850240a200fc01f04661f6217fc3911b6d096e12d904a846708cc158c3dd07b61b8a124c44306aa10bc06580f101ea125408082491ea108ce119871505621f52159c4350bb50ac615682ff0e56106c7e2878f088601e43b8828305621e641d982150f9e408c52a87550f0e064c2ba85fe85631f0400f87d905620adc221828d093a0a8407987c700921f3c0538255066e0acc82683150cb50d9e7d281931dd10d9621a87c686530d6c053808512190bfe21b82fe85670acc15a8435065d0c66208831780aa003a17fc0c7056a0adc20d8ef4846708cc378424f852210bc07780f5014a101412a82e9063908ce38a8329055a10cc17f838b049e1e6415882b7056a106c1308ef504660c645118a31016a0ddc4f843018836191474e4233856e0ad408282331de9093e04d843305620ad412787250e3e10bc20c8ea7006a0c0418b424f812e33cc12787ce862f1134398831686530ab421982b3056e0e74754868d089a10643e0431d81fe3cea150c273051a0a8218cc01f07c628c218ac37b1f450c0600f8727066e1c8217fc01f0fb210cc20b849f0d150ab63ec801f855a0c0417f84e3003e1c54216897f19ea00d403a87c105620adc15a8318855b0ab400f430186020c5421d831d0652026c3784329803e108c0628328863b0f0c00f4315803e))))) (q (q (q (ReplayFast.packedGroup 6 0x9d449240e7835a039c26081ad014606a20d6c0a301ce06b413386650c621a2c1908fa7113213ac422432188320c82133c4370bfe1a243458e551cb23b644a9840b10bd06b600180a3088e3acc07385cb035a291c7368266864328cc1c3844c835b111c2e584471d66291c7368437083206b4645837f08fe01242268fbf0bd506b621b820b06fe0124190868906de395432640e781ce028c191833f088e171c64581ad0bde1b2c1da433f86460cfc2294323867e000c22380a3023b171c08e8322864310dc20c844d0bea0c841d540e780060cfc05182290416111c08e84531132211444580e71135114e21b86290b2d04762e38c7d036e14b40ba8153029204440ce85ab18ae12ac08e8616867f000c0518645067d06b610f81ac867f111c2e3855518fa0a3c296817502a604a44eb819d18d218542948a5f05ca32aa0d4c43708320cc4344868b0d2a39542f485d90156114c0d4884f043e0cfa055c0ab10c1192e50188d11f9a23a219fca03067e2182322c0030146043c32284470b8e322c1ee843708321134344868b1caa17a427e826d01aa280c05a845311a1191600180a3021e082c1ee8419086e113434a85d90d1617a427e826d14062794468447f817602e45ea857d18290dbe34586951cb217644f2857e821f111c2e38a47149239b421b901306fe165c28980490d121a2c32c8e5906de19ba051c0a300060a2c08789fd1d5d028e001810f01461554021c28b1ed23abc13983270086152423f463b84e6260c78682548147043c0018419086e165c344868b1caa396476c80a31d3a3e94490863b1191028e1458f6904e610647bc80a30c833e9474e88c28c7701140aa40a3808a028a314c6890d1639542f48ed9076d13064578625068a13022ffc4370ac5165e20c844d0bea165a2b1c41906610dee4b88a0311850d4e344868b1caa17a476c823f92e224820cfc66906f621720bbc03502a9043e0018447021e170c4638f8704de143466884f709fe049c7c0884c821f000c11f83dd09fa0f742968003052a10640ba838b018a03f41368f6d1f02230c7bc8177086a0c0c19b85f51dea3c9c34585630bd239644d680d50ec601dc18983530c52185c2fc819f021e31ac7658c4082ef05dc443423f84e20f7411f868b1cb23a347dc8f3110b90fee7bc885c847f0fec22841f3808e0192051c14913d608fc25680a303e516c64948e9c8adf0a0c2d842b387ba0aca0c2c195028a0a1c181851503090fc6457827320460fc44544555911618f415988a689fb21d4159884e895f0cdc45342178132085c25744f5866e25321a0c41d10e1013e20d85ff114a10dc322844d0d1639647dc80379ef224c2001c0371216000c01b804f1f8a260421a841b0bfe1134146844301e6025c34685e5104e407c4a5404f806e229420d8037050e013c4c04037868200da1fdc337114e0cdc20c8437089a1a2c5578874876b3e94445438787ba1fba197cfa5117505de46290410fe5045e20c844f0d1639643ff86111d3a18ea07cc5550fe1029e4489009115d00e62828116806f0e1c32080030c9600dc24e888e806f000c320864b088e00dc01c803f14aa05dc44f83eb11520b0c648403984e611443458e590d12196420c84470ce20a3422182a11fae03cc053866f07d6012412a832f06de038416b85130c9e0fec1da4037800619043258673057209bc228868b1cb217a444c87f1108a18943b18e69135a398c01b803900ee178424484f509fa0c4c2b78ecb01f204d462d467388a21a2c72c84190ce212761468443093a03cc05383168ce33a74448464b8832039432586110ffd192e22886891caa3b5c325466990be41043f54641870e000c7e284510d1639643348f790c823de4228868b1cb21a2472a8ed70cdf3ee449a449b9cb217a424d866d9f4a213a24dca030936230a334c4510d1639640018f791f7223da332ce59108a102c457465f98de32cc0bf8c5e8c9f31c4630817f19791556422855511210ede42f8a0311910ed61db83b48c773de447b46259116280c422461b886a17d2308c8fd2082223a306c7ff105a3b5c3f845f78a2e229223bc0b508ed092619c8248816f107405b45f588321c8a1b7c3370c9d099629f862483a709941b741cb83a6072a16fc29105bd175e1e287488b770a042fb45b9844e14420aacf5702920a2c11f827102a916c60ca86108a030a042804579842e18ea0d1c53d03450cee12e8104800715e44c0857900060cec4b4457980060d061a0833712d9145e21b83fd88360ff2277c41b0909013e48585ff009e1be2190c41907ba10dc190844c890b0984082446584ba0ada1fec261056d0fce12f82b787ba0ada1f1c27f121505c610983fc800705c41f180030ffe0fcc447444b89ee16fa1f9c281083610dc22786950bb20fbc3448e551db21a2c72c890b11fa23dc0d584bd1d9a210445d856d0416263a1f1c171120506a612f8e4f016a27920b8c1a90a2e05c2190c6950bb211920d4c41b0351071e02280e2835306a40018fa7089e1a2472a8ed712b506a6001889a82e3106c40c80030fe2409c027882c829b052c0a68306828f0a1c2dc40e784fa09a2055ca0311a1000e00180ab121609fc27288268157000c055814701ce244421a84bd1175039e13f803f01ce3f141f1416784ba3b820a3c00301561064811803f1f8a) (q (ReplayFast.packedGroup 6 0x217207bc93b0cc221f2078ce5904c219242de81050ada13cc2f8404d87d2330a006c003009a00340788fc312c225941e4895b08320d14224868b060603dc1b888d081ef3964811895f159e0d4411740f181e2111c15f40f18006111c2719037083203e4090834501ee0f24224868b1cb2184413483f101e103de45580f7129d04864a989a1115e0f2482040f9888e0302078c419033e0ed2073c05900d1030614484be801b01340738131001a21840908964801b000c078800d0922217a006c0f1083210cc1e4844d0d1a179434585e90006003426b80f9012e0dec671820b0181003620c84330792113434585e902d6031429381a9001a05da0d4c49111f900361818345083210cc22686890cb200320bbc491129905ae146888112e2394449f40f1883210cc1e4844d0d1e1abc34585e90d12196406680f1024205ac03c84d7080e120427e416b90ea0a3442a852704921454427851d04e20124152829b03f233ca090c41908660f2422681210d15003628a851d065a3bd4024839319e6004c0ff800c8263039c20c800312c221f41468993086a17d434585e912e2104207cc05904e23d5c78982c51d263a4416381310a3d039e0268419000640dc07383c9089a03e4345886112ca048672c840a81f340dc07c812109222262090c4190792113434585e909b609a4334862906a608ac308817701ad03e681b83c9024222bc1a28f7901f1048620c83c9089a1a2c72c85e909b608ac56780f1910225c47bc893e81cf40dc20c89a112c221f44558a330d121a2c72a85e91db225c44a78f79127502ae76880f080d30a4407a80ef07f201a203bc9350bae2642034c24f014a095434840098522002407a404d809a1064001844700ee039c055807909ae0fe467a8ea700d20952055c28b1ed2082c0218419206e02ac1e4844d0d161a3472c85e5076a026c06040aba06e010c0554077809a1064001844700ee039e7e183dd089a1a2c72c80e71f4a2342073d0230b8e0e7203bc04d0832000c03b816b035210cc1e4844d0d16396407385910026162427a8120835323b4159899282d70a340228833209a0fe47eb800981e6015400440778832111c81b8077079211343458e5902d606a42c883230c2106a620c8f790ce2067e134832e82d7408c1de83e50166303404e809b113101de81b841900ee02ae2b1868b1cb23e944764077a0460ef4051404d809a000c03b8861015605ac43e83c909f902ae20c887d108a0f24180819e80ef013420c800303520334149805900ee3f0c1ee844d0d1617a44b880ab124a052475b8ac704ea06be0d7810c80ef06a40268419000605ac15e80eb20720cdc345849b0bd23de42c8807682d70164801816b1ead06a60268419000640dc10383dd089a1a2c2f481a90155081e0019037040e12e434585e91cb2106419083b506f62ae4314432184e23a32103c003206e10641ee89e907820c82051c5190641013600180a30b22013443e820710bd013600180a30b22106402682bd20721a2c2f48077840e0eda026c59108320c9c02690390d16396403b83650afd01de21989e90b220a3413882a5002616241138920809b0f7406284190fa2253c1368f6d0026264c2c38585086a0c0c19b85f51dea3c9c34585710bd2396473485bd00ee0132193c59108320f743088321064709a410388988643253c82088aa8147000c051832108320af481c868b0bd202ac7bc837a857b03f447640a38006028c15e832190fa218418083fa857b106415e896120720c04345836512490af614882711f2d045e1f483848147106400180a310fa215413488448147000c81b8419022e18f444d89e9089a09c444880a30d15045e00190370832045c1ee844d155e1a2a134c28709b5045e00190370832113c3448e5507ba045c4b090151205045e20c9037089e1a2c2f4897104e2045c14384db1276028e11084888007028c0018826816f0a04452404f84be107421b8281016e11340828477105d000e0018011009e028c4ac88a5050217da027c0030022013c051c0a3088601e40014267842609a20d8c4350bea048434a827d04262b82075c8e501fa21d2051c0eb01461fc2075c1b101d506ce01a8e78836306c40518003086e20fc519868b1cb2111c271840b0fd506c60d880eb886e028c00188190b2e0a04344868b0d2a098472a8e590bb2412c0758fa5102601241bf87f68363000c05184370b2e1a2c72c8fa50fee09c40218e8d0fd506b627f8888825b13dc47140e78832039a090c4bd1191039e7bc86408173052415e40a38146039c05c84af0b761392073c0e7017212bc31e845081970a3c06582790292011474184ad03660484086812c81cf1a2c72c80b901ce000c1da828f019609e40a48045057a3a0c08e816300ae06c2051c0a30172226a043c087021f015c00740b9883210dc19880b9021e10dc3448e551db2254c3458e590832112c08780a3086e1a2472a8ed91285043e0d6810e839704a462889b6821f039c05180030bfe1a2c72c810e817302e40d6c2810a2d047614780cb04f205240228327036612b428440b9814602e2087c28f019615fc7d288d10292274c0e582bc817310dc05c85970976234205dce591f4902e60018447021e047205bc25f017602dc4f285e7017212ca05dce4f04be02dc05d89e4835317a443089711d1a) (ReplayFast.packedGroup 6 0x3a24130880b04ea04442f0863109d60a64409820b0356075c4c740ef907a03fc41388190fee03bc21280ed0fe210b431f880b010b09dc565808504aa038207fc8270ffe1fdc071881881ef00ec7c740a7807e029a071c42501c5039e26a8ebb0319008e41e8827004620fc07380f112fe3e1401a807504e613dc21287f704d63e94363860f02be1ffc1458eff04160ef472888131eee202a078c7f701df03f43f540eb81be1fc2073c827107e360c07384f70fd61ffc20586c7105a1abc19c85150a86138441140e79b063d5c1058149051613dc20082710fd609b42058ddd0d8a00d430f8ea302aa05a4405810702c615d40e2406780ce007a071c19304fe130a011c023107a2064413883f04c22b3c36585d9153e1ffc071828101da1fc2071c425207e360c3fb4023804620f440c88270fd620fc20580fd0d7e1b2c3fb8e550bb22a7c3ff80ed0fe20a041bf804915d220b2011c827004620f440c87eb102620fc13e842709ee12dc07681970ffd008e41387f100461fac41f882d01fa13dc1d987f71bba1ffc0a481b2804720643f5883f0b76083401140b9817225c2065c09d0136225205ec0a310b201fc43540a380f601f4496404f8836013c0048003017a261c051868b1cb20c044d8893114aa261205ec00912b2000c004898701461a342e980bd1262013c52a89850ae615e47bc894a817b000c0048301130d013e00483410006002405e887104c2013c4c3843301461a2c34a85e91cb217648188971114a24c42df8ee1129606ac01a821f056e0a741f1815b02e6238205ec0090682002405e80cb12b221c4051868d0bca1a2c72c85e9079239a473180750ada076c4a5809d203d032e051868b0bd221c44b88930817b000c0048986817301ec56b40ab849e01540e8831d01fe08ec12a82011d31029e13c8045014e02aa051c4330931020e1108ee2801b0cdc0a3400981d6003420c80030012020c05180b908660f2422686890d1a1a5472a85e50bb240bc06580e305260f2402c80ef01ea025c1fc8acb00ea087c05e40e39116059c44c40cb88660f2422686950bb2342c07188c908de23f205cc94f11da084c12e80b907b6032a051c0a304c215ac20c80b908660f24082827d129a0cdc0d840b98916253c14c862f0c6a395432b89cf115601e44c984310be9028e130856b0832342c051843307920412051cd0b129e23b449d8917034e0974065825b028a0fd2041c419010602e405140e388660f24109844d020a1a24116862102f5028e13c8045014610cc1e484db089a1a542ec80e3015720cc06d83f9010a0c5c05540e38bbe2262051c04501c609e44a789990146084c1e980db0bbe01d404286330c160c62041c0b90ad6020a05cc27b1a1616ec0a48059031204cc05c40838832020c21983c90909020e49d902304622662004c0eb001a1064001800901ce03c4041843307921134344868b1caa396481780f70769020e47683db010603de02c807909ae0fe420280a505d206f2041c25d0832020c15b40f180121064078843307921134344868b0d2a395472c85d9205e03dc32482230ada0d8402a806881e31064476842307b61192073c003001a03ac004841901e210cc1e4844d0d121a2c34a8e551cb21764817811701ce0ed208bc32f04fe11bc1f788c281ef222c237888e81e3002447683db13260cdc25e40cb84ba106421182b6801303e400440a7808a09e416680db07fe02140cd811e801303c420c8433079211343448e55205e1a2c72c80090196047402c80a6801303c420c8433079211343448e55205e1a542ec800907de09fc811823112290026022827911220b3406d83f9001103c61ed80f701e224ec07cc0450446044473c824b0296090207bc4230106016408e40f187de18d432b85f5132503ae0068419000603c407580f710fa217c42784330792084c13e833a81ef097c07b84b90d161a542f485d91dc20eda07bc48b129e099c47640eb80060034078841901ee10cc1e4844d0d163964336800d000603c407b800d04be106421983c9089a1a2c2f480d71c9e01d450182950c960dec06286891caa40bc3128e590cb2000c2238aaf0c9216f42b6830b1dea03e445d85c7022e3b2c02c81ab0522077c0ee823d055e062428980eb03f607e41968393072a30f207cc433026103de43e88ed07b6280c2f4868b0ac503c620c80f901ee048421983c9089a1a2434a8e550c421764817816b01e2211442a885f02920a4c02c821304fa02740c48ff1023606ea078c44d0d1609d40788e8d1a1503c622680f10d1505ae21983c9089a1a24310827f026208b412f817b10bd04c613f82b6824321f4245894f0426097c7f88631155e125207bc56b01ee10cc1e4844d0d1617a4090827d047e217a090c44d0d2a17641f7810504be217207bc48b01ed03e607c8121083210cc1e4844d0d123954817816b0d1639640d58131108a21540f582610b7a13cc3c04131883210cc1e4844d0d1609d40d5813082e709d40a4851b03d505ae13f83fc8263088c4324121835621f402788ab0242245c0f5805902e5048609083371325048613f81c081f303e420c812108660f24226868b0bd204c43448e55205e3964338805906fd04c647b8fcb10a9048620c893b10fa25c42f4868b0c36264a07cc41904fe03dc21983c9089a1a542ec83ef07e6))) (q (ReplayFast.packedGroup 6 0x5343a540f781be41241468e51022a15f413882a501da14b42938a4b00be01740308139027e3b040b682cf004601dc28a80f705922fd203bc077132505966bd853f1c4904565258055048d041600c810481ff292c02a82de81ef145419e865a80bf017c07b801901fe04162158a4b00aa11040668fc506aa104c1838115090611ec2c781c881ff017c525804901be03b44888917120e10e419e82d910aa242c20583031d8503de02f80df051a03b401182bf020a03dc210890b10aa23f4181840b018a3f1435f80ff122d041648a85651ca223da07bc0ed1229017e07689110046017c0768917120e0b641e6833d09c23b0481e8c9f08c232aa02fc2bd01ee008c076805f07c2245202fc0ed1f8a23f40768165122a242c215835500be21540b88427020a18c20b2cbcd122903de07687ff058e0af407680f7058a3f1468581651a1605ec42842c781ee0b147e280ed007e23f42b288f6858b03b448b40f781ee0afe076891081ef0d4415e82bf00460f14162802306be03b448382c3092621546c182d11176066407b42c5857e008c1818339083e03b4296843906a20af416288551b0613dc222850d15ed0b1606283f71f990596109816510a90afe076890a857b03b4481417b82f6059215cc34b119d0ade2ba8573117d0ad66198d91016a2fba159c4f909fe2632156c4f910950a8627b84f9110906b60d688a2853f213427f886e813b026c04e8896841f083c0d385770735037e06f828d053e110c01182a11f8a05e411685651ca2067a14fc3bd01be047a14ec205043e013a143c27506490996132862b0a721504720428384be2e02001c00310ed09de0018ffa82ab000c0aa40238006008a08fc003023d09a60018d1084cf000c810425d8006407212dc00311b909560018ffc849f000c4a0424b80062042124c0031fa90916001897c8483000c1a4423f8006247a11bc003106108be001895c845b000c4cd422b8006267a110c003102d083600188068413000c49b42078006248a102c0031079080600187e683ff000c46641fb8006216a0fcc00311fd07ae00189a283d3000c4c5410b966a042a0efc05703bd075e16481d683bf02a435e41d783ae2f2c5e78541178907765f782ef17d5076e1a1833d10d1075e5988bc5178610345e741138a0a044a0e8c3d9042d024e2d985b50125073e11c8f14839b16640ac815b1695035626580d48397000c43f41c58b422b6a0e0c1c1096a28dc6cf85a31c8d07062b6866b146e38bc2d48da08377000c0dd41bd800625e20ddc5111a22176a0d9c591002506c6212863e835f000c45641a5800623c2067c3c31dda033a0cfc0031279066e47384f909ee23620bcc00312a105ae0018fea820f13e427b88ca8203000c48c40fb80062652027c00312c5002626882048007000c027883b0012013c180880a81b303140b540a18842028206ac28f1ea9033e21081008183360c06040c787a2207a053c0cf06b502862bb834f1dda0daa04fcd9302b234ea01dc145018a00ea026c49f11d5012e025883a801b137475a4009801a0e2c004804c80970e2c2c88f0f0025007e14980cd02922b1c13a81af0811002630381b71e62002200ecdcf073230a2006c0030019002600f8f79009e00241c580d9014e02cc3f882870836027c025835f0039027e1c5844714aa0f940e68c0d0142204a00ec01d014215a200ec6dd0fc60f1c20d801c80970e2c0e6804b083620bc3458107014239640cd404b88660e2c0e68236803f0364004804f033e029c3f8801f0866098415a8834803f098420d835f018e09fc21983c70cee40e427781b11f7e20bc2b6868b0416064c0bc804b013e17a407d85cf003e06942ca898f0fc10036027883a8013000c06c80a701aa106400487ed001a20a206ac003009e209200ec26d086e1be4417844d0cba0072033c05b00c9007600e806701a906c620d81ce8353170c55941858b2238fa053c0a70309067e0278818814f029c02782b91031066e7c8880e814f029c0c2c04f101505ee10988fc82e723b42c488c881e3261c2c4894a814f03c4053841b009e1fac001883b0a8a40e2078c04f01e21fac52a8827105a0ca441a40f181a603c44134161814a022206cc04f0ffd0136223881d009900ee2148263007605847d286bf0d92189c14f80d882d7069c141901b0c45058627f803b02c23e920b4c23b0411059e6588cc505f232520b1c0571f8d057e02c84d7136e02940a7800e82ab3d0448c41319db20eb477585f30b3604c20a3c3cf0a1d04c630e81d2824309f41e5411f8b22105c4a8411d851e072a083c7df01421f8a080c35106d103fe21c8fba81ef0b0c1ea8d4f08c2351a077ce51048a16aa075c4430201035e19c843d0309008e011883d01de03ac06b85c1118d035e4138d8304e217048019001048a1fac30684270be609b42f48e5901ae00d44cb816e81d703bc41e8023104e03ac15685c11f0e09bc3fb87eb101613fc07b40eb904e03fc35d834b044e041c075880b0fe2204c3f584ed138210ac41a410781ca1aec2e08227020e1fac3fb8dab0c19041e1a5842d1016204c2348601087e20ea07fc2250d7503be41e802301de03fc0838818822f3fe4420410781da360c3f887eb05023a2440582751e3e1fac304881281ff03fc40c410584da07a207fc83d01de360c3ff87eb04fe) (q (ReplayFast.packedGroup 6 0x140a065c823025624ac10e812110ce01ec4bb83cf037a032c824412b9ef20452090c11502420ef44aa412192ee208c0de84a9113e00ac4958231015625ca040c0810502295481489728103087c0114003800608041068081046d000e001820903f50466169904f05a104560d9814d12ed039e2ba819e8197025c281408384de020a003c007050d007e0f580e70496032c00f82470222072c027810d84da190c14b40cb8196092c073804f04aa0a5c3188e5903961d8c085c1a509fe07a2073c03f14aa008c0a383e50b8e05ac0c240cb84c209ac0ff40b5828608d40a2810103de0a4c10840b3884a09547c684ff034902b609b818c81473a840e9409d813205e2039c5a1024101ae07382e4801b0034025cf57029209c43e2813903c1003631d800d00d6012c22b8073029e07cc0a7815104a60944087842b06ae3df2046c5390a6632c2025c073179a077c076828b00d608f41528175052a04d409f8ec1142a012a044ce111c5e0bcc6f9404b816616440258013112630046058c03181e302426380270a823bca039c42b00d60944006845904a605440a7830708260d5c007406b801a0a2c07681df00d601cc23084590032008c0448061031204d42c04089885602b40594073979a01ac215800d0b820a2c07681df016601cc04483571d3208ec0da82a5026a062c748857b1cbd01ce5e681df00d60a2c00685c1052a06e4286807301da02cc011810f0312063c09b8eb11d220b4c085808d02e6032c1a1809d1341023605a879a80e7043c099818880db333c0b285330a62359a035c42b01460a2c0ef806d021e01ac79880ed1d7a008c061800d0b82143414a806100322f3412b8591054602340c58137026601cc1bb815480e7042c0b38125019601ca085c89300e63042046c1871d223c9408c814080db030c4bf800d0b820a2c0c4818f00ca04ac79884590a4202340368fce814718ec02380051e620232006c28b055208f415582c5001901ce6038c0317fe068c607400d85160aac154823d03be0894163800d04763abc0768139027e04d402e810f03163ccc039882b01663a62039c28b055208f40c5846b004608ec1558ab302ea0a5428883e700e607f414681d70cfa028c296810d091e042c08a807b00fa24e208ac87b00fe2172085c1db0342045430b85fb0215076e5ec8bd705e62f6a08ac1a102ae18545998fff166d028e0518be917e20be45fb40a3822a23040ed834301450b1e0ef828b001a0aa411e823b055603b4168882b01663a640dcc10f044905ce0dc82f905e63092065c17301962522006c28b1d5e2acc04a842b055208f4155800d08d20b160308224801b0a2c154823d05560034112c13503110036006806108d500361458eaf1566025422a837705163abc559809510560aa411e800d03be03b441580b3182a32ac65b804b19360bac449420388ea2bc20efc0a9044a1aec101828b025208948058f35047a26dc0ef8fac857f01ec18f42bd9f02067a054cf7f044a04a41018f7905160a947ab8f35047a26dc7d6805709a60af40a0811901523cda15ec54d0b850ad66b885311ae5080e1128202839b0734360428d86b20d740574203851e3bfc11d81290405096e2a4850c84830c3c4a28663048108fe1ec8972822b24fc03d811483bb2db46f783131b5d02d615a81dd17ca02d461341dd85de0be40ee80b5185d084e1098219047d091e027827f0201082603e82088423046c2cf41f9908640bc43641f5998e3b2465241c9800a0c1a0e0c38d071e30da0dccc3318620bac615417381960264450415586fa0702019c14b008200cc1828506815b0d540568ebd014e0e0423982d2822b24fc03f8878820b0414146852d022a01642e18613055204d479c41158a5a170c296852702aa041407f9003055635f408a8e0502e639143288e4b027634140ac81a482e70bbc29e8de10956392a08ac52d05ca3b2454d8e450a7a392a082c10502aa05ca082c52d01fe0a4c02c81b91d223a4c08a81490a1214b42e4852d069a041471184f703d1045629685c9022a03fa0dcc52d0b9203fc20481158a5a04520cbc197034905ce296852702e5065e0ca819903f105ee7038e3f05ea39220b9c5c919a905c66ff853d1bf1045612d850d069a388c082c33d0686091207fc0ff037903de0cb852d01ed01e603c83f9106503fe29680ed0dce149c66a852d00de171207bc6e71d49036629e8d7c80df03b429680d909c20a3472880df209215f403785110a4e1b9c2b380f680df412452580ff022a02c403780d909c20a3402a804901be017c22080cd08560064082874b04e21692082c86712da235c2b7894681ef0b245fd40d981fe0a347288a4b0092037c02f80f701b2248449a856f10b9036607f80df01b2217c7c0881281b303dc06c826300be05140ca828d1ca215d40dc81050d7e14445528c8481ef036407b80ff051a394406f884f1192230c3fb810504220efc47440d981ee03fc1468e5101be036442788c9118605cc10885750b5a3a0206cc05f01be412404b828d1ca203fc07b80d9149601240b8887d0ade253a0b8c0ed0a5a03fc293805f01be412404b828d1ca203dc06c8515032a35cc1738d590b2235ec16c814d8b12251a06cc993129a21d449a88e50b12084406c40f781fe0a348248441019a09c4152811503ea03dc215801904ae) (ReplayFast.packedGroup 6 0x12947a3814f00021294250806d1a960c445ad406d8c8e129c25284a100da0c440d0815911c501b667b8b6b02ae238a000cc9518b601746358c8d188a2e1c264817d0bba00041264037992a04ac6514017815207a400b80a9094200dc03688e10046054405489570332087c09f8d3c80db00dc05484a7094a12842518153189e33340fb8c94806f005c0a880a9094e129425084a309ce13e429f853111c2271c323804100da255c01b802280db11cc23880eb0a4a3b040694037843e09846c180b7006e0a5c08681c30c5e39540fc4037843e02dc0868b1110d5005e0a880a9094e129425084a3006e09140e1806d030a008c09f8089002e24c2044c2431ca101b60548333094e1284273847308e2271c0258d831ca2148c04a8023011202f429f853917f100de0a880a9048a00dc05483330942128c273847308e211d42c680d701e2333c03684f90a7e3c1c7948d7f1ca2003402582b681e321c41de80f0806f11c423a858d0152008c00980f11f0200da06bc13f0555034e6a6812b1ab102ee0cb846102cd01be216883301a602ec753803511da01bc52a89871326266419c8303032101be21680bb19ea01d4069806f130e264c49d88ab09f6035c1318917001a077c4cc894f0326008a05dc0bb12c1064e20f820e81a702ec4d08961069610b467a85c108d60f9c1bb817a817710b441980d311da02ec45580110846245c0c981b11622266205dc0bb03ae24ea05dc023130e0a04216883311da0fbc05d8630836321f452a81d9127606c44c341d994aa408c45588ed130e24ec008821b06ce245a067ce591f4a033a0ebc42d0109075669b8bbd1c96380c3b38c3883a7263427f88e28383069c6e94187830e26820dec29f109e13ec1564107820e0acc46741b99ec2046475a41b5993632dc0958caa82e7326c665814d196d05ae0b9816a834704cc66541978346065c649812b1941065e0a681431919048614e8ebe812718dc0e58c7d0242065a01cc039012506ce090819e835b01640ee41a7810204c46fb409d820a02740d740038a22000c04a8bf2834732746478133195d05860b0815f82be04cc0408d528343129c2528b4c831708a475f418982562e1a0c3c58912a505ae649816b197105ee65b8c9b029a04ac0bd8cca819f07b4427407d80fa033a0c2c4f911c9033e067887282f70b9c65540fd834a03f40f4416782ce328465c8131192505ce0b9814d010232b20b9cc9101fe323a0b5c0b9195d059e0b38145010232320b3cc9f026632420b2cdd7017238b20b0cd491aaa04c46b4415f9a8e05146a1401d803a36ba0aac5c70205020617d808082a30cf4040414f866a02020a6c2f90101051e1e68080828b0bd4040414385e602020a0c2f1010104ce177808082630bb4040412b85d60202091c2db010103fe17e808081eb03fc07a4117857207fa08ac2f9048101be037810480bf017c082409381260d1a05cc2f70101028e1eb8080813301ec142809901460fb409840a3843a028c05c859b073d043e15e81ca81ff070461a83991c5d03d66188ded072237ea076c2a103590396132862b056a18ac29a853b1aed02c605886b7015d0346087818c8197138404040c98062019205ac00500b502a61a18080811331d463b853118dd01e604085e31935016616c808080a30e9c0288b4f02b22dba028c15702b633ea008c0ed00220144054816b0b2201e402c80888167051c102408987ca031c11385b904d238ea02cc0ed00a202a40088059052603d41fc840309ae3b441f4838280f303b402880a90022016408281eb0b2205ac14980f509ae0a94155823d055e0ec42a8854d01020fa441b808880a3032c0af80ed040a03b402780ed042609840688079034a0164076825509ae025c00880e5033e08ac0bc81e9034e02cc27f8fa50d7e18840f880b503de162c313811b01920b2c02889ef04b6278a068c1cb040a10a402782550cc2067a065c01101da057c0408ec1019640ac09f83e902d616440bd40cb8b8e092c0b5896e81170b0c040408387be02060408955037a020c09180cb01fe2f32041c82301a2022c433843b1256208c041808b10ce03444ec8972810704540de842b01a2022c4338e6900ea032c04183e106aa075208ac0d10116219c08a80751cd1045608a8947037a022c4338e5b0ada398c41181170d7d03462f786cb037a022c43380d10b8225ec205896881a3048c06881bc8247208c045812310cd03fe07f802e822f395444f8fb71db1034641580ca8117034406f889f04e606f404585c105520a244a3827b1f0a01d4065896d105610f4011823f042d022e4bd81bd01a2045c4b48425025616dc804856d0ae6032c495808b12e504ae212897f006a1b1c32a86a112d9045e27b896881ef31f429e8cca81a32554040c0d1010203dc48340d181a202044bd8117120e25cc13f8b10822f06f41a581bd179a032a068c081037a241c13f819304c2235c6c188671d1224ac09081110a16251a040c96901a2020407e88668103045c4b484250c7e02044954117837a03b444f40d18256235c44f81bd1b06219c00c82811d1224ac13a8117042a03444a3412b81da06f2090c22303b1032e4118977037a048443380cb12aa0a0c44f84411eda3e044b9892b022a0a440b0837881970484433897710460f3c095892b00f60874065889f0136)))) (q (q (ReplayFast.packedGroup 6 0x2c1038f81039609e4022857500aa14b4811883301b608bc288841500ea0f640508b7d1c4e045400b400b852a007c10280fb012204041478003035e168413081290016088c7cc8097053a1402005c261000606bc2d082050166002c14c85010c5e18cc04b8e550ba60714024811d01ce160c04185ae8123000c0d78261003e0ac40d2807b033e06cc07c81ca80e7000c0d7401f8006013c0d78179003e081201fc0910349007e13080728007000c05f80c5041602d481580c70276000c01f81cb085209b408280b5003e004412380cd009e0a646b5863102b617840d240cd807e03340e540c7807e072c0088247020a07ac02a856109e6031a01fc0b5000600fc08f40cd8022091c063ca0d009d031605a85ed024102d600180b5017f127408f40b58006093c0c540b384ce000c12a408b9c32370c0408e0e8013021c00484e8810f000474a40858656325c0998cc680ab0154042407b84fe08643b040558696022c0278055069604041a580e303d101561a581e906960ccc02a80b3069601540d2834b00f613fc7d286c70caa03ec217842506660c0c7bd831b058200d479d80e1010e08e411e818f0a9602f2045c07b0c76022c1a58055066602ce0e58425034a03ec181897481170d2c0f4407b869607a41a58425066601540d284ff1f4a1b1c32a822d011601ea048cfa503d102161a58055034901ee7bd80fa80d30af401140599ab604cc6a7405580aa15442a5834b00d209c407782a9004601640e74069869601542a5806903960a7401181e9009e3e040cf81b31d3609542954069808a408c74d81ba80ab0d2c03485c700aa018c14e811305a6326c2e38ebf195604fc0d14069869601a403d822704e2011406f804301b6260c1f581010122031c05a8135173d01ee1a5802300d2089c087406980d20aac2ab80631d3501a61a580230556155c78e8059808a043a02ac05506960184031805904e211b4155405980d63aec0aa810080ab0d2c2ab806302da073c09c8e870b8d00e601c80b90102357a01ccd4501fe3522001cfc50022015412385c7000602ac0e5810503d60a44066829d040a013c115825f0962283414c8429079e067c279862f1ad606ac07d8659006a10e40348513075200e402c807a8073158407e84cb007101ee199832d060607a2034c55b05ce0fa402c8df480ab008c7bc8fc5000602ac0e580550416067c21480c500f608ac0f480e701f60f3c1818e9d0d6a10e435f86c50cce17941cb80be80ab3de400180ab03960a44743819f034a07a407382be8017008c10c819e800701540058fc5000501567bc8fc50b8e02cc1ce400b852201a402a8109010a003c052800a8213037c7e285110b8e09a405983e51c79000e13483e50166000a078c0011e4902a6215837706da0dd41b9409f813e118405440eb828a04c46398ce918d502f605e80d78996153c069c00109d102f679980b7992a33140998ca2815302a405b8df70256385205bc14d0266379a054cdd31b66050c6df409f813e069c0e081451b65027e6e48e29026637ba013cc950262328a00dc6391ab9000609b847105ca04fc000804d0942027c6c984a31c42129c62484a51b7e006c7ae85f90a5234a42738de7004e297c05e86810151027e05b804d08e20b942538001189204fc25284a10946034c30185fb013e3512069c13f0002129405ecd3b1a8a34246a88131004e0e247918d5d1e02307c0f18d67075e164a05bc48f094612842528001027e01342538c4902b202dc2fe86190bf214a423882e509ce3a4432f819d0a6637a452f8d2a816f027c08490471b0102a60ba8d631c3d027e00d89a5013e3d746b281591c41026e2998e051a7234146f082dd177d023e2998e391c0a04c46f040898a663352028cd4f1ab604c46b7404d816e11c417284a7094a1284273848f00c2018c028804d1882170c23080230ab202a40418b5f1a8e0c4c047404d80a202dc273804d0b86118401780230a661b0c0418cbc809b0144031864700c202dc25384a50942128c27385cd01121564470802308c201340418462809b03b401183130116066c0e18385009a3c5c0a3809b1671014603080b708e20b9409b813f094e12941558051053a35046c380d71b19014609f80630c8e018405b847105ca04dc25384a50942128c273848f017a034c02880eb18822d945d5831302ba023a075c0d701d633845a98b9d09920c4c0ad80151df503ae0df81590212238409685f90626048c2948b5714c62cba06bcd1719e20b745d6405180a223841898b7281a7008c0318d4f1b72034c0ac815b1699034e470812d00b201340e1819b0146119a05ec6e111c2378c1898b55165a2dc45b182dd16a102de23882e5027e128425184e7017a02dc7008a59026238cc2308e4c816f139c250813f08e20b9405e80b7026e04fc25384a50942018403182ab01a6008a05bc4e70942129409f847105ca02f405b8d8b1b0a04c46cc84611b4902de27384a1026e171405b8d371af205d40bf8d631c9502de25084a5094e04dc23882e51a6e377c7018d03016e297a069c4610ab231d40418dc919fe37bc5db90531a5d02f630985cd053a369205bc01b152902a65d38ba302622e92044ca4b0b8901b622f8478802f15d42d840018942139c2388017131a0004186812b05ca328a000c137002e139c4c684a70942) (q (ReplayFast.packedGroup 6 0xb5403d800301ee02f203dc059000a332a02cc04105aa000c02a800b000a18b404b82e500b214dc03d409780aa3d2a005c00b017a000c29e80971e66016204bc0451e66057a005c0030016014c297853d008a35340408f5a8017000c0428045013e3d6c07e800a810b392c29b8d78809b014c721404180820134665800300aa3a44020804d00a611c404285371af20b3c1728058810b000c02a8e910082013402984711c960b3c172807b9bc204cc702405380a614bc06c40539c8a14cc6ba404180aa3a442388003008a001417282d101a63d6c04f81610a6614f408081311ba90086041802280070084001802f80aa3a44169402180060154361800300420154031898d005e011479980ca805f000c01780d702cd00be79980028043000c02a88ee8023325c646832b170d000e03180210006030c765805505a60b44255847300d205b42ac802f1112019c00888b90082169c18b835708f1010604b829a805f01540108ecb00c612ac0b6855911c600bc08b82d10046010405980db063a08e412c893f02c601ec45c4041805e045c02a898d109e098410f8b811dce23ac06786308043000c05082e50042011403c40218142059a001c055131a018c23d80b1008201d402284c501be00640018ebb1d820e8405380c308f203442d38103120a326a001c0550c5a1314050898d00c6000c05b806101c204cc0428b8718d62cfc64b81810042014c51d40e196820c4c6464085826602145c340df80c602c40398ec100aa1314022862d01422634065c003195604cc64d40b181623aec23880a105a6059a058c0b10046018406f40b180c2063402a891a81430154050862d09a200bc03180610196008c0c6813d027e02c406fc083173d032e05084d100c2063402a862d005e018c09f8045027a008c08180b182da240445c821f039902b603080ac814b133c06940a180aa034a04bc12f0141017e081805e80e303147608cb702f632ac0a18ce91995013e0338057009e01a41f34001898a0002036c023012e011400280e500da0b4406a8071198a32c40a18ca280e33b2c4c680ed037a109c2ac88eb11721b6c2548127020e089c054406d808a065a019c413074601c40588317015d007614880a506f100160198005008a010c2a984ab00da065c2798401003200741d2406d800a00cc0228553095601b2064c10517dd01b676081968097180c30285fb0c3226940ce8c6a806712ac07088f30175007620780c910710016002806d00b60382002c06d00b618b4069850d04e21fa425584f301ce0aec20081610b1e00bc025806100463c6c019800f000a0eec00e86e90106032c715401d81ea00740a3853701bd01b625585c50aa600fe02a816a803b007401f838d071e30b201fc2ff1849001601f800500e220e4036410597d604cc5f240e99c1235745d98c3f1a49037607480dc820305c429b85331bed03f604085371bb503ee2a0853f1c5103e60b681250ab22382043c09101a6021c32940ef84fa1232045c08b02ca03fc0a68dcc803f007c6488c9f025632b2074c0e9028202e46a140e99aa204c46a240e78176015a005c0810015038e5d48081174500e601c8d6881c318b417240df9c5604cc6f840dd9aa635740958d46800306e4000406d80da000204fc09f000101be037800081b71ac400040cf819e000205dc0bb000102a60548000816302c400040d582320002006c00d000103367cf8000805700ac00040c7890e0002062c1e7000103065098000817f3e1400040b5a0920002059cf71000102863598000813b20ac000402f805e000204bc0dd0001024e5e68000812310fc000408988ae000203ac455000101ce1f0800080d310ac00040678882000202dc5c10001015e2358000809f11a4000404588c20002021c45d0001010622d8000807f1164000403b885a000200fc01f193a04c4647401f828202e4646400b9e66151c6a5852f1a99001e0f28000800733145a283131925000600580010046000c00f81cb0182408c00381790aca08b2003c007033d007e0348007800e000c01f803b000209d408882271dbe003a003c0070002000c0f5801f0b9203e4049403f807e170c31b403f800e000c29382770046000c0f585c3013a30ea01dc0010296010473c4007800209d4001800700ae00ca003c03b0002052400f828f1d66001a000c0010016077c039800303d600fc011809d0396042c2d0825d01d217cc72c8762807f000c00584e3000100ee145800303510006080800303d606940ca800303d6000406585c31ae900d626880d280030004268800301a5000609f8001000613a426585c3007e00ec080803505560a7201fc0030b860aac00f403b8006000409f84e9010e035201acda71a8205fc68b401781123342001c017003e000c0d7817904ba00d40e581e9084a000c0d780fb0b4200ec0808ed70be6396474e803f033e071c0228205045a413403a81d08077000c0d78043007e1afc72a803a806b005c00181af02f200d42f985a100773b640114035803e17a472c89ad1d021d8c01a819f09e609bc07e816f1e8a052c02a800300cd005e0058f790016077c0808017009e072c0cf80030492069401d81e8809f0ef4005c00b009d005e005804f1ef2005c02d80690395016e13881df00aa000c02290230d5a036c4c4805a802f002c14e82210b8e) (ReplayFast.packedGroup 5 0x2c0a1814d17c5002e5f6812b17cd00260448070800f00840048ec1193e001c0018cb9028632b2003cce9000d002600382d10006024a003c0070042000c07380150012002c6ae8bb31c12017479980571c1a001429b801e8017000c00a80090016006c02e801700ad006e5da814d175d005e00280fb003d005600d800301ce0094760801502360124001801b01ce13540c680170042002c0be8009012618b423e8f5b011615cc48940258006006c17280e6803f17444c6401b8012034c00b8021002a046c02480090006133c26580dd031a2e7c012890f0a7237c40958dca802f008400a811b009200240018dbb1aba05f400f801708f6133c26584cd1bca06347068e110656243c00d8e0b027a04fc6248d8f0b3a414c707815316b1005e00b801f802a000c0108dbb0012039c17280030236012407486030bf6357426c8d95027231241b1862d1c15005e00480d2802b005400b801f017203fc0a08d1f1d92346200fc0031a3602040988d271d92348200bc003026e3aec0734015800600542ea8015002e053400f8ebb1a59007e7648014802f005475d8d1c802b002400180e7002a00d468e4015802a000c0738009025600d469140158006039c00480351a49002e0018039029a351a004c03f000f000c764801e8007005c0018055000e3b241728ec11e6618b403980211eb5001e0018055000e33a425582d300123a440134009800e33a401184ab0006011400480831eb500260178007800e02ec003800b01e20022005c0550069002602a8017000e00240228023000a0184031818d001604f40b68559116a22dc45980830359002602280088017018414d400986aa021a003c06100060154003800b002a009c02880d309a2017c02a80170006009c09f8019015a034c23d8075080202740308069001202bc0e480328013034c26884710012075200ac0550c5a034c03c400b800e015447780bc800f018400580d7000d002e279801706be018c0058b7b1aea2eec6ec802902b60c4c00a849714da00f2003c4f300c2000c02a805300a2034c09e84d10136001a013c04d00a6021200bc05500b21b0c00b80550c5a034c02c401780b23b2400b804500b2137c02082d5000601ac01381f50a66328a013c0270a66325c0988cbc804f009c65d406b808a31b40758c70802f31f400b800280a301440478e031bbe04c471a40598006016403d809700d60114799804c80d7025c75d807b00b2010416a8063013e35c45b08d4905ca34346b4831309aa01840718d7300d6008c0c180a31211027e04b807b00b2000c7998cc70a66331204bc04105aa059c03d80590006011402680450082))) (q (ReplayFast.packedGroup 4 0x6245c4402780060f9c2e28070804700bc0194005800a2e64032401185ae000c05d854d0016004409583b8800b000c0028ce909e2157200ec0670039004e1018012802f06140e9400b806a005c0058f8b1269002e0118039006a00ac00b800307ce00a443a800b05c20b8c75d80b5114e02644a68169054d002e01d8039036e00d4001802b07ce00a404a8991004601fc10e8017001604fc013403b806a000c015803907ce00a401182c10079002e0018561059e002a01cc003002e01c201ac017000600ec063895b006a031401c806e806b008c10f8017000600ec0638034807721d40118f6d002e000c4c880c5009e00ea015c017005500f643a89910ae60c544ec402b8006015a00bc03f00b600ec01f899302ee00f401f80230056000c03380c1043e3b0405588751f0224d41118c830152005a015c99304c2264403b80ef00fa25340158874807f00f400180930046264410f80ef006a3f144a6403d80b6256a01dc9930073256c41684a9114d00d64c88233114d00ce1f38006805f000c03840298076016c066402797c22f740958bde803b0a4400e80f2804b09c409e813f12d60014155400b80160322010cc5b18be04ac62e401f800631bc636812b18d5006e2398471001a148a004c0030011005e63f812b1901005600181968017) (q (ReplayFast.packedGroup 3 0x32746248a5f011a056402540138a7e053c4c64011800a002c069862d0002000c01b8cb0801b00b40324005800a002e0008014800b00ac2a98001000604f407c802b0a9a0004001805d00160ee401480110f9100060028001000e3d8406a801305a500160028ce9000612ac1698e9101c9000600280071ec233a4004802301aa0b44000804305a6061c1b683090032007420980270036003405f82bb00da00b40234005800e33a4004800300460b44255804306da157400c8309000a104a004c0070122002401940238056000c011802f014a05ca017cf3300063b242af402b800606d4011c0030046031416840299716) (ReplayFast.packedGroup 2 0x8c00c80070086000400480031d820b941d08a4f08260014007803100190016003802300020b9423d8ec10032010c00480a68003001400580110046000400b80250b89000600880050016034c31684d10d860004001813d003e0084009865f1966))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22293 : (runProg 6 (evenMask 217) (s22293,get4 s22293 0) p22293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 53] [12] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [12] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 57] [12] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 53] [12] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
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
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h63 h64 h68 h72 h80 h84 h88 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u67 := (R u84 (R u72 (R u68 Z173 68) 72) 84)
  have u66 := (R u84 (R u72 (R u68 Z179 68) 72) 84)
  have u76 := (R u84 (R u72 (R u68 Z184 68) 72) 84)
  have u8 := (R u72 Z353 72)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s22293 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4979 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1407,Z6224,Z1407,Z1407⟩,⟨(R u109 Z2317 109),(R (R Z7294 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3498,Z7788,Z3498,Z3498⟩⟩,⟨⟨Z478,(R (R Z5189 u63 63) u127 127),Z478,Z478⟩,⟨(R u29 Z1556 29),Z6430,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R (R Z7435 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3737⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5538,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1840 u4 4),Z6624,(R Z1840 u4 4),(R Z1840 u4 4)⟩,⟨Z2757,(R Z7551 u64 64),Z2757,Z2757⟩,(R Z4154 u102 102)⟩,⟨⟨Z1158,(R (R (R (R Z5795 u63 63) u102 102) u103 103) u127 127),Z1158,Z1158⟩,⟨Z2184,(R (R Z7068 u16 16) u80 80),Z2184,Z2184⟩,⟨(R (R Z2998 u124 124) u126 126),Z7689,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5017 u76 76) u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1440,(R (R Z6308 u16 16) u80 80),Z1440,Z1440⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7341 u88 88),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨Z3572,Z7809,Z3572,Z3572⟩⟩,⟨⟨Z531,(R Z5279 u102 102),Z531,Z531⟩,⟨Z1639,(R Z6474 u88 88),Z1639,Z1639⟩,⟨(R u113 Z2549 113),(R (R Z7455 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3811⟩,⟨⟨(R Z957 u20 20),(R (R Z5597 u63 63) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1983,(R Z6688 u64 64),Z1983,Z1983⟩,⟨(R (R Z2834 u103 103) u127 127),Z7597,(R (R Z2834 u103 103) u127 127),(R (R Z2834 u103 103) u127 127)⟩,(R Z4223 u103 103)⟩,⟨⟨(R (R Z1226 u8 8) u20 20),(R (R Z5859 u63 63) u127 127),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z2217,(R Z7106 u64 64),Z2217,Z2217⟩,⟨(R u60 Z3061 60),Z7721,(R u60 Z3061 60),(R u60 Z3061 60)⟩,(R (R Z4556 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z5062,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1488 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2412 109),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3639,Z7833,Z3639,Z3639⟩⟩,⟨⟨(R (R Z590 u4 4) u16 16),Z5439,(R (R Z590 u4 4) u16 16),(R (R Z590 u4 4) u16 16)⟩,⟨Z1712,Z6538,Z1712,Z1712⟩,⟨(R u49 Z2587 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3874⟩,⟨⟨(R (R u84 Z1037 84) u88 88),Z5658,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2041,(R (R Z6937 u16 16) u80 80),Z2041,Z2041⟩,⟨Z2859,(R (R Z7642 u64 64) u88 88),Z2859,Z2859⟩,(R Z4336 u102 102)⟩,⟨⟨Z1323,Z6078,Z1323,Z1323⟩,⟨Z2244,(R (R Z7173 u16 16) u80 80),Z2244,Z2244⟩,⟨Z3310,Z7744,Z3310,Z3310⟩,(R (R (R Z4619 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u72 (R u68 Z386 68) 72),(R (R Z5147 u63 63) u127 127),(R u72 (R u68 Z386 68) 72),(R u72 (R u68 Z386 68) 72)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6380,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨Z2478,(R (R Z7416 u16 16) u80 80),Z2478,Z2478⟩,Z3689⟩,⟨⟨(R Z721 u80 80),(R (R (R Z5480 u63 63) u102 102) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R Z1812 u100 100) u103 103),Z6578,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u60 Z2645 60),(R Z7500 u64 64),(R u60 Z2645 60),(R u60 Z2645 60)⟩,(R Z4078 u76 76)⟩,⟨⟨Z1120,(R (R Z5742 u63 63) u127 127),Z1120,Z1120⟩,⟨Z2150,(R Z6976 u88 88),Z2150,Z2150⟩,⟨(R Z2892 u88 88),(R Z7662 u88 88),(R Z2892 u88 88),(R Z2892 u88 88)⟩,(R Z4384 u100 100)⟩,⟨⟨Z1359,Z6148,Z1359,Z1359⟩,⟨Z2269,Z7240,Z2269,Z2269⟩,⟨Z3417,(R Z7765 u64 64),Z3417,Z3417⟩,(R Z4906 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4987 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1412,Z6252,Z1412,Z1412⟩,⟨(R u109 Z2321 109),(R (R Z7298 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3505,Z7797,Z3505,Z3505⟩⟩,⟨⟨Z495,Z5218,Z495,Z495⟩,⟨(R u93 Z1580 93),Z6438,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2518 113),(R (R Z7442 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3758⟩,⟨⟨(R Z905 u20 20),(R Z5552 u102 102),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1931,Z6640,Z1931,Z1931⟩,⟨(R Z2782 u126 126),(R Z7570 u88 88),(R Z2782 u126 126),(R Z2782 u126 126)⟩,Z4162⟩,⟨⟨(R Z1195 u88 88),(R Z5807 u102 102),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2188,(R (R Z7073 u16 16) u80 80),Z2188,Z2188⟩,⟨(R u60 Z3009 60),Z7697,(R u60 Z3009 60),(R u60 Z3009 60)⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5030 u76 76) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z6314 u16 16) u80 80),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7355,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,⟨Z3591,Z7818,Z3591,Z3591⟩⟩,⟨⟨Z554,(R (R Z5297 u63 63) u127 127),Z554,Z554⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z6484 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2553 113),(R (R Z7459 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3821⟩,⟨⟨(R u84 Z967 84),(R Z5613 u100 100),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1995,Z6704,Z1995,Z1995⟩,⟨(R (R Z2838 u103 103) u127 127),Z7607,(R (R Z2838 u103 103) u127 127),(R (R Z2838 u103 103) u127 127)⟩,(R (R Z4250 u63 63) u127 127)⟩,⟨⟨Z1278,(R (R Z6042 u16 16) u80 80),Z1278,Z1278⟩,⟨Z2222,(R Z7112 u88 88),Z2222,Z2222⟩,⟨(R u60 Z3068 60),Z7730,(R u60 Z3068 60),(R u60 Z3068 60)⟩,(R Z4563 u100 100)⟩⟩,⟨⟨⟨Z300,Z5091,Z300,Z300⟩,⟨(R u93 Z1492 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),(R (R Z7403 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3651,(R Z7842 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R (R Z5453 u63 63) u127 127),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1735,Z6548,Z1735,Z1735⟩,⟨(R u49 Z2591 49),(R (R Z7477 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3878⟩,⟨⟨(R u93 Z1070 93),(R Z5674 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z2056 u8 8),(R (R Z6944 u16 16) u80 80),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2868,(R Z7646 u88 88),Z2868,Z2868⟩,Z4350⟩,⟨⟨Z1335,Z6088,Z1335,Z1335⟩,⟨Z2249,(R (R Z7192 u16 16) u80 80),Z2249,Z2249⟩,⟨(R (R Z3314 u126 126) u127 127),Z7749,(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩,(R (R (R Z4648 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z434 65),(R (R Z5157 u102 102) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1508 29),Z6392,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R Z2485 u80 80),(R (R (R Z7422 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3703⟩,⟨⟨(R Z747 u16 16),(R (R Z5493 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6586,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R Z2675 u100 100) u124 124),Z7512,(R (R Z2675 u100 100) u124 124),(R (R Z2675 u100 100) u124 124)⟩,(R Z4100 u76 76)⟩,⟨⟨(R Z1142 u88 88),(R (R (R (R Z5760 u63 63) u100 100) u102 102) u127 127),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2159,Z6994,Z2159,Z2159⟩,⟨(R u113 Z2933 113),(R Z7667 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z4392 u103 103)⟩,⟨⟨Z1370,Z6154,Z1370,Z1370⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),(R Z7256 u64 64),(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨Z3452,Z7772,Z3452,Z3452⟩,(R Z4917 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4997 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u60 Z1417 60),Z6272,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2326 109),(R (R Z7302 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3538,Z7801,Z3538,Z3538⟩⟩,⟨⟨(R (R Z509 u66 66) u76 76),(R (R Z5246 u63 63) u127 127),(R (R Z509 u66 66) u76 76),(R (R Z509 u66 66) u76 76)⟩,⟨(R u93 Z1591 93),(R Z6454 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2523 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3762⟩,⟨⟨(R u84 Z920 84),(R (R (R Z5565 u63 63) u103 103) u127 127),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1940,Z6658,Z1940,Z1940⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7577 u64 64) u88 88),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,Z4175⟩,⟨⟨(R Z1199 u88 88),(R (R (R Z5822 u63 63) u103 103) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2199,(R (R Z7077 u16 16) u80 80),Z2199,Z2199⟩,⟨(R (R Z3048 u124 124) u127 127),Z7706,(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩,(R (R Z4512 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5037 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1473 29),(R (R Z6321 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2382,Z7364,Z2382,Z2382⟩,⟨Z3615,(R Z7822 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R (R Z562 u67 67) u76 76),(R Z5421 u100 100),(R (R Z562 u67 67) u76 76),(R (R Z562 u67 67) u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6508,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2557 113),(R (R Z7463 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3830⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5624 u63 63) u102 102) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2001,(R (R Z6902 u16 16) u80 80),Z2001,Z2001⟩,⟨Z2843,Z7614,Z2843,Z2843⟩,Z4316⟩,⟨⟨(R u93 Z1292 93),Z6050,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2233,Z7138,Z2233,Z2233⟩,⟨(R (R u60 Z3078 60) u64 64),Z7735,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩,(R (R (R Z4587 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5103,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1496 93),(R Z6356 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7407 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3672⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5463 u63 63) u127 127),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1760 u66 66) u100 100) u102 102),Z6556,(R (R (R Z1760 u66 66) u100 100) u102 102),(R (R (R Z1760 u66 66) u100 100) u102 102)⟩,⟨(R u113 Z2605 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,(R Z4050 u76 76)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),Z6956,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2874,(R Z7652 u88 88),Z2874,Z2874⟩,Z4356⟩,⟨⟨Z1349,(R (R Z6112 u16 16) u80 80),Z1349,Z1349⟩,⟨(R u60 Z2254 60),(R (R Z7199 u16 16) u80 80),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨Z3325,(R Z7753 u64 64),Z3325,Z3325⟩,(R (R Z4689 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z447 65),(R (R (R Z5164 u63 63) u102 102) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1528 93),Z6410,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2506 113),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3712⟩,⟨⟨(R Z772 u80 80),(R (R Z5502 u63 63) u127 127),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1823,(R Z6600 u64 64),Z1823,Z1823⟩,⟨(R u113 Z2719 113),(R Z7521 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R (R (R Z4119 u63 63) u76 76) u127 127)⟩,⟨⟨Z1146,(R Z5770 u100 100),Z1146,Z1146⟩,⟨Z2171,Z7006,Z2171,Z2171⟩,⟨(R u62 (R u60 Z2957 60) 62),(R Z7673 u88 88),(R u62 (R u60 Z2957 60) 62),(R u62 (R u60 Z2957 60) 62)⟩,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z1383,(R (R Z6173 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u45 Z2302 45),(R Z7271 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3460,Z7778,Z3460,Z3460⟩,(R (R (R Z4936 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R (R Z5011 u63 63) u76 76) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1425,(R (R Z6296 u16 16) u80 80),Z1425,Z1425⟩,⟨(R u45 Z2331 45),(R Z7320 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3547,Z7805,Z3547,Z3547⟩⟩,⟨⟨Z518,(R (R Z5257 u63 63) u127 127),Z518,Z518⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z6464 u88 88),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2529 49),(R (R Z7451 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3773⟩,⟨⟨(R Z934 u66 66),(R (R Z5580 u63 63) u127 127),(R Z934 u66 66),(R Z934 u66 66)⟩,⟨Z1947,Z6668,Z1947,Z1947⟩,⟨(R Z2809 u63 63),Z7588,(R Z2809 u63 63),(R Z2809 u63 63)⟩,Z4194⟩,⟨⟨Z1216,(R (R Z5842 u63 63) u127 127),Z1216,Z1216⟩,⟨Z2209,Z7086,Z2209,Z2209⟩,⟨(R u60 Z3054 60),Z7713,(R u60 Z3054 60),(R u60 Z3054 60)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨Z265,(R Z5043 u76 76),Z265,Z265⟩,⟨(R u93 Z1484 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2393 45),(R Z7391 u64 64),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3620,(R Z7829 u64 64),Z3620,Z3620⟩⟩,⟨⟨Z575,Z5427,Z575,Z575⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6524,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2576 49),(R (R Z7468 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3863⟩,⟨⟨(R u84 (R u68 Z1029 68) 84),(R (R Z5637 u63 63) u127 127),(R u84 (R u68 Z1029 68) 84),(R u84 (R u68 Z1029 68) 84)⟩,⟨Z2033,Z6925,Z2033,Z2033⟩,⟨Z2850,(R Z7629 u64 64),Z2850,Z2850⟩,Z4326⟩,⟨⟨Z1310,Z6064,Z1310,Z1310⟩,⟨Z2238,Z7154,Z2238,Z2238⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7740 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩,(R Z4602 u102 102)⟩⟩,⟨⟨⟨(R u72 Z334 72),(R Z5118 u102 102),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1500,Z6366,Z1500,Z1500⟩,⟨Z2469,(R (R (R Z7411 u16 16) u80 80) u88 88),Z2469,Z2469⟩,Z3680⟩,⟨⟨Z696,(R Z5474 u102 102),Z696,Z696⟩,⟨Z1770,(R Z6568 u64 64),Z1770,Z1770⟩,⟨(R u113 Z2615 113),(R (R (R Z7487 u16 16) u64 64) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩,(R Z4070 u76 76)⟩,⟨⟨Z1108,(R (R (R Z5724 u63 63) u102 102) u127 127),Z1108,Z1108⟩,⟨(R u109 Z2121 109),(R Z6971 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2883,(R Z7656 u88 88),Z2883,Z2883⟩,Z4370⟩,⟨⟨Z1355,Z6134,Z1355,Z1355⟩,⟨(R u60 Z2258 60),(R Z7230 u88 88),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3339,(R Z7758 u64 64),Z3339,Z3339⟩,(R (R Z4707 u63 63) u127 127)⟩⟩,⟨⟨⟨Z465,Z5174,Z465,Z465⟩,⟨(R u93 Z1534 93),Z6420,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2510 113),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3721⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5522 u100 100),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1830,Z6610,Z1830,Z1830⟩,⟨(R u62 Z2749 62),Z7533,(R u62 Z2749 62),(R u62 Z2749 62)⟩,Z4136⟩,⟨⟨Z1151,(R (R (R Z5782 u63 63) u100 100) u127 127),Z1151,Z1151⟩,⟨Z2178,Z7020,Z2178,Z2178⟩,⟨(R (R Z2993 u124 124) u126 126),(R (R Z7681 u64 64) u88 88),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩,(R Z4430 u100 100)⟩,⟨⟨Z1394,Z6192,Z1394,Z1394⟩,⟨(R u109 Z2313 109),Z7283,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3488,Z7783,Z3488,Z3488⟩,(R Z4966 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4980 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1408,(R (R Z6234 u16 16) u80 80),Z1408,Z1408⟩,⟨(R u109 Z2318 109),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3500,(R Z7790 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z483,Z5211,Z483,Z483⟩,⟨(R u29 Z1564 29),Z6432,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2515 113),(R (R Z7436 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3739⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5541 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u45 Z1873 45),Z6630,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2764,(R Z7560 u64 64),Z2764,Z2764⟩,(R Z4155 u102 102)⟩,⟨⟨Z1167,(R Z5798 u102 102),Z1167,Z1167⟩,⟨Z2185,(R (R Z7069 u16 16) u80 80),Z2185,Z2185⟩,⟨Z2999,Z7690,Z2999,Z2999⟩,Z4454⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R (R Z5020 u63 63) u76 76) u100 100) u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u84 Z1441 84),(R (R Z6309 u16 16) u80 80),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u45 Z2336 45),Z7351,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3574,(R Z7811 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z536,(R Z5281 u102 102),Z536,Z536⟩,⟨Z1645,(R Z6480 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2550 113),(R (R Z7456 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3813⟩,⟨⟨(R Z958 u20 20),Z5603,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1984,Z6692,Z1984,Z1984⟩,⟨(R Z2835 u127 127),Z7598,(R Z2835 u127 127),(R Z2835 u127 127)⟩,(R Z4224 u103 103)⟩,⟨⟨(R (R Z1227 u8 8) u20 20),(R (R Z5865 u63 63) u127 127),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z2219,(R Z7108 u88 88),Z2219,Z2219⟩,⟨(R u60 Z3062 60),Z7724,(R u60 Z3062 60),(R u60 Z3062 60)⟩,(R (R Z4558 u100 100) u103 103)⟩⟩,⟨⟨⟨Z281,(R Z5064 u102 102),Z281,Z281⟩,⟨(R u93 Z1489 93),(R (R Z6341 u16 16) u80 80),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3642,(R Z7836 u64 64),Z3642,Z3642⟩⟩,⟨⟨Z618,(R (R Z5442 u63 63) u127 127),Z618,Z618⟩,⟨Z1723,Z6540,Z1723,Z1723⟩,⟨(R u49 Z2588 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3875⟩,⟨⟨Z1042,(R (R Z5662 u63 63) u127 127),Z1042,Z1042⟩,⟨Z2042,(R (R Z6938 u16 16) u80 80),Z2042,Z2042⟩,⟨(R Z2861 u64 64),(R Z7643 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩,(R Z4338 u103 103)⟩,⟨⟨Z1327,Z6082,Z1327,Z1327⟩,⟨(R u60 Z2245 60),(R (R Z7188 u16 16) u80 80),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7745,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩,(R (R (R Z4620 u63 63) u102 102) u127 127)⟩⟩,⟨⟨⟨(R u72 (R u68 Z392 68) 72),(R Z5150 u100 100),(R u72 (R u68 Z392 68) 72),(R u72 (R u68 Z392 68) 72)⟩,⟨(R u29 Z1505 29),Z6382,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2482,(R (R Z7418 u16 16) u80 80),Z2482,Z2482⟩,Z3691⟩,⟨⟨Z722,(R Z5484 u103 103),Z722,Z722⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),Z6580,(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨(R Z2651 u20 20),(R Z7501 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩,(R (R Z4083 u76 76) u100 100)⟩,⟨⟨Z1128,(R (R Z5746 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2156,(R Z6979 u88 88),Z2156,Z2156⟩,⟨(R u49 Z2901 49),(R Z7663 u88 88),(R u49 Z2901 49),(R u49 Z2901 49)⟩,(R Z4386 u102 102)⟩,⟨⟨Z1360,Z6149,Z1360,Z1360⟩,⟨(R (R Z2290 u76 76) u100 100),Z7248,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3427,(R Z7767 u64 64),Z3427,Z3427⟩,(R Z4909 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z4990 u63 63) u76 76) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1413,Z6256,Z1413,Z1413⟩,⟨(R u109 Z2323 109),(R (R Z7299 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3506,Z7798,Z3506,Z3506⟩⟩,⟨⟨Z504,(R (R Z5221 u63 63) u127 127),Z504,Z504⟩,⟨(R u93 Z1581 93),Z6440,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2519 113),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3759⟩,⟨⟨(R Z906 u20 20),(R (R (R Z5558 u63 63) u102 102) u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1934,Z6648,Z1934,Z1934⟩,⟨(R Z2783 u102 102),(R Z7571 u88 88),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z4163⟩,⟨⟨(R Z1196 u88 88),(R (R (R Z5810 u63 63) u102 102) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2189,(R (R Z7074 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3019,Z7700,Z3019,Z3019⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5032 u76 76) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1468 29),(R (R Z6316 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2356 109),Z7356,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3593,Z7819,Z3593,Z3593⟩⟩,⟨⟨Z557,(R (R Z5302 u63 63) u127 127),Z557,Z557⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z6488 u88 88),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2554 113),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3823⟩,⟨⟨(R u84 Z969 84),(R (R (R Z5616 u63 63) u100 100) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1996,(R Z6712 u64 64),Z1996,Z1996⟩,⟨(R (R Z2839 u103 103) u127 127),Z7608,(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u93 Z1281 93),(R (R Z6044 u16 16) u80 80),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,(R (R Z7117 u64 64) u88 88),Z2223,Z2223⟩,⟨(R u60 Z3072 60),(R Z7732 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩,(R Z4564 u100 100)⟩⟩,⟨⟨⟨Z317,(R Z5093 u102 102),Z317,Z317⟩,⟨(R u93 Z1493 93),Z6350,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),(R (R Z7404 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3652,(R Z7845 u64 64),Z3652,Z3652⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5455 u102 102),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1736,Z6550,Z1736,Z1736⟩,⟨(R u113 Z2602 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3879⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5679 u63 63) u102 102) u127 127),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u72 Z2076 72),Z6948,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2869,(R Z7647 u88 88),Z2869,Z2869⟩,Z4352⟩,⟨⟨Z1341,Z6092,Z1341,Z1341⟩,⟨(R u60 Z2250 60),(R (R Z7194 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R Z3315 u124 124) u127 127),Z7750,(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩,Z4659⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z5158 u102 102),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6396,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R Z2486 u80 80),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3704⟩,⟨⟨(R Z748 u16 16),Z5495,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1819,Z6588,Z1819,Z1819⟩,⟨(R u49 Z2682 49),Z7513,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z4104 u76 76)⟩,⟨⟨(R Z1143 u88 88),(R (R Z5764 u100 100) u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2162,Z6996,Z2162,Z2162⟩,⟨Z2942,(R Z7669 u88 88),Z2942,Z2942⟩,Z4402⟩,⟨⟨Z1375,Z6156,Z1375,Z1375⟩,⟨(R (R (R Z2294 u76 76) u100 100) u124 124),Z7257,(R (R (R Z2294 u76 76) u100 100) u124 124),(R (R (R Z2294 u76 76) u100 100) u124 124)⟩,⟨Z3454,(R Z7775 u64 64),Z3454,Z3454⟩,(R (R (R Z4920 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R Z5001 u63 63) u76 76) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1419,Z6280,Z1419,Z1419⟩,⟨(R u109 Z2328 109),(R (R Z7305 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3543,(R Z7802 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R Z510 u66 66),(R Z5248 u100 100),(R Z510 u66 66),(R Z510 u66 66)⟩,⟨(R u93 Z1593 93),(R Z6456 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2525 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3763⟩,⟨⟨(R u84 Z922 84),Z5568,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1943,Z6660,Z1943,Z1943⟩,⟨Z2787,Z7581,Z2787,Z2787⟩,(R (R Z4186 u63 63) u127 127)⟩,⟨⟨Z1203,(R (R (R Z5827 u63 63) u103 103) u127 127),Z1203,Z1203⟩,⟨Z2203,(R (R Z7078 u16 16) u80 80),Z2203,Z2203⟩,⟨(R Z3049 u124 124),Z7707,(R Z3049 u124 124),(R Z3049 u124 124)⟩,Z4536⟩⟩,⟨⟨⟨Z244,(R Z5038 u76 76),Z244,Z244⟩,⟨(R u29 Z1475 29),(R (R Z6322 u16 16) u80 80),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2383 45),Z7371,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3616,Z7824,Z3616,Z3616⟩⟩,⟨⟨(R (R Z563 u67 67) u76 76),(R Z5422 u102 102),(R (R Z563 u67 67) u76 76),(R (R Z563 u67 67) u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6512,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2558 113),(R (R Z7464 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3854⟩,⟨⟨(R u84 (R u68 Z1018 68) 84),(R Z5628 u103 103),(R u84 (R u68 Z1018 68) 84),(R u84 (R u68 Z1018 68) 84)⟩,⟨Z2030,Z6904,Z2030,Z2030⟩,⟨Z2844,Z7616,Z2844,Z2844⟩,Z4318⟩,⟨⟨(R u93 Z1293 93),(R Z6054 u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,Z7145,Z2235,Z2235⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7736,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,(R (R (R Z4588 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z5107 u103 103),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1497 93),Z6360,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7408 u16 16) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3674⟩,⟨⟨Z671,(R (R Z5464 u100 100) u102 102),Z671,Z671⟩,⟨(R (R (R Z1761 u66 66) u100 100) u102 102),Z6560,(R (R (R Z1761 u66 66) u100 100) u102 102),(R (R (R Z1761 u66 66) u100 100) u102 102)⟩,⟨(R u113 Z2612 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,(R Z4062 u76 76)⟩,⟨⟨Z1095,(R (R Z5704 u63 63) u127 127),Z1095,Z1095⟩,⟨Z2107,(R Z6958 u64 64),Z2107,Z2107⟩,⟨Z2877,(R Z7653 u88 88),Z2877,Z2877⟩,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z1350,Z6114,Z1350,Z1350⟩,⟨Z2255,(R (R Z7200 u16 16) u80 80),Z2255,Z2255⟩,⟨Z3333,Z7754,Z3333,Z3333⟩,(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨Z455,(R Z5168 u103 103),Z455,Z455⟩,⟨(R u93 Z1529 93),Z6412,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2507 113),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3715⟩,⟨⟨(R Z773 u80 80),(R (R Z5505 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1824,Z6604,Z1824,Z1824⟩,⟨Z2734,Z7522,Z2734,Z2734⟩,(R (R (R Z4120 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1147 u88 88),(R (R (R Z5773 u63 63) u100 100) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2174,(R Z7008 u64 64),Z2174,Z2174⟩,⟨(R u62 (R u60 Z2958 60) 62),(R Z7674 u88 88),(R u62 (R u60 Z2958 60) 62),(R u62 (R u60 Z2958 60) 62)⟩,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨Z1388,Z6180,Z1388,Z1388⟩,⟨(R u45 Z2303 45),Z7275,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3462,Z7780,Z3462,Z3462⟩,(R (R Z4958 u76 76) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z5014 u76 76) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u60 Z1426 60),(R (R Z6300 u16 16) u80 80),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7321,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3560,Z7806,Z3560,Z3560⟩⟩,⟨⟨Z519,(R (R Z5267 u63 63) u127 127),Z519,Z519⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6468 u88 88),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2530 49),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3793⟩,⟨⟨Z936,(R (R Z5583 u63 63) u127 127),Z936,Z936⟩,⟨Z1948,Z6674,Z1948,Z1948⟩,⟨Z2810,Z7589,Z2810,Z2810⟩,Z4196⟩,⟨⟨(R Z1223 u20 20),(R (R Z5846 u63 63) u127 127),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2210,Z7091,Z2210,Z2210⟩,⟨(R u60 Z3055 60),Z7715,(R u60 Z3055 60),(R u60 Z3055 60)⟩,(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R (R Z5046 u63 63) u76 76) u127 127),Z267,Z267⟩,⟨(R u93 Z1485 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2395 45),(R Z7394 u64 64),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3632,Z7830,Z3632,Z3632⟩⟩,⟨⟨Z581,(R (R Z5430 u63 63) u127 127),Z581,Z581⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6528,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z7469 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3866⟩,⟨⟨(R u84 Z1030 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2035,(R (R Z6932 u16 16) u80 80),Z2035,Z2035⟩,⟨Z2852,(R Z7635 u88 88),Z2852,Z2852⟩,(R Z4330 u100 100)⟩,⟨⟨Z1315,Z6066,Z1315,Z1315⟩,⟨Z2239,(R Z7162 u64 64),Z2239,Z2239⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),Z7741,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩,(R Z4604 u102 102)⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),Z5122,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u29 Z1501 29),Z6368,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2472,(R (R Z7413 u16 16) u80 80),Z2472,Z2472⟩,Z3682⟩,⟨⟨(R Z718 u80 80),(R Z5475 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1771,Z6570,Z1771,Z1771⟩,⟨(R u113 Z2616 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,(R Z4072 u76 76)⟩,⟨⟨Z1111,(R (R (R Z5731 u63 63) u103 103) u127 127),Z1111,Z1111⟩,⟨(R u109 Z2122 109),(R Z6972 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R Z2888 u88 88),(R (R Z7659 u64 64) u88 88),(R Z2888 u88 88),(R Z2888 u88 88)⟩,Z4378⟩,⟨⟨Z1356,Z6140,Z1356,Z1356⟩,⟨(R u60 Z2259 60),(R Z7232 u88 88),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3375,Z7759,Z3375,Z3375⟩,(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨Z471,(R (R Z5177 u63 63) u127 127),Z471,Z471⟩,⟨Z1553,Z6424,Z1553,Z1553⟩,⟨(R u113 Z2511 113),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3722⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5524 u103 103),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1832,Z6612,Z1832,Z1832⟩,⟨Z2750,Z7534,Z2750,Z2750⟩,Z4138⟩,⟨⟨Z1152,(R (R (R Z5785 u63 63) u100 100) u127 127),Z1152,Z1152⟩,⟨Z2180,(R Z7026 u64 64),Z2180,Z2180⟩,⟨(R (R Z2994 u124 124) u126 126),(R Z7683 u88 88),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩,(R Z4434 u102 102)⟩,⟨⟨Z1395,Z6196,Z1395,Z1395⟩,⟨(R u109 Z2314 109),Z7287,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3489,Z7785,Z3489,Z3489⟩,(R Z4967 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4981 u76 76) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1410,(R (R Z6236 u16 16) u80 80),Z1410,Z1410⟩,⟨(R u109 Z2319 109),(R (R Z7296 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3501,(R Z7793 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z491,(R Z5213 u102 102),Z491,Z491⟩,⟨(R u29 Z1565 29),Z6434,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),(R (R Z7437 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3741⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5547 u100 100),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1917 109),Z6632,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2773,(R Z7563 u64 64),Z2773,Z2773⟩,(R Z4156 u102 102)⟩,⟨⟨Z1172,(R (R (R Z5801 u63 63) u102 102) u127 127),Z1172,Z1172⟩,⟨Z2186,(R (R (R Z7070 u16 16) u80 80) u88 88),Z2186,Z2186⟩,⟨(R u60 Z3003 60),Z7692,(R u60 Z3003 60),(R u60 Z3003 60)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5023 u76 76) u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u84 Z1444 84),(R (R Z6310 u16 16) u80 80),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7353,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3575,Z7813,Z3575,Z3575⟩⟩,⟨⟨Z550,(R (R (R Z5284 u63 63) u102 102) u127 127),Z550,Z550⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6481 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2551 113),(R (R Z7457 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3816⟩,⟨⟨(R Z959 u20 20),(R (R Z5607 u63 63) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1987,Z6696,Z1987,Z1987⟩,⟨(R Z2836 u103 103),Z7605,(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z4227⟩,⟨⟨Z1254,Z6030,Z1254,Z1254⟩,⟨Z2220,(R Z7109 u88 88),Z2220,Z2220⟩,⟨(R u60 Z3066 60),(R Z7726 u64 64),(R u60 Z3066 60),(R u60 Z3066 60)⟩,(R (R Z4559 u100 100) u103 103)⟩⟩,⟨⟨⟨(R u72 Z287 72),(R (R Z5072 u63 63) u127 127),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u93 Z1490 93),(R (R Z6344 u16 16) u80 80),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2433 u103 103) u127 127),(R (R Z7401 u16 16) u80 80),(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3645,(R Z7839 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5446 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1725,Z6544,Z1725,Z1725⟩,⟨(R u49 Z2589 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3876⟩,⟨⟨(R u29 Z1044 29),(R Z5666 u100 100),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2044,(R (R Z6940 u16 16) u80 80),Z2044,Z2044⟩,⟨(R Z2864 u64 64),(R Z7644 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩,(R Z4340 u103 103)⟩,⟨⟨Z1329,Z6084,Z1329,Z1329⟩,⟨Z2246,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2246,Z2246⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R Z7747 u64 64),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩,(R Z4636 u103 103)⟩⟩,⟨⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R Z5153 u100 100),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R u29 Z1506 29),Z6384,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2483 u80 80),(R (R Z7419 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3697⟩,⟨⟨Z724,(R (R (R Z5487 u63 63) u103 103) u127 127),Z724,Z724⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z6582,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R u84 Z2661 84),(R Z7503 u88 88),(R u84 Z2661 84),(R u84 Z2661 84)⟩,(R Z4094 u76 76)⟩,⟨⟨Z1139,(R (R Z5749 u63 63) u127 127),Z1139,Z1139⟩,⟨Z2157,(R (R Z6981 u64 64) u88 88),Z2157,Z2157⟩,⟨(R u113 Z2921 113),(R Z7664 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4388 u102 102)⟩,⟨⟨Z1368,Z6150,Z1368,Z1368⟩,⟨(R (R Z2291 u76 76) u124 124),Z7249,(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3434,Z7769,Z3434,Z3434⟩,(R (R Z4911 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4991 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1414,Z6260,Z1414,Z1414⟩,⟨(R u109 Z2324 109),(R (R Z7300 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3524,Z7799,Z3524,Z3524⟩⟩,⟨⟨(R (R Z506 u66 66) u76 76),(R Z5227 u103 103),(R (R Z506 u66 66) u76 76),(R (R Z506 u66 66) u76 76)⟩,⟨(R u93 Z1582 93),Z6444,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2521 113),(R (R Z7444 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3760⟩,⟨⟨(R Z907 u20 20),(R Z5560 u103 103),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1936,Z6654,Z1936,Z1936⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7572 u88 88),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,Z4170⟩,⟨⟨(R Z1197 u88 88),(R (R (R Z5813 u63 63) u102 102) u127 127),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2197,(R (R Z7075 u16 16) u80 80),Z2197,Z2197⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7704 u64 64),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R (R Z5035 u63 63) u76 76) u103 103) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u29 Z1469 29),(R (R Z6318 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2359 109),Z7360,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3613,Z7820,Z3613,Z3613⟩⟩,⟨⟨(R (R Z559 u67 67) u76 76),(R (R Z5306 u63 63) u127 127),(R (R Z559 u67 67) u76 76),(R (R Z559 u67 67) u76 76)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6496,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2555 113),(R (R Z7461 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3825⟩,⟨⟨Z980,(R Z5618 u102 102),Z980,Z980⟩,⟨Z1998,Z6898,Z1998,Z1998⟩,⟨Z2840,Z7612,Z2840,Z2840⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u93 Z1286 93),Z6046,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,(R Z7127 u64 64),Z2224,Z2224⟩,⟨(R (R u60 Z3074 60) u64 64),Z7733,(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩,(R Z4575 u100 100)⟩⟩,⟨⟨⟨Z319,Z5098,Z319,Z319⟩,⟨(R u93 Z1494 93),Z6352,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7405 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3654,(R Z7847 u64 64),Z3654,Z3654⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5459,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1737,Z6552,Z1737,Z1737⟩,⟨(R u113 Z2603 113),(R (R Z7480 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3881⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5686 u63 63) u103 103) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u103 103),Z6949,(R (R (R Z2077 u100 100) u102 102) u103 103),(R (R (R Z2077 u100 100) u102 102) u103 103)⟩,⟨Z2871,(R Z7648 u88 88),Z2871,Z2871⟩,Z4354⟩,⟨⟨Z1344,(R Z6098 u64 64),Z1344,Z1344⟩,⟨Z2251,(R (R Z7195 u16 16) u80 80),Z2251,Z2251⟩,⟨(R (R Z3316 u124 124) u126 126),Z7751,(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩,(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z441 65),(R Z5159 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z6404 u88 88),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R Z2487 u80 80),(R (R (R Z7425 u16 16) u80 80) u88 88),(R Z2487 u80 80),(R Z2487 u80 80)⟩,Z3708⟩,⟨⟨Z750,(R (R Z5498 u63 63) u127 127),Z750,Z750⟩,⟨Z1820,Z6592,Z1820,Z1820⟩,⟨(R u113 Z2708 113),Z7516,(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z4106 u76 76)⟩,⟨⟨(R Z1144 u88 88),(R (R (R (R Z5767 u63 63) u100 100) u103 103) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2164,Z7002,Z2164,Z2164⟩,⟨Z2946,(R Z7671 u88 88),Z2946,Z2946⟩,Z4406⟩,⟨⟨Z1380,Z6158,Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z7259,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3456,Z7776,Z3456,Z3456⟩,(R Z4931 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5004 u76 76) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u60 Z1420 60),Z6288,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2329,Z2329⟩,⟨Z3545,Z7803,Z3545,Z3545⟩⟩,⟨⟨(R (R Z511 u66 66) u76 76),(R Z5249 u102 102),(R (R Z511 u66 66) u76 76),(R (R Z511 u66 66) u76 76)⟩,⟨Z1606,(R Z6458 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2526 49),(R (R Z7448 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3764⟩,⟨⟨(R u84 Z924 84),(R (R Z5571 u63 63) u127 127),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1945,Z6662,Z1945,Z1945⟩,⟨Z2797,Z7586,Z2797,Z2797⟩,(R (R Z4187 u63 63) u127 127)⟩,⟨⟨Z1205,(R (R (R Z5831 u63 63) u103 103) u127 127),Z1205,Z1205⟩,⟨Z2204,(R (R Z7080 u16 16) u80 80),Z2204,Z2204⟩,⟨(R (R Z3050 u124 124) u127 127),Z7710,(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩,Z4538⟩⟩,⟨⟨⟨Z247,(R (R (R Z5041 u63 63) u76 76) u127 127),Z247,Z247⟩,⟨(R u29 Z1477 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2384 45),Z7377,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3618,(R Z7826 u64 64),Z3618,Z3618⟩⟩,⟨⟨Z568,(R Z5423 u103 103),Z568,Z568⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6516,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2574,(R (R Z7466 u16 16) u80 80),Z2574,Z2574⟩,Z3860⟩,⟨⟨(R u84 (R u68 Z1023 68) 84),(R (R (R Z5631 u63 63) u103 103) u127 127),(R u84 (R u68 Z1023 68) 84),(R u84 (R u68 Z1023 68) 84)⟩,⟨Z2031,Z6907,Z2031,Z2031⟩,⟨Z2846,(R Z7617 u64 64),Z2846,Z2846⟩,Z4322⟩,⟨⟨(R u93 Z1299 93),Z6060,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2236,Z7152,Z2236,Z2236⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7738,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R (R Z4592 u102 102) u103 103)⟩⟩,⟨⟨⟨(R u72 Z328 72),(R (R Z5114 u63 63) u127 127),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1498 93),Z6362,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2466,(R (R Z7409 u16 16) u80 80),Z2466,Z2466⟩,Z3675⟩,⟨⟨(R Z694 u16 16),(R Z5469 u100 100),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R (R Z1762 u66 66) u100 100),Z6564,(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,⟨(R u113 Z2613 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R Z4064 u76 76)⟩,⟨⟨Z1106,(R (R (R Z5716 u63 63) u100 100) u127 127),Z1106,Z1106⟩,⟨(R u109 Z2110 109),Z6968,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2878,(R Z7654 u88 88),Z2878,Z2878⟩,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z1353,Z6118,Z1353,Z1353⟩,⟨(R u60 Z2256 60),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3335,Z7755,Z3335,Z3335⟩,(R (R Z4691 u63 63) u127 127)⟩⟩,⟨⟨⟨Z459,(R (R (R Z5171 u63 63) u103 103) u127 127),Z459,Z459⟩,⟨(R u93 Z1531 93),Z6414,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3718⟩,⟨⟨(R Z774 u80 80),Z5509,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1826,Z6608,Z1826,Z1826⟩,⟨(R u62 Z2742 62),Z7525,(R u62 Z2742 62),(R u62 Z2742 62)⟩,Z4130⟩,⟨⟨Z1148,(R Z5775 u100 100),Z1148,Z1148⟩,⟨Z2176,Z7009,Z2176,Z2176⟩,⟨(R u62 (R u60 Z2959 60) 62),(R (R Z7677 u64 64) u88 88),(R u62 (R u60 Z2959 60) 62),(R u62 (R u60 Z2959 60) 62)⟩,Z4422⟩,⟨⟨Z1389,Z6184,Z1389,Z1389⟩,⟨(R u45 Z2305 45),Z7279,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3463,(R Z7781 u64 64),Z3463,Z3463⟩,(R Z4962 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z5015 u76 76) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u60 Z1429 60),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2333 45),(R Z7332 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3564,(R Z7807 u64 64),Z3564,Z3564⟩⟩,⟨⟨Z522,(R Z5271 u100 100),Z522,Z522⟩,⟨(R (R Z1631 u16 16) u64 64),(R Z6470 u88 88),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2531 49),(R (R Z7453 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3794⟩,⟨⟨Z953,Z5587,Z953,Z953⟩,⟨Z1949,Z6676,Z1949,Z1949⟩,⟨Z2817,Z7590,Z2817,Z2817⟩,(R Z4215 u100 100)⟩,⟨⟨(R (R Z1224 u8 8) u20 20),(R (R Z5849 u63 63) u127 127),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z2211,(R Z7094 u64 64),Z2211,Z2211⟩,⟨(R u60 Z3056 60),Z7716,(R u60 Z3056 60),(R u60 Z3056 60)⟩,(R (R Z4554 u100 100) u102 102)⟩⟩,⟨⟨⟨(R Z270 u8 8),(R (R (R Z5050 u63 63) u76 76) u127 127),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1486 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),(R Z7397 u64 64),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3633,(R Z7831 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R Z588 u16 16),(R Z5434 u102 102),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6534,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3868⟩,⟨⟨(R u84 (R u68 Z1031 68) 84),(R (R Z5646 u63 63) u127 127),(R u84 (R u68 Z1031 68) 84),(R u84 (R u68 Z1031 68) 84)⟩,⟨Z2036,(R (R (R Z6934 u16 16) u80 80) u88 88),Z2036,Z2036⟩,⟨Z2853,(R Z7638 u88 88),Z2853,Z2853⟩,(R Z4332 u100 100)⟩,⟨⟨Z1321,Z6070,Z1321,Z1321⟩,⟨Z2240,(R Z7166 u64 64),Z2240,Z2240⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),Z7742,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,(R Z4607 u102 102)⟩⟩,⟨⟨⟨(R u72 (R u68 Z380 68) 72),(R (R Z5126 u63 63) u127 127),(R u72 (R u68 Z380 68) 72),(R u72 (R u68 Z380 68) 72)⟩,⟨(R u29 Z1502 29),Z6376,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2473,(R (R Z7414 u16 16) u80 80),Z2473,Z2473⟩,Z3684⟩,⟨⟨(R Z719 u80 80),(R Z5476 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1788,Z6572,Z1788,Z1788⟩,⟨(R u113 Z2617 113),Z7492,(R u113 Z2617 113),(R u113 Z2617 113)⟩,(R Z4073 u76 76)⟩,⟨⟨Z1114,Z5733,Z1114,Z1114⟩,⟨(R u109 Z2128 109),(R Z6973 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2889 u88 88),(R Z7660 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩,(R Z4382 u100 100)⟩,⟨⟨Z1357,Z6144,Z1357,Z1357⟩,⟨(R u60 Z2261 60),Z7238,(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3385,Z7760,Z3385,Z3385⟩,(R (R Z4719 u63 63) u127 127)⟩⟩,⟨⟨⟨Z472,(R (R Z5182 u63 63) u127 127),Z472,Z472⟩,⟨(R u29 Z1554 29),Z6426,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2512 113),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3733⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5531 u63 63) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1835,Z6616,Z1835,Z1835⟩,⟨(R u62 Z2751 62),Z7546,(R u62 Z2751 62),(R u62 Z2751 62)⟩,(R Z4150 u100 100)⟩,⟨⟨Z1154,(R (R Z5791 u102 102) u103 103),Z1154,Z1154⟩,⟨Z2182,(R Z7035 u64 64),Z2182,Z2182⟩,⟨(R (R Z2995 u124 124) u126 126),(R (R Z7684 u64 64) u88 88),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩,(R Z4438 u103 103)⟩,⟨⟨Z1396,Z6200,Z1396,Z1396⟩,⟨(R u109 Z2315 109),(R Z7291 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3491,(R Z7786 u64 64),Z3491,Z3491⟩,(R Z4972 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),(R Z4986 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1411,(R Z6248 u88 88),Z1411,Z1411⟩,⟨(R u109 Z2320 109),(R (R Z7297 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3503,(R Z7796 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z492,(R Z5214 u103 103),Z492,Z492⟩,⟨(R u29 Z1567 29),Z6436,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R (R Z7439 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3756⟩,⟨⟨Z883,(R (R (R Z5550 u63 63) u100 100) u127 127),Z883,Z883⟩,⟨(R (R Z1920 u102 102) u103 103),Z6636,(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7567 u88 88),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,(R Z4159 u103 103)⟩,⟨⟨Z1193,(R (R (R Z5806 u63 63) u102 102) u127 127),Z1193,Z1193⟩,⟨Z2187,(R (R Z7072 u16 16) u80 80),Z2187,Z2187⟩,⟨(R u60 Z3008 60),(R Z7696 u64 64),(R u60 Z3008 60),(R u60 Z3008 60)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5028 u63 63) u76 76) u102 102) u127 127),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z1450 84),(R (R Z6312 u16 16) u80 80),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u45 Z2338 45),Z7354,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3589,(R Z7816 u64 64),Z3589,Z3589⟩⟩,⟨⟨Z551,(R (R (R Z5291 u63 63) u103 103) u127 127),Z551,Z551⟩,⟨(R Z1654 u88 88),(R Z6482 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2552 113),(R (R Z7458 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3820⟩,⟨⟨(R Z960 u20 20),(R Z5610 u100 100),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1990,(R Z6700 u64 64),Z1990,Z1990⟩,⟨(R (R Z2837 u103 103) u127 127),Z7606,(R (R Z2837 u103 103) u127 127),(R (R Z2837 u103 103) u127 127)⟩,Z4235⟩,⟨⟨(R u29 Z1255 29),Z6036,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2221,(R Z7111 u88 88),Z2221,Z2221⟩,⟨(R u60 Z3067 60),(R Z7729 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩,(R (R Z4560 u100 100) u103 103)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u102 102),Z5088,(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨(R u93 Z1491 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,(R (R Z7402 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3649,Z7840,Z3649,Z3649⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5450,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1733,Z6546,Z1733,Z1733⟩,⟨(R u49 Z2590 49),(R (R Z7475 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3877⟩,⟨⟨Z1065,(R (R (R Z5671 u63 63) u100 100) u127 127),Z1065,Z1065⟩,⟨(R Z2055 u8 8),(R (R Z6941 u16 16) u80 80),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨Z2867,(R Z7645 u88 88),Z2867,Z2867⟩,Z4343⟩,⟨⟨Z1330,Z6086,Z1330,Z1330⟩,⟨(R u60 Z2248 60),(R (R Z7191 u16 16) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),Z7748,(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩,(R (R (R Z4647 u63 63) u103 103) u127 127)⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R (R Z5156 u63 63) u100 100) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6388,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R Z2484 u80 80),(R (R Z7421 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3699⟩,⟨⟨(R Z745 u16 16),Z5490,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6584,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R u84 Z2667 84),(R Z7509 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩,(R Z4096 u76 76)⟩,⟨⟨Z1140,(R (R Z5757 u100 100) u102 102),Z1140,Z1140⟩,⟨Z2158,Z6987,Z2158,Z2158⟩,⟨(R u113 Z2927 113),(R Z7665 u88 88),(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R Z4390 u103 103)⟩,⟨⟨Z1369,Z6152,Z1369,Z1369⟩,⟨(R (R (R Z2292 u76 76) u100 100) u124 124),Z7251,(R (R (R Z2292 u76 76) u100 100) u124 124),(R (R (R Z2292 u76 76) u100 100) u124 124)⟩,⟨Z3451,Z7771,Z3451,Z3451⟩,(R Z4916 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z4995 u76 76),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1416,Z6268,Z1416,Z1416⟩,⟨(R u109 Z2325 109),(R (R Z7301 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3531,Z7800,Z3531,Z3531⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),(R (R Z5234 u63 63) u127 127),(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R u93 Z1590 93),(R Z6452 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2522,(R (R Z7445 u16 16) u80 80),Z2522,Z2522⟩,Z3761⟩,⟨⟨Z908,(R Z5562 u103 103),Z908,Z908⟩,⟨Z1937,Z6656,Z1937,Z1937⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7576 u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,Z4174⟩,⟨⟨(R Z1198 u88 88),(R Z5819 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2198,(R (R Z7076 u16 16) u80 80),Z2198,Z2198⟩,⟨(R (R Z3047 u124 124) u127 127),Z7705,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5036 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1471 29),(R (R Z6320 u16 16) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2362 109),Z7362,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3614,Z7821,Z3614,Z3614⟩⟩,⟨⟨(R (R Z560 u67 67) u76 76),(R (R Z5309 u63 63) u127 127),(R (R Z560 u67 67) u76 76),(R (R Z560 u67 67) u76 76)⟩,⟨Z1659,Z6500,Z1659,Z1659⟩,⟨(R u113 Z2556 113),(R (R Z7462 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3829⟩,⟨⟨(R Z988 u67 67),(R Z5621 u102 102),(R Z988 u67 67),(R Z988 u67 67)⟩,⟨Z1999,(R Z6900 u64 64),Z1999,Z1999⟩,⟨Z2841,Z7613,Z2841,Z2841⟩,Z4314⟩,⟨⟨(R u93 Z1287 93),Z6048,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,Z7130,Z2225,Z2225⟩,⟨(R (R u60 Z3075 60) u64 64),Z7734,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩,(R (R (R Z4586 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨Z320,(R (R Z5101 u63 63) u127 127),Z320,Z320⟩,⟨(R u93 Z1495 93),(R Z6354 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7406 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3656⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5460,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6554,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2604 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3954⟩,⟨⟨(R u93 Z1082 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2083,Z6950,Z2083,Z2083⟩,⟨Z2872,(R (R Z7651 u64 64) u88 88),Z2872,Z2872⟩,Z4355⟩,⟨⟨Z1347,(R (R Z6110 u16 16) u80 80),Z1347,Z1347⟩,⟨(R u60 Z2252 60),(R (R Z7196 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3323,Z7752,Z3323,Z3323⟩,(R (R Z4671 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z446 65),(R Z5161 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1527 93),Z6408,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3710⟩,⟨⟨(R Z771 u80 80),Z5499,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1821,Z6596,Z1821,Z1821⟩,⟨(R u113 Z2713 113),Z7517,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R (R Z4118 u63 63) u76 76) u127 127)⟩,⟨⟨(R Z1145 u88 88),(R Z5769 u100 100),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2165,Z7004,Z2165,Z2165⟩,⟨(R u62 (R u60 Z2947 60) 62),(R (R Z7672 u64 64) u88 88),(R u62 (R u60 Z2947 60) 62),(R u62 (R u60 Z2947 60) 62)⟩,(R (R Z4418 u63 63) u127 127)⟩,⟨⟨Z1381,(R Z6165 u64 64),Z1381,Z1381⟩,⟨(R u45 Z2299 45),Z7266,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3458,Z7777,Z3458,Z3458⟩,(R Z4933 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z5007 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u60 Z1423 60),(R (R Z6294 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2330 45),Z7309,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3546,Z7804,Z3546,Z3546⟩⟩,⟨⟨Z512,Z5254,Z512,Z512⟩,⟨(R Z1628 u64 64),(R Z6460 u88 88),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7449 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3771⟩,⟨⟨Z927,(R (R Z5576 u63 63) u127 127),Z927,Z927⟩,⟨Z1946,Z6664,Z1946,Z1946⟩,⟨Z2806,(R Z7587 u64 64),Z2806,Z2806⟩,(R (R Z4188 u63 63) u127 127)⟩,⟨⟨Z1210,(R (R (R Z5834 u63 63) u103 103) u127 127),Z1210,Z1210⟩,⟨Z2205,Z7084,Z2205,Z2205⟩,⟨(R Z3051 u127 127),Z7712,(R Z3051 u127 127),(R Z3051 u127 127)⟩,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨Z256,(R Z5042 u76 76),Z256,Z256⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z6326 u16 16) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u45 Z2386 45),Z7386,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3619,Z7828,Z3619,Z3619⟩⟩,⟨⟨Z569,Z5425,Z569,Z569⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6520,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2575,(R (R (R Z7467 u16 16) u64 64) u80 80),Z2575,Z2575⟩,Z3861⟩,⟨⟨(R u84 (R u68 Z1025 68) 84),Z5633,(R u84 (R u68 Z1025 68) 84),(R u84 (R u68 Z1025 68) 84)⟩,⟨Z2032,Z6908,Z2032,Z2032⟩,⟨Z2847,(R Z7626 u64 64),Z2847,Z2847⟩,Z4325⟩,⟨⟨Z1307,Z6062,Z1307,Z1307⟩,⟨Z2237,Z7153,Z2237,Z2237⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7739,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩,(R Z4595 u102 102)⟩⟩,⟨⟨⟨(R u72 Z329 72),(R Z5117 u100 100),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u93 Z1499 93),Z6364,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2467,(R (R (R Z7410 u16 16) u64 64) u80 80),Z2467,Z2467⟩,Z3677⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5472 u63 63) u100 100) u127 127),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1765,(R Z6566 u64 64),Z1765,Z1765⟩,⟨(R u113 Z2614 113),(R (R Z7486 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,(R Z4066 u76 76)⟩,⟨⟨Z1107,(R (R Z5717 u102 102) u103 103),Z1107,Z1107⟩,⟨(R u109 Z2116 109),(R Z6970 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2880,(R Z7655 u88 88),Z2880,Z2880⟩,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z1354,Z6130,Z1354,Z1354⟩,⟨Z2257,(R Z7229 u88 88),Z2257,Z2257⟩,⟨Z3337,Z7756,Z3337,Z3337⟩,(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨Z460,Z5173,Z460,Z460⟩,⟨(R u93 Z1532 93),Z6416,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2509 113),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3719⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5520 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1829,Z6609,Z1829,Z1829⟩,⟨(R u62 Z2748 62),Z7526,(R u62 Z2748 62),(R u62 Z2748 62)⟩,Z4134⟩,⟨⟨Z1149,(R (R (R Z5778 u63 63) u100 100) u127 127),Z1149,Z1149⟩,⟨Z2177,Z7017,Z2177,Z2177⟩,⟨(R u62 Z2965 62),(R Z7678 u88 88),(R u62 Z2965 62),(R u62 Z2965 62)⟩,Z4426⟩,⟨⟨Z1391,(R Z6188 u88 88),Z1391,Z1391⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7282 u64 64),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3464,Z7782,Z3464,Z3464⟩,(R (R (R Z4965 u63 63) u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z5016 u76 76) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u60 Z1432 60),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2334 45),(R Z7335 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3566,Z7808,Z3566,Z3566⟩⟩,⟨⟨Z525,(R (R (R Z5276 u63 63) u100 100) u127 127),Z525,Z525⟩,⟨(R (R Z1632 u16 16) u64 64),(R Z6472 u88 88),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2532 49),(R (R Z7454 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3799⟩,⟨⟨Z954,Z5593,Z954,Z954⟩,⟨Z1950,Z6680,Z1950,Z1950⟩,⟨Z2820,Z7591,Z2820,Z2820⟩,(R Z4219 u102 102)⟩,⟨⟨(R Z1225 u8 8),(R (R Z5856 u63 63) u127 127),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2212,Z7100,Z2212,Z2212⟩,⟨(R u60 Z3060 60),Z7720,(R u60 Z3060 60),(R u60 Z3060 60)⟩,(R (R Z4555 u100 100) u102 102)⟩⟩,⟨⟨⟨(R u72 Z275 72),(R (R (R Z5053 u63 63) u76 76) u127 127),(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1487 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R (R Z7398 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3635,(R Z7832 u64 64),Z3635,Z3635⟩⟩,⟨⟨(R Z589 u4 4),Z5436,(R Z589 u4 4),(R Z589 u4 4)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6536,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z7471 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3873⟩,⟨⟨(R u84 (R u68 Z1035 68) 84),(R (R Z5649 u63 63) u127 127),(R u84 (R u68 Z1035 68) 84),(R u84 (R u68 Z1035 68) 84)⟩,⟨Z2038,(R (R Z6936 u16 16) u80 80),Z2038,Z2038⟩,⟨Z2856,(R Z7641 u88 88),Z2856,Z2856⟩,(R Z4334 u102 102)⟩,⟨⟨Z1322,Z6072,Z1322,Z1322⟩,⟨Z2242,(R Z7169 u64 64),Z2242,Z2242⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7743,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩,(R Z4608 u102 102)⟩⟩,⟨⟨⟨(R u72 Z383 72),(R (R Z5137 u63 63) u127 127),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u29 Z1503 29),Z6378,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2475,(R (R Z7415 u16 16) u80 80),Z2475,Z2475⟩,Z3688⟩,⟨⟨(R Z720 u80 80),(R Z5477 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1789,Z6576,Z1789,Z1789⟩,⟨Z2628,Z7497,Z2628,Z2628⟩,(R Z4074 u76 76)⟩,⟨⟨Z1119,(R (R Z5737 u63 63) u127 127),Z1119,Z1119⟩,⟨Z2136,(R Z6975 u88 88),Z2136,Z2136⟩,⟨(R Z2891 u88 88),(R Z7661 u88 88),(R Z2891 u88 88),(R Z2891 u88 88)⟩,(R Z4383 u100 100)⟩,⟨⟨Z1358,Z6146,Z1358,Z1358⟩,⟨(R u60 Z2262 60),Z7239,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3390,(R Z7762 u64 64),Z3390,Z3390⟩,(R Z4904 u76 76)⟩⟩,⟨⟨⟨Z475,(R (R Z5186 u63 63) u127 127),Z475,Z475⟩,⟨(R u29 Z1555 29),Z6428,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2513 113),(R (R Z7434 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5537,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1839,Z6620,Z1839,Z1839⟩,⟨(R u62 Z2754 62),Z7547,(R u62 Z2754 62),(R u62 Z2754 62)⟩,(R Z4151 u100 100)⟩,⟨⟨Z1155,(R (R Z5792 u102 102) u103 103),Z1155,Z1155⟩,⟨Z2183,(R (R Z7053 u16 16) u80 80),Z2183,Z2183⟩,⟨(R Z2997 u126 126),(R Z7685 u88 88),(R Z2997 u126 126),(R Z2997 u126 126)⟩,Z4442⟩,⟨⟨Z1406,Z6210,Z1406,Z1406⟩,⟨(R u109 Z2316 109),(R (R Z7293 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3495,Z7787,Z3495,Z3495⟩,(R (R (R Z4978 u63 63) u76 76) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22293 ok22293)
