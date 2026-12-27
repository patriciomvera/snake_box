import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s23797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 123157516673078) (lf 57349) (lf 57349)) (node (lf 8781505959783715618958) (lf 918839888777412654) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134705007206597) (lf 1130537660042870852) (lf 134705007206597) (lf 134705007206597)) (node (lf 14020088513050675347516) (lf 8707908134668730171440) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3020005387) (lf 117657945423912) (lf 3020005387) (lf 3020005387)) (node (lf 100617327796375) (lf 963882483328925772) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353181) (lf 891802895702868004) (lf 16980353181) (lf 16980353181)) (node (lf 3195173) (lf 1071984268622545000) (lf 3195173) (lf 3195173))) (node (node (lf 963870386017198226) (lf 918828892453175340) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516151) (lf 107762542559300) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 9076689878363098628116) (lf 15638257863) (lf 15638257863)) (lf 3391835)) (node (node (lf 31339370061861) (lf 109964048269352) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107132035271) (lf 138002669273124) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986913395) (lf 1153029267752779812) (lf 7986913395) (lf 7986913395)) (lf 98966986522676))) (node (node (node (lf 1597579) (lf 138551351337084) (lf 1597579) (lf 1597579)) (node (lf 12886352046) (lf 7896026217641687826484) (lf 12886352046) (lf 12886352046)) (node (lf 65426780905495) (lf 138004548681836) (lf 65426780905495) (lf 65426780905495)) (node (lf 141304358953199) (lf 936857586492817464) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 11678113930) (lf 963869286505037876) (lf 11678113930) (lf 11678113930)) (node (lf 101717107974297) (lf 9371909869724328706120) (lf 101717107974297) (lf 101717107974297)) (node (lf 942183) (lf 140749837549624) (lf 942183) (lf 942183)) (lf 3457327)) (node (node (lf 990895282651873420) (lf 900819991501799478) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197728433) (lf 1130485979774369812) (lf 141300197728433) (lf 141300197728433)) (node (lf 15906726091) (lf 9076590800270807924758) (lf 15906726091) (lf 15906726091)) (lf 3457393)) (node (node (lf 59926403964941) (lf 138553498501160) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551661581) (lf 891803996086911014) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662549) (lf 9076861023945032040484) (lf 16443662549) (lf 16443662549)) (lf 138549405122684))) (node (node (node (lf 11074183301) (lf 963886881576763476) (lf 11074183301) (lf 11074183301)) (node (lf 93091568025198314593337380) (lf 9371864822732938641460) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 23086137416) (lf 140754334613612) (lf 23086137416) (lf 23086137416)) (node (lf 141304224555201) (lf 8707755023276515573828) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1243039680132456452) (lf 954873082366558280) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1564861) (lf 9372081014206750490710) (lf 1564861) (lf 1564861)) (node (lf 8929278100447367282850) (lf 1108015260235645036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 88255274414891845003001860) (lf 1135017067730141256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 1130537656821645332) (lf 1613893) (lf 1613893)) (node (lf 139104127393965) (lf 1153052356557783062) (lf 139104127393965) (lf 139104127393965)) (lf 3441021)) (node (node (lf 130304007577765) (lf 9371765739143089799212) (lf 130304007577765) (lf 130304007577765)) (node (lf 8117504253868195217548) (lf 891809493645049904) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880247) (lf 8560118003799113007142) (lf 16577880247) (lf 16577880247)) (lf 15033720872))) (node (node (node (lf 13490135175) (lf 1144052856904466556) (lf 13490135175) (lf 13490135175)) (node (lf 9002839869819446395028) (lf 1008918478931460150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 2056395) (lf 7305739392490930634764) (lf 2056395) (lf 2056395)) (node (lf 3358995) (lf 1062963874557165638) (lf 3358995) (lf 3358995))) (node (node (lf 7822230218758660702340) (lf 1144052854018785404) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548349) (lf 1130533258238197772) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 7305703368091958116372) (lf 15906676933) (lf 15906676933)) (lf 3490125)) (node (node (lf 88859811120682653817520134) (lf 954857684640038952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821732469624815622) (lf 1130534358420930582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140203773452463) (lf 8707655926492527198244) (lf 140203773452463) (lf 140203773452463)) (lf 12886147139)) (node (node (lf 11142328842871013457958) (lf 1008923975818592300) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 5839167571) (lf 138002669436984) (lf 5839167571) (lf 5839167571)) (node (lf 16443580601) (lf 7231952435987167510576) (lf 16443580601) (lf 16443580601)) (lf 123156980588590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109964048269379) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288719405) (lf 7896107279136445759534) (lf 3288719405) (lf 3288719405)) (node (lf 990909030104334484) (lf 138002669551686) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 141304224719085) (lf 9003074054247129382960) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 112710479093899) (lf 105564660236332) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010591510958326464662) (lf 963886881375436884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 139653010940118) (lf 140748495372324) (lf 139653010940118) (lf 139653010940118)) (node (lf 3162407) (lf 1108015264664830060) (lf 3162407) (lf 3162407))) (node (node (lf 10268893333) (lf 1135001674567352364) (lf 10268893333) (lf 10268893333)) (node (lf 1040447) (lf 13959807099) (lf 1040447) (lf 1040447)) (node (lf 16040911015) (lf 9003074038853966594068) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 1400875) (lf 139650862661672) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 1130533259848810532) (lf 14027399365) (lf 14027399365)) (node (lf 16443662515) (lf 9076689887159191650340) (lf 16443662515) (lf 16443662515)) (lf 12886237340))) (node (node (node (lf 2483134469) (lf 139650862661699) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 918839889180065844) (lf 12282405043) (lf 12282405043)) (node (lf 135804116066455) (lf 138005085552756) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445881521099734106302) (lf 1153030368606601272) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 18254004236) (lf 918834389742878774) (lf 18254004236) (lf 18254004236)) (node (lf 12416639129) (lf 1008922878454431820) (lf 12416639129) (lf 12416639129)) (node (lf 1990885) (lf 1071964472984059972) (lf 1990885) (lf 1990885)) (lf 3424565)) (node (node (lf 303139) (lf 123157517402166) (lf 303139) (lf 303139)) (node (lf 1153027620231151800) (lf 1130494775867523092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9224444023324234301610) (lf 9076626829067826954262) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3309941)) (node (node (lf 59926403915789) (lf 1008901985585709100) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939107644646129676) (lf 1044926383417786406) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980549813) (lf 6789194543922755797030) (lf 16980549813) (lf 16980549813)) (lf 139648446742595))) (node (node (node (lf 4764917767) (lf 1144030862041055299) (lf 4764917767) (lf 4764917767)) (node (lf 134702322573477) (lf 1135030263480287284) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827037) (lf 1130538762775740532) (lf 1827037) (lf 1827037)) (node (lf 3187075) (lf 1044949475913433156) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 1144024266716463176) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 738675560435449868) (lf 2056381) (lf 2056381)) (node (lf 7047258181) (lf 6493992585651732906004) (lf 7047258181) (lf 7047258181)) (lf 3260741)) (node (node (lf 810742502000967812) (lf 123158993797196) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 1130493676490096662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1135037413930401964) (lf 7231871364596804927524) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3359103)) (node (node (lf 103915460010125) (lf 963875884916981804) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 1044931880975925296) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577781975) (lf 8560172046994641551398) (lf 16577781975) (lf 16577781975)) (lf 878297596391964716))) (node (node (node (lf 13422870660) (lf 100066028355638) (lf 13422870660) (lf 13422870660)) (node (lf 31339772698647) (lf 9371900852629469298742) (lf 31339772698647) (lf 31339772698647)) (node (lf 6241820749) (lf 8707908114877520871436) (lf 6241820749) (lf 6241820749)) (node (lf 3293461) (lf 9003056051943247773766) (lf 3293461) (lf 3293461))) (node (node (lf 5838659603) (lf 12886179880) (lf 5838659603) (lf 5838659603)) (node (lf 12953559221) (lf 140754333827084) (lf 12953559221) (lf 12953559221)) (node (lf 15369543845) (lf 7305739396888977145876) (lf 15369543845) (lf 15369543845)) (lf 3440975)) (node (node (lf 127005875298439) (lf 900815587817930792) (lf 127005875298439) (lf 127005875298439)) (node (lf 1035945575462789314) (lf 140754333909014) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139654017663150) (lf 1153018272636338212) (lf 139654017663150) (lf 139654017663150)) (lf 116559172534356)) (node (node (lf 97318524477583) (lf 9372080991117006307372) (lf 97318524477583) (lf 97318524477583)) (node (lf 16309215443) (lf 1130537659237564472) (lf 16309215443) (lf 16309215443)) (node (lf 135256306679992) (lf 9076626843361478115376) (lf 135256306679992) (lf 135256306679992)) (lf 1144021519413788718)))) (node (node (node (node (lf 1335429) (lf 112163273834572) (lf 1335429) (lf 1335429)) (node (lf 401455) (lf 1008922876441165870) (lf 401455) (lf 401455)) (node (lf 1098999269653250196) (lf 1130533262130511942) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9445872513900345000124) (lf 1153052358302613552) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 774704907278172292) (lf 1144008873553674284) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9076653869361651826838) (lf 123159665180758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709958095056) (lf 1071947980309643302) (lf 123709958095056) (lf 123709958095056)) (node (lf 3326247) (lf 1153051262549065832) (lf 3326247) (lf 3326247))) (node (node (lf 101165338640532) (lf 963865988238589998) (lf 101165338640532) (lf 101165338640532)) (node (lf 12819292335) (lf 129752775114860) (lf 12819292335) (lf 12819292335)) (node (lf 1908841) (lf 936838892513165334) (lf 1908841) (lf 1908841)) (lf 3178857)) (node (node (lf 7181033515) (lf 954875276826345512) (lf 7181033515) (lf 7181033515)) (node (lf 1663051) (lf 1130538757407031332) (lf 1663051) (lf 1663051)) (node (lf 9224480056519836713138) (lf 1071971071530221604) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 112163273539660))) (node (node (node (lf 4630814725) (lf 954875276826345539) (lf 4630814725) (lf 4630814725)) (node (lf 8929043885775664726162) (lf 1135012671294242868) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1108003719927611542) (lf 1130533264412213352) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 17249067261) (lf 1153049060304551992) (lf 17249067261) (lf 17249067261))) (node (node (lf 10134659219) (lf 1144014371111813174) (lf 10134659219) (lf 10134659219)) (node (lf 12953526425) (lf 1135030265090900044) (lf 12953526425) (lf 12953526425)) (node (lf 1990887) (lf 1071965572495687750) (lf 1990887) (lf 1990887)) (lf 3178809)) (node (node (lf 1400995) (lf 116561118724180) (lf 1400995) (lf 1400995)) (node (lf 565315) (lf 1130511268542185492) (lf 565315) (lf 565315)) (node (lf 8389500973) (lf 8560181045397803286550) (lf 8389500973) (lf 8389500973)) (lf 3309943)) (node (node (lf 90673421238059478307602444) (lf 7822230229749414133804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130306155323589) (lf 1130537658029604902) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298262528114529304756) (lf 8560081975002093977638) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 98966985670696))) (node (node (node (lf 1368199) (lf 1144031966183538774) (lf 1368199) (lf 1368199)) (node (lf 134702591025301) (lf 954868686333313078) (lf 134702591025301) (lf 134702591025301)) (node (lf 1810587) (lf 8707538819708075819020) (lf 1810587) (lf 1810587)) (node (lf 3350935) (lf 140751448604740) (lf 3350935) (lf 3350935))) (node (node (lf 99516071190661) (lf 963886878691082324) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056383) (lf 1130504670935449612) (lf 2056383) (lf 2056383)) (node (lf 7852564549) (lf 936838892378947604) (lf 7852564549) (lf 7852564549)) (lf 3211591)) (node (node (lf 8412526040113556504708) (lf 123159664885846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111747289221) (lf 1130500273559961622) (lf 117111747289221) (lf 117111747289221)) (node (lf 8523735147) (lf 8707610890496253411364) (lf 8523735147) (lf 8523735147)) (lf 3473791)) (node (node (lf 8707709976289488486564) (lf 7527172396562072010796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 22415261770) (lf 1130534360165761072) (lf 22415261770) (lf 22415261770)) (node (lf 17249001717) (lf 1153030367398641702) (lf 17249001717) (lf 17249001717)) (lf 918841537910636588))) (node (node (node (lf 1138699) (lf 116558702772308) (lf 1138699) (lf 1138699)) (node (lf 93696104730989123407855654) (lf 9372080996614564446262) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101305037) (lf 1071938084704993300) (lf 15101305037) (lf 15101305037)) (node (lf 3326231) (lf 9076861042636729712710) (lf 3326231) (lf 3326231))) (node (node (lf 100615582834835) (lf 117658213859368) (lf 100615582834835) (lf 100615582834835)) (node (lf 12685058221) (lf 90170356514852) (lf 12685058221) (lf 12685058221)) (node (lf 7047274535) (lf 7305793440084505690132) (lf 7047274535) (lf 7047274535)) (lf 3391829)) (node (node (lf 1035927981061849222) (lf 954862082686615592) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1035945575395639430) (lf 1130500274499485732) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449944113) (lf 8560118002699601379364) (lf 7449944113) (lf 7449944113)) (lf 15033983128)) (node (node (lf 131403519221903) (lf 7822230230848925761582) (lf 131403519221903) (lf 131403519221903)) (node (lf 5704933445) (lf 1130512371275055172) (lf 5704933445) (lf 5704933445)) (node (lf 1024123) (lf 1153029268558086192) (lf 1024123) (lf 1024123)) (lf 123157383241780)))) (node (node (node (node (lf 1335431) (lf 117660629778499) (lf 1335431) (lf 1335431)) (node (lf 401449) (lf 1135030263077634094) (lf 401449) (lf 401449)) (node (lf 7986667591) (lf 140754334302278) (lf 7986667591) (lf 7986667591)) (node (lf 1720444884832141422) (lf 936856486981173304) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 918828892453707908) (lf 123156980498478) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1405154423445291048) (lf 139653010686078) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 140752589652176) (lf 140749300678704) (lf 140752589652176) (lf 140752589652176)) (lf 3457325)) (node (node (lf 103914386137229) (lf 954862087518715956) (lf 103914386137229) (lf 103914386137229)) (node (lf 141300197744825) (lf 135250333253750) (lf 141300197744825) (lf 141300197744825)) (node (lf 15638241481) (lf 936839992024809494) (lf 15638241481) (lf 15638241481)) (lf 3342697)) (node (node (lf 11745452171) (lf 123159530078248) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 828753601303609382) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13724936101522781667380) (lf 8707908128071660404772) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 117660831678550))) (node (node (node (lf 1613957) (lf 1135019264605519939) (lf 1613957) (lf 1613957)) (node (lf 64325255864357) (lf 9298059832039456702516) (lf 64325255864357) (lf 64325255864357)) (node (lf 189121772027976) (lf 140754334580840) (lf 189121772027976) (lf 189121772027976)) (node (lf 17249067201) (lf 1153052358839484472) (lf 17249067201) (lf 17249067201))) (node (node (lf 46732801122323) (lf 15033958552) (lf 46732801122323) (lf 46732801122323)) (node (lf 516139) (lf 1144037464882528340) (lf 516139) (lf 516139)) (node (lf 1925315) (lf 130855843512430) (lf 1925315) (lf 1925315)) (lf 3359035)) (node (node (lf 29140078338053) (lf 139650862907518) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 1044920335634071572) (lf 1614019) (lf 1614019)) (node (lf 139104127639725) (lf 1071971070590697494) (lf 139104127639725) (lf 139104127639725)) (lf 3219847)) (node (node (lf 95119232770189) (lf 864791195556429868) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629957) (lf 828759098861748272) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826975031351) (lf 1153018272770555942) (lf 69826975031351) (lf 69826975031351)) (lf 116553870016547))) (node (node (node (lf 13355835527) (lf 139653010448510) (lf 13355835527) (lf 13355835527)) (node (lf 134702322458773) (lf 1144019870683217974) (lf 134702322458773) (lf 134702322458773)) (node (lf 1826971) (lf 8707601870102859120652) (lf 1826971) (lf 1826971)) (node (lf 3547567) (lf 1153051260133146692) (lf 3547567) (lf 3547567))) (node (node (lf 117110136348821) (lf 1135024764043100246) (lf 117110136348821) (lf 117110136348821)) (node (lf 1400987) (lf 138002669076492) (lf 1400987) (lf 1400987)) (node (lf 16443580645) (lf 6789149498030877360148) (lf 16443580645) (lf 16443580645)) (lf 3424585)) (node (node (lf 56628003282983) (lf 139653010391166) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412670170696942895236) (lf 138002669158422) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8523735087) (lf 7231916400593078714404) (lf 8523735087) (lf 8523735087)) (lf 10470228035)) (node (node (lf 8707709976289488437388) (lf 7822338316140471222316) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15034097868) (lf 1130538758212337712) (lf 15034097868) (lf 15034097868)) (node (lf 17249001657) (lf 8781713119864653971494) (lf 17249001657) (lf 17249001657)) (lf 1144008874291871788))) (node (node (node (lf 11476787339) (lf 139648446955646) (lf 11476787339) (lf 11476787339)) (node (lf 105015777091735) (lf 123158725656648) (lf 105015777091735) (lf 105015777091735)) (node (lf 16980353237) (lf 1044917586452348950) (lf 16980353237) (lf 16980353237)) (node (lf 3473695) (lf 9076897071433748742214) (lf 3473695) (lf 3473695))) (node (node (lf 118209782161559) (lf 783720903631814700) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091053) (lf 96767426281520) (lf 16980091053) (lf 16980091053)) (node (lf 7986798631) (lf 8560181044298291658772) (lf 7986798631) (lf 7986798631)) (lf 3277145)) (node (node (lf 57727112241189) (lf 918834384642424872) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028807) (lf 1130511269615927332) (lf 7047028807) (lf 7047028807)) (node (lf 1657385143260479536) (lf 936856485638996004) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 13087506472)) (node (node (lf 7010555477762724118670) (lf 7379517380278345973806) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 64327135043605) (lf 1130531062973005892) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 1044949474571255856) (lf 2056435) (lf 2056435)) (lf 1144013272338382900))))) (node (node (node (node (node (lf 155653) (lf 1135007169977540662) (lf 155653) (lf 155653)) (node (lf 8781505959233624260750) (lf 123158188638254) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510330671253) (lf 1130538759554515012) (lf 121510330671253) (lf 121510330671253)) (node (lf 14020088513050675216444) (lf 9003056039848619868208) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 42334217674763) (lf 15033630760) (lf 42334217674763) (lf 42334217674763)) (node (lf 135801968418967) (lf 123158994092108) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101321431) (lf 114360216305700) (lf 15101321431) (lf 15101321431)) (node (lf 3260709) (lf 1099005866386817128) (lf 3260709) (lf 3260709))) (node (node (lf 7896026202252887867526) (lf 954857689472204844) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8523341879) (lf 108862054187078) (lf 8523341879) (lf 8523341879)) (node (lf 15638257831) (lf 1044949472692207636) (lf 15638257831) (lf 15638257831)) (lf 3473755)) (node (node (lf 57727649128485) (lf 117660629778472) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027399367) (lf 1044925283906158628) (lf 14027399367) (lf 14027399367)) (node (lf 7852679251) (lf 936857585150640164) (lf 7852679251) (lf 7852679251)) (lf 100066498150454))) (node (node (node (lf 1335443) (lf 138551351017539) (lf 1335443) (lf 1335443)) (node (lf 12886352044) (lf 1008906384169156660) (lf 12886352044) (lf 12886352044)) (node (lf 12618104419007622332438) (lf 130855843618926) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 141304358953151) (lf 8560181064089500958776) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11678113926) (lf 123157383151668) (lf 11678113926) (lf 11678113926)) (node (lf 12416639157) (lf 1135030264822464584) (lf 12416639157) (lf 12416639157)) (node (lf 106994141370981130044981282) (lf 891820487888912452) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506479)) (node (node (lf 8117414155484147122316) (lf 918834390011314230) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197695665) (lf 738675560972320788) (lf 141300197695665) (lf 141300197695665)) (node (lf 15906726059) (lf 1153018271696814102) (lf 15906726059) (lf 15906726059)) (lf 3482023)) (node (node (lf 26941055082509) (lf 139653010145320) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124504285601153092) (lf 1130512369261789222) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16443662517) (lf 1153051257985663012) (lf 16443662517) (lf 16443662517)) (lf 138548935098435))) (node (node (node (lf 13221666949) (lf 123159530078275) (lf 13221666949) (lf 13221666949)) (node (lf 93091568025198314593337364) (lf 1008922876843819060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 761939) (lf 1130537662861443182) (lf 761939) (lf 761939)) (node (lf 17248821441) (lf 9002902928456405270596) (lf 17248821441) (lf 17248821441))) (node (node (lf 86321931657363) (lf 963880281621315656) (lf 86321931657363) (lf 86321931657363)) (node (lf 1548467) (lf 1144052858850623612) (lf 1548467) (lf 1548467)) (node (lf 1876069) (lf 140753327210604) (lf 1876069) (lf 1876069)) (lf 3547567)) (node (node (lf 88255274414894044026257412) (lf 1144024266984898632) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 1130538756333289492) (lf 46734412161093) (lf 46734412161093)) (node (lf 1135037413930598604) (lf 9076897045045469675542) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3473789)) (node (node (lf 103915728511117) (lf 900825490133680172) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 1130512369932877872) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114783975) (lf 8707691956389057855526) (lf 17114783975) (lf 17114783975)) (lf 15033983016))) (node (node (node (lf 13490135173) (lf 10470228008) (lf 13490135173) (lf 13490135173)) (node (lf 9002857884217955877012) (lf 9298077847537477845046) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1663131) (lf 8707745985290935238668) (lf 1663131) (lf 1663131)) (node (lf 3178773) (lf 1098992671576195142) (lf 3178773) (lf 3178773))) (node (node (lf 7822230220957683957892) (lf 94568469332008) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 1071941932861472780) (lf 4094074925) (lf 4094074925)) (node (lf 15906676901) (lf 8560081965106489327636) (lf 15906676901) (lf 15906676901)) (lf 3539277)) (node (node (lf 88859811120685952352403462) (lf 123156845396008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 127008023060679) (lf 1130537656955863062) (lf 127008023060679) (lf 127008023060679)) (node (lf 139654017663206) (lf 8781442902787499622436) (lf 139654017663206) (lf 139654017663206)) (lf 109962102767688)) (node (node (lf 11142328850567662002218) (lf 9298122878036193493036) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 14430150867) (lf 1130531062167699512) (lf 14430150867) (lf 14430150867)) (node (lf 17248886969) (lf 8560118009296671146032) (lf 17248886969) (lf 17248886969)) (lf 123158389964846)))) (node (node (node (node (lf 1106053) (lf 109964250579016) (lf 1106053) (lf 1106053)) (node (lf 3288719405) (lf 1008916279371300910) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653364884) (lf 1044943975603830854) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 139104664527037) (lf 9076861030542101807152) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 95118293049477) (lf 900814493675225132) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 123159530963028) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 141302345490641) (lf 828753600431194150) (lf 141302345490641) (lf 141302345490641)) (node (lf 3211559) (lf 140753327751276) (lf 3211559) (lf 3211559))) (node (node (lf 101715094462613) (lf 1144008873822109740) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575607) (lf 16846028942) (lf 12953575607) (lf 12953575607)) (node (lf 16577781959) (lf 9076861015148939018260) (lf 16577781959) (lf 16577781959)) (lf 3514795)) (node (node (lf 3154485291) (lf 963880277192015912) (lf 3154485291) (lf 3154485291)) (node (lf 15638012101) (lf 1071946881670430756) (lf 15638012101) (lf 15638012101)) (node (lf 16577880275) (lf 1153030367264423972) (lf 16577880275) (lf 16577880275)) (lf 12886179907))) (node (node (node (lf 4630618117) (lf 139651064529022) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 954868686199095348) (lf 12148170899) (lf 12148170899)) (node (lf 1108007568553951430) (lf 138005219770486) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9445881521099733975230) (lf 1044949475108126776) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1543675923) (lf 963870386016665654) (lf 1543675923) (lf 1543675923)) (node (lf 106115288703129) (lf 9298113888429124780108) (lf 106115288703129) (lf 106115288703129)) (node (lf 1876163) (lf 140750642856004) (lf 1876163) (lf 1876163)) (lf 3408183)) (node (node (lf 319523) (lf 1144014371380248630) (lf 319523) (lf 319523)) (node (lf 1153027620231151792) (lf 792718756500865044) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1941613) (lf 7305793441184017317910) (lf 1941613) (lf 1941613)) (lf 3342709)) (node (node (lf 90673421238059478307651620) (lf 9371729710346070769708) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124504285601103884) (lf 1130531060959739942) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16443547861) (lf 7231916401692590342182) (lf 16443547861) (lf 16443547861)) (lf 94568939094056))) (node (node (node (lf 4765048839) (lf 123159664312387) (lf 4765048839) (lf 4765048839)) (node (lf 134702322573461) (lf 1144037462735044660) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810643) (lf 140754334679156) (lf 1810643) (lf 1810643)) (node (lf 3285391) (lf 1062963874422947908) (lf 3285391) (lf 3285391))) (node (node (lf 86321931657349) (lf 963882480644571212) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564851) (lf 1130493675819008012) (lf 1564851) (lf 1564851)) (node (lf 7047258149) (lf 6789140490831622602772) (lf 7047258149) (lf 7047258149)) (lf 3293509)) (node (node (lf 1026919682631049378) (lf 1135019266753396812) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 747682760361295894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9298226494919463764140) (lf 7305658340891777351716) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3383707)) (node (node (lf 130304812884133) (lf 123158188621868) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449698375) (lf 1130531061630828592) (lf 7449698375) (lf 7449698375)) (node (lf 16577781943) (lf 1153029267886997542) (lf 16577781943) (lf 16577781943)) (lf 819749701120606252))) (node (node (node (lf 109961364422788) (lf 12886179992) (lf 109961364422788) (lf 109961364422788)) (node (lf 65424767508519) (lf 9371909859828724056118) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389369941) (lf 9076861010750892507148) (lf 8389369941) (lf 8389369941)) (node (lf 3326229) (lf 9076843028238220197958) (lf 3326229) (lf 3326229))) (node (node (lf 5838659591) (lf 109961632350248) (lf 5838659591) (lf 5838659591)) (node (lf 12953559213) (lf 137998642561044) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 936849887495389204) (lf 1892455) (lf 1892455)) (lf 3457359)) (node (node (lf 819750800901554310) (lf 123156979630120) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 963880284776317062) (lf 747687708499165220) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 139654017630382) (lf 7231952429390097743908) (lf 139654017630382) (lf 139654017630382)) (lf 116561320018004)) (node (node (lf 131403519221927) (lf 6715425586424339398702) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430134419) (lf 1130538758749208632) (lf 14430134419) (lf 14430134419)) (node (lf 140753999036600) (lf 1153022671488221232) (lf 140753999036600) (lf 140753999036600)) (lf 819754099167117364)))) (node (node (node (node (lf 1597573) (lf 116561118781524) (lf 1597573) (lf 1597573)) (node (lf 3288703017) (lf 1008923975952810030) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 1130534361642156102) (lf 1761367) (lf 1761367)) (node (lf 9445872513899808129212) (lf 1153055656837546032) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 918820095354028164) (lf 900815593186852910) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 9076653868811560468630) (lf 1135024766727454806) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 140752589668572) (lf 140748629590054) (lf 140752589668572) (lf 140752589668572)) (node (lf 3375405) (lf 1153052362060709992) (lf 3375405) (lf 3375405))) (node (node (lf 1286299) (lf 123156980531246) (lf 1286299) (lf 1286299)) (node (lf 17114325175) (lf 130852286742638) (lf 17114325175) (lf 17114325175)) (node (lf 7047028777) (lf 9076536757075279380502) (lf 7047028777) (lf 7047028777)) (lf 3211625)) (node (node (lf 11745468587) (lf 123158993141800) (lf 11745468587) (lf 11745468587)) (node (lf 630859) (lf 140754334023716) (lf 630859) (lf 630859)) (node (lf 2007157) (lf 1098992669294493732) (lf 2007157) (lf 2007157)) (lf 116561320050772))) (node (node (node (lf 1155205) (lf 963882476215304259) (lf 1155205) (lf 1155205)) (node (lf 1482805) (lf 1144019870549000244) (lf 1482805) (lf 1482805)) (node (lf 1108007568553853078) (lf 1130534363923857512) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141304359002337) (lf 9003074058645175894072) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12013707411) (lf 109964048924744) (lf 12013707411) (lf 12013707411)) (node (lf 516157) (lf 1144037464345657420) (lf 516157) (lf 516157)) (node (lf 1892547) (lf 1107994369514717254) (lf 1892547) (lf 1892547)) (lf 3211577)) (node (node (lf 1466531) (lf 117660630351958) (lf 1466531) (lf 1466531)) (node (lf 581699) (lf 1130512368053829652) (lf 581699) (lf 581699)) (node (lf 7315497005) (lf 9002902903167637831702) (lf 7315497005) (lf 7315497005)) (lf 3342711)) (node (node (lf 97318390292645) (lf 1008905284120641580) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912724033677) (lf 1130538757541249062) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023543) (lf 8707655927592038826022) (lf 2023543) (lf 2023543)) (lf 100066497314856))) (node (node (node (lf 1630343) (lf 138553498820732) (lf 1630343) (lf 1630343)) (node (lf 103915996881045) (lf 963875885588070454) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827027) (lf 8781325796003048243212) (lf 1827027) (lf 1827027)) (node (lf 3416479) (lf 9076843027138708570180) (lf 3416479) (lf 3416479))) (node (node (lf 117108257235077) (lf 123159530635348) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466539) (lf 882790748511567884) (lf 1466539) (lf 1466539)) (node (lf 7852564517) (lf 8560027921910960783380) (lf 7852564517) (lf 7852564517)) (lf 3260743)) (node (node (lf 1368103) (lf 1135024764311535702) (lf 1368103) (lf 1368103)) (node (lf 8412670172896167502018) (lf 1130504671606538262) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 909419) (lf 8781397866791225835556) (lf 909419) (lf 909419)) (lf 3506559)) (node (node (lf 8707655931444491223180) (lf 7896107278036934131756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 22415261766) (lf 1098975076504469552) (lf 22415261766) (lf 22415261766)) (node (lf 16577896681) (lf 1044949473900167206) (lf 16577896681) (lf 16577896681)) (lf 123156846370860))) (node (node (node (lf 9597722763) (lf 117658214400086) (lf 9597722763) (lf 9597722763)) (node (lf 93696104730989123407855638) (lf 918844288031883336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 792716007319142422) (lf 16980386013) (lf 16980386013)) (node (lf 3359007) (lf 1153051260267364422) (lf 3359007) (lf 3359007))) (node (node (lf 118207768879251) (lf 15033663528) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058205) (lf 137999716302884) (lf 12685058205) (lf 12685058205)) (node (lf 7449927751) (lf 936856484565254164) (lf 7449927751) (lf 7449927751)) (lf 3424599)) (node (node (lf 8486322024707295297670) (lf 123157382332456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 828752501791981604) (lf 1646665) (lf 1646665)) (node (lf 7315726385) (lf 8707691955289546227748) (lf 7315726385) (lf 7315726385)) (lf 138548666662979)) (node (node (lf 105015105872015) (lf 1008905284254859310) (lf 105015105872015) (lf 105015105872015)) (node (lf 7852433477) (lf 114362363895876) (lf 7852433477) (lf 7852433477)) (node (lf 1040507) (lf 936857585955946544) (lf 1040507) (lf 1040507)) (lf 123157382455348)))) (node (node (node (node (lf 1597575) (lf 15033958563) (lf 1597575) (lf 1597575)) (node (lf 106114751783085) (lf 1144037462332391470) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839052823) (lf 127557308735592) (lf 5839052823) (lf 5839052823)) (node (lf 1720444884832141374) (lf 8560172056890246201400) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 95667109314694) (lf 1144009973065302062) (lf 95667109314694) (lf 95667109314694)) (node (lf 171527639580712) (lf 1144052856703139964) (lf 171527639580712) (lf 171527639580712)) (node (lf 843877) (lf 891813890819145784) (lf 843877) (lf 843877)) (lf 3522861)) (node (node (lf 846763051944411276) (lf 963869286773473332) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 141300197744817) (lf 138005219229814) (lf 141300197744817) (lf 141300197744817)) (node (lf 128108541542600) (lf 6789194535126662774806) (lf 128108541542600) (lf 128108541542600)) (lf 3285391)) (node (node (lf 15772016811) (lf 1135023662652096552) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 1130504672680280102) (lf 1679437) (lf 1679437)) (node (lf 13724904574675183108148) (lf 9076843009546522525732) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 15033720988))) (node (node (node (lf 10000375941) (lf 1135019269370642508) (lf 10000375941) (lf 10000375941)) (node (lf 64325255864341) (lf 9371846808334429126708) (lf 64325255864341) (lf 64325255864341)) (node (lf 23086153812) (lf 1071986464089030764) (lf 23086153812) (lf 23086153812)) (node (lf 141304358772929) (lf 1153055657374416952) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1243039678052057092) (lf 138551351246972) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 417835) (lf 9372081013107238862932) (lf 417835) (lf 417835)) (node (lf 1925283) (lf 17181573262) (lf 1925283) (lf 1925283)) (lf 3391803)) (node (node (lf 55528894341157) (lf 918844285615964232) (lf 55528894341157) (lf 55528894341157)) (node (lf 1630403) (lf 1130531059751780372) (lf 1630403) (lf 1630403)) (node (lf 130307900154029) (lf 1107999867609726998) (lf 130307900154029) (lf 130307900154029)) (lf 3375485)) (node (node (lf 130303739125925) (lf 7379517379178834346028) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886822541) (lf 1130504673351368752) (lf 130305886822541) (lf 130305886822541)) (node (lf 13798700558169410289718) (lf 7231952430489609371686) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 117658683621416))) (node (node (node (lf 11208417415) (lf 139653010145347) (lf 11208417415) (lf 11208417415)) (node (lf 6936804533563976614036) (lf 7822320307239519846454) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1728715) (lf 7305658327697637818380) (lf 1728715) (lf 1728715)) (node (lf 3383707) (lf 9076870048736472842308) (lf 3383707) (lf 3383707))) (node (node (lf 6641530511650192507012) (lf 1144031963297857622) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 2056363) (lf 1044920335097200652) (lf 2056363) (lf 2056363)) (node (lf 15638241477) (lf 7231871355800711905300) (lf 15638241477) (lf 15638241477)) (lf 3375437)) (node (node (lf 88858040197222780681601030) (lf 783720896249823272) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 1044920335768289302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 909359) (lf 7305703376888051138596) (lf 909359) (lf 909359)) (lf 10939990056)) (node (node (lf 1433647) (lf 1008918478260371500) (lf 1433647) (lf 1433647)) (node (lf 15034097864) (lf 1130511270958104632) (lf 15034097864) (lf 15034097864)) (node (lf 16577798329) (lf 9076861025044543668262) (lf 16577798329) (lf 16577798329)) (lf 1144021519279570988))) (node (node (node (lf 13624270987) (lf 12886147112) (lf 13624270987) (lf 13624270987)) (node (lf 101717107859607) (lf 1135017070146060360) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832803997) (lf 1071939184216621078) (lf 14832803997) (lf 14832803997)) (node (lf 3490079) (lf 1153055658313941062) (lf 3490079) (lf 3490079))) (node (node (lf 118209782145159) (lf 810742501396086828) (lf 118209782145159) (lf 118209782145159)) (node (lf 16980091037) (lf 138000521609264) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 8707754996888236507156) (lf 6912794663) (lf 6912794663)) (lf 3293529)) (node (node (lf 31339370061863) (lf 963870381587218472) (lf 31339370061863) (lf 31339370061863)) (node (lf 7047028805) (lf 891802896575283236) (lf 7047028805) (lf 7047028805)) (node (lf 202317522370608) (lf 8560172045895129923620) (lf 202317522370608) (lf 202317522370608)) (lf 94568940011564)) (node (node (lf 8781505959783715651750) (lf 7896026214343152943150) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 1062957274601717828) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056427) (lf 1062963873080770608) (lf 2056427) (lf 2056427)) (lf 105565331415094))))) (node (node (node (node (node (lf 155655) (lf 1144014371850010678) (lf 155655) (lf 155655)) (node (lf 1450033) (lf 1135012670891589678) (lf 1450033) (lf 1450033)) (node (lf 134704470204565) (lf 140750642962500) (lf 134704470204565) (lf 134704470204565)) (node (lf 14020088513050138345532) (lf 1153049059767681072) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 5167751181) (lf 139648178307112) (lf 5167751181) (lf 5167751181)) (node (lf 105015642742935) (lf 1135019269169315916) (lf 105015642742935) (lf 105015642742935)) (node (lf 17114603743) (lf 1062939681543258148) (lf 17114603743) (lf 17114603743)) (node (lf 3309861) (lf 1071986467645800556) (lf 3309861) (lf 3309861))) (node (node (lf 963870386017198214) (lf 963864888726962220) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 516143) (lf 138001998004294) (lf 516143) (lf 516143)) (node (lf 16577847527) (lf 1062963871201722388) (lf 16577847527) (lf 16577847527)) (lf 3490139)) (node (node (lf 57728185999397) (lf 15033958440) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012103) (lf 1130531060825522212) (lf 15638012103) (lf 15638012103)) (node (lf 16577896691) (lf 8560181053094384680996) (lf 16577896691) (lf 16577896691)) (lf 100066027659318))) (node (node (node (lf 7158066364012550996100) (lf 138551552901244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466419) (lf 9371765743541136310324) (lf 1466419) (lf 1466419)) (node (lf 135804116164759) (lf 138004682899566) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310388927) (lf 9002902921859335503928) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 95667109314694) (lf 1144013271600185396) (lf 95667109314694) (lf 95667109314694)) (node (lf 106115288719513) (lf 1144037464077221960) (lf 106115288719513) (lf 106115288719513)) (node (lf 1892581) (lf 114362363789380) (lf 1892581) (lf 1892581)) (lf 3522863)) (node (node (lf 516119) (lf 954863187030343734) (lf 516119) (lf 516119)) (node (lf 869299194305118384) (lf 1130493676355878932) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040943819) (lf 7305739397988488773654) (lf 16040943819) (lf 16040943819)) (lf 3195253)) (node (node (lf 59926672416805) (lf 864786797509853228) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124496039062568972) (lf 114360350629926) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980549861) (lf 1153052357497307172) (lf 16980549861) (lf 16980549861)) (lf 138551552606332))) (node (node (node (lf 13221798021) (lf 123159530987604) (lf 13221798021) (lf 13221798021)) (node (lf 93091568025196665124454420) (lf 9298113875234985246772) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 761931) (lf 1130538762373087342) (lf 761931) (lf 761931)) (node (lf 1157564759124213952) (lf 9076689904751377694788) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 99516071190675) (lf 123158725328968) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548459) (lf 85221681758220) (lf 1548459) (lf 1548459)) (node (lf 7315726437) (lf 140753461428334) (lf 7315726437) (lf 7315726437)) (lf 3178821)) (node (node (lf 99517413499013) (lf 954875281658249292) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 140754333892628) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1135037413930598572) (lf 6494001601647080685604) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506557)) (node (node (lf 130304812916909) (lf 918839888643194924) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132620) (lf 114361021718576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114783959) (lf 1153022670817132582) (lf 17114783959) (lf 17114783959)) (lf 139648916504616))) (node (node (node (lf 10201645188) (lf 94568470216748) (lf 10201645188) (lf 10201645188)) (node (lf 9002857885867424645268) (lf 1008922876978036790) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956932425629850) (lf 8707754992490189996044) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195157) (lf 1107999870830952518) (lf 3195157) (lf 3195157))) (node (node (lf 7822230220957885309060) (lf 98966515908648) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389107765) (lf 1098963530625744908) (lf 8389107765) (lf 8389107765)) (node (lf 16443547845) (lf 1153018271562596372) (lf 16443547845) (lf 16443547845)) (lf 3359055)) (node (node (lf 100617059360903) (lf 1135001672419213352) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 1130538756467507222) (lf 118210990497927) (lf 118210990497927)) (node (lf 1144045712696983726) (lf 9002803831672416895012) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 109964250251336)) (node (node (lf 11142328850567662002214) (lf 1135030262943416364) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16309199059) (lf 1130533261190987832) (lf 16309199059) (lf 16309199059)) (node (lf 140753999134952) (lf 8707691961886615994416) (lf 140753999134952) (lf 140753999134952)) (lf 1135002774548742190)))) (node (node (node (node (lf 1138821) (lf 112163072270412) (lf 1138821) (lf 1138821)) (node (lf 3288719401) (lf 9371846805035894243374) (lf 3288719401) (lf 3288719401)) (node (lf 1098995421161226388) (lf 1130531063107223622) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445872513900345131228) (lf 1153051258790969392) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 112710479093893) (lf 963864888458526764) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 1135023667215827028) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345474257) (lf 891803995214495782) (lf 141302345474257) (lf 141302345474257)) (node (lf 3260711) (lf 140753864622196) (lf 3260711) (lf 3260711))) (node (node (lf 12416393367) (lf 105564794486830) (lf 12416393367) (lf 12416393367)) (node (lf 12953575599) (lf 127553751859304) (lf 12953575599) (lf 12953575599)) (node (lf 16577781927) (lf 6493992586751244533782) (lf 16577781927) (lf 16577781927)) (lf 3162467)) (node (node (lf 3020251147) (lf 1135017065582231592) (lf 3020251147) (lf 3020251147)) (node (lf 15638077641) (lf 1130534359360454692) (lf 15638077641) (lf 15638077641)) (node (lf 16577880243) (lf 1044949473765949476) (lf 16577880243) (lf 16577880243)) (lf 13087801500))) (node (node (node (lf 2483200005) (lf 123158724673603) (lf 2483200005) (lf 2483200005)) (node (lf 16308936883) (lf 963875885453852724) (lf 16308936883) (lf 16308936883)) (node (lf 999917328870719638) (lf 17181925584) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445881521099197104318) (lf 140751448506424) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 5570224147) (lf 123157517369398) (lf 5570224147) (lf 5570224147)) (node (lf 12953526453) (lf 1008923977966075980) (lf 12953526453) (lf 12953526453)) (node (lf 1876131) (lf 114362498007110) (lf 1876131) (lf 1876131)) (lf 3424567)) (node (node (lf 1351843) (lf 109964048957512) (lf 1351843) (lf 1351843)) (node (lf 1153027620231119024) (lf 1130500273425743892) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 68726792478797) (lf 9076680872263355498518) (lf 68726792478797) (lf 68726792478797)) (lf 3162487)) (node (node (lf 90673421184014633310388236) (lf 864790096044785708) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082885) (lf 1062940781927301158) (lf 114912724082885) (lf 114912724082885)) (node (lf 16443547829) (lf 7305703377987562766374) (lf 16443547829) (lf 16443547829)) (lf 107213926793256))) (node (node (node (lf 1171591) (lf 1135024762163740739) (lf 1171591) (lf 1171591)) (node (lf 101716973625493) (lf 900825490804768822) (lf 101716973625493) (lf 101716973625493)) (node (lf 1810635) (lf 140754334695542) (lf 1810635) (lf 1810635)) (node (lf 3293443) (lf 1098992671441977412) (lf 3293443) (lf 3293443))) (node (node (lf 99516339658901) (lf 123158993764428) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564843) (lf 792718755963994124) (lf 1564843) (lf 1564843)) (node (lf 7315693637) (lf 7231862348601457147924) (lf 7315693637) (lf 7315693637)) (lf 3342661)) (node (node (lf 1026915284114751620) (lf 1144026466008154188) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 1130494776001740822) (lf 117111747322053) (lf 117111747322053)) (node (lf 1135037413527748780) (lf 936839992964333604) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3408255)) (node (node (lf 130303739076749) (lf 1135012670757371948) (lf 130303739076749) (lf 130303739076749)) (node (lf 183625824419910) (lf 1062946279485440048) (lf 183625824419910) (lf 183625824419910)) (node (lf 16577650871) (lf 8560181054193896308774) (lf 16577650871) (lf 16577650871)) (lf 105564660326444))) (node (node (node (lf 13423018118) (lf 109961633005640) (lf 13423018118) (lf 13423018118)) (node (lf 65424767508503) (lf 1135030263614505014) (lf 65424767508503) (lf 65424767508503)) (node (lf 8389369933) (lf 1153051256375050252) (lf 8389369933) (lf 8389369933)) (node (lf 3162391) (lf 1153049061244076102) (lf 3162391) (lf 3162391))) (node (node (lf 5838921751) (lf 112160655638568) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 85222218645526) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 8560117993903508357140) (lf 7986815079) (lf 7986815079)) (lf 3490127)) (node (node (lf 1035927981531652258) (lf 1144009971319816232) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1035937878814244998) (lf 1130494776941264932) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449976937) (lf 7305739405685070168100) (lf 7449976937) (lf 7449976937)) (lf 15033720984)) (node (node (lf 105015240155279) (lf 864790096179003438) (lf 105015240155279) (lf 105015240155279)) (node (lf 8929188018558074372242) (lf 140754334187576) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753864818872) (lf 7305793455477668479024) (lf 140753864818872) (lf 140753864818872)) (lf 105565197197364)))) (node (node (node (node (lf 1138823) (lf 116561118134339) (lf 1138823) (lf 1138823)) (node (lf 3288703017) (lf 9298122879135705120814) (lf 3288703017) (lf 3288703017)) (node (lf 5839151175) (lf 1130537660177088582) (lf 5839151175) (lf 5839151175)) (node (lf 9335178535360133824700) (lf 1153056756349190192) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 918828891447050372) (lf 918829991696367662) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1515577) (lf 1144031965982212182) (lf 1515577) (lf 1515577)) (node (lf 1153045214564942032) (lf 1062946278613024816) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3391789) (lf 1153052362329145452) (lf 3391789) (lf 3391789))) (node (node (lf 1269907) (lf 1144009973333737518) (lf 1269907) (lf 1269907)) (node (lf 17114325167) (lf 130851414171758) (lf 17114325167) (lf 17114325167)) (node (lf 13282128667113555558440) (lf 1153011674626949142) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260777)) (node (node (lf 11611234443) (lf 1135019264605519912) (lf 11611234443) (lf 11611234443)) (node (lf 15772262603) (lf 792724804284579878) (lf 15772262603) (lf 15772262603)) (node (lf 68727329415221) (lf 1107999868549251108) (lf 68727329415221) (lf 68727329415221)) (lf 117658684194902))) (node (node (node (lf 1220741) (lf 123158993141827) (lf 1220741) (lf 1220741)) (node (lf 64324987412517) (lf 7822320306140008218676) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 1130537662458789992) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141304359002305) (lf 9076861034940148318264) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 7748434236364146507923) (lf 112163072180300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 499755) (lf 9372081008709192351820) (lf 499755) (lf 499755)) (node (lf 1892515) (lf 140750777073734) (lf 1892515) (lf 1892515)) (lf 3277113)) (node (node (lf 1351717) (lf 15033958556) (lf 1351717) (lf 1351717)) (node (lf 614467) (lf 114359612375060) (lf 614467) (lf 614467)) (node (lf 68726792233005) (lf 1153030366324899862) (lf 68726792233005) (lf 68726792233005)) (lf 3449251)) (node (node (lf 97318390292621) (lf 9297969755648862617644) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306960662733) (lf 140748629696550) (lf 130306960662733) (lf 130306960662733)) (node (lf 69826975260759) (lf 9002803832771928522790) (lf 69826975260759) (lf 69826975260759)) (lf 12886237224))) (node (node (node (lf 10134610055) (lf 138553498501187) (lf 10134610055) (lf 10134610055)) (node (lf 134702859460773) (lf 123158188703798) (lf 134702859460773) (lf 134702859460773)) (node (lf 1827019) (lf 6789140486433576091660) (lf 1827019) (lf 1827019)) (node (lf 3449251) (lf 1153049061109858372) (lf 3449251) (lf 3449251))) (node (node (lf 117110136316053) (lf 1144030863786229844) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466523) (lf 1130512367516958732) (lf 1466523) (lf 1466523)) (node (lf 6778560549) (lf 8707601874500905631764) (lf 6778560549) (lf 6778560549)) (lf 3293511)) (node (node (lf 30239724216359) (lf 1144031963566293078) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 1130511268676403222) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523735143) (lf 1153012775078117412) (lf 8523735143) (lf 8523735143)) (lf 3539327)) (node (node (lf 8707709976289488486540) (lf 1008916279237083180) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 123709085556937) (lf 1130537658700693552) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577896633) (lf 8707908129171172032550) (lf 16577896633) (lf 16577896633)) (lf 123158389948460))) (node (node (node (lf 11476770955) (lf 15033663640) (lf 11476770955) (lf 11476770955)) (node (lf 93696104703966975552176150) (lf 954873085050912840) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101304989) (lf 891795199121473558) (lf 15101304989) (lf 15101304989)) (node (lf 3408159) (lf 9076870049835984470086) (lf 3408159) (lf 3408159))) (node (node (lf 100615582834823) (lf 138548935098408) (lf 100615582834823) (lf 100615582834823)) (node (lf 16980091061) (lf 91269868142630) (lf 16980091061) (lf 16980091061)) (node (lf 7449927719) (lf 8560172037099036901396) (lf 7449927719) (lf 7449927719)) (lf 3178841)) (node (node (lf 26940786663461) (lf 105565330522152) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528773) (lf 1130504672546062372) (lf 4899528773) (lf 4899528773)) (node (lf 202317522370664) (lf 1153022670682914852) (lf 202317522370664) (lf 202317522370664)) (lf 139648178307139)) (node (node (lf 131403384938639) (lf 9297969756748374245422) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704818709) (lf 138002669535300) (lf 5704818709) (lf 5704818709)) (node (lf 2072827) (lf 9076689893756261417008) (lf 2072827) (lf 2072827)) (lf 123158390014004)))) (node (node (node (node (lf 1204363) (lf 15033958467) (lf 1204363) (lf 1204363)) (node (lf 11879694508) (lf 9372080992216517935150) (lf 11879694508) (lf 11879694508)) (node (lf 7986667543) (lf 138004280246376) (lf 7986667543) (lf 7986667543)) (node (lf 1720444884832075838) (lf 8781532985775163473976) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 9597698182) (lf 900818891721736244) (lf 9597698182) (lf 9597698182)) (node (lf 171527639564328) (lf 1008918480139419720) (lf 171527639564328) (lf 171527639564328)) (node (lf 942181) (lf 1062950676659535928) (lf 942181) (lf 942181)) (lf 3359023)) (node (node (lf 990878240020267148) (lf 123157383184436) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115557171377) (lf 17181139086) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449976939) (lf 7305703369191469744150) (lf 7449976939) (lf 7449976939)) (lf 3375473)) (node (node (lf 8633859947400709554314) (lf 1144030862041055272) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 882796796832153638) (lf 59928551710789) (lf 59928551710789)) (node (lf 13724936101521842143284) (lf 1153049058962374692) (lf 13724936101521842143284) (lf 13724936101521842143284)) (lf 15033663555))) (node (node (node (lf 11074117765) (lf 1144026463994478659) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 1008918478797242420) (lf 64324987297813) (lf 64324987297813)) (node (lf 189121772027976) (lf 1130534364192292972) (lf 189121772027976) (lf 189121772027976)) (node (lf 17249050849) (lf 936857587298123844) (lf 17249050849) (lf 17249050849))) (node (node (lf 1243039680132456466) (lf 139650862874750) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1007659) (lf 1135030265761988694) (lf 1007659) (lf 1007659)) (node (lf 1990851) (lf 1062977064938602600) (lf 1990851) (lf 1990851)) (lf 3473723)) (node (node (lf 88255274414894044227608610) (lf 963880281889751112) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 1130533258775068692) (lf 1663171) (lf 1663171)) (node (lf 139104127590605) (lf 9076843001849941131286) (lf 139104127590605) (lf 139104127590605)) (lf 3391869)) (node (node (lf 103915728511141) (lf 1008906383632285740) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629901) (lf 882802294390292528) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114783987) (lf 7305739406784581795878) (lf 17114783987) (lf 17114783987)) (lf 117660831105064))) (node (node (node (lf 13355901063) (lf 139653010710654) (lf 13355901063) (lf 13355901063)) (node (lf 9002857885867424759972) (lf 7896107283534492270646) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056403) (lf 8707610877302113878028) (lf 2056403) (lf 2056403)) (node (lf 3408145) (lf 1153055658179723332) (lf 3408145) (lf 3408145))) (node (node (lf 7822122132367603810436) (lf 138553498730620) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056347) (lf 1130531059214909452) (lf 2056347) (lf 2056347)) (node (lf 15638241445) (lf 7305658332095684329492) (lf 15638241445) (lf 15638241445)) (lf 3391821)) (node (node (lf 88859811120685952419553314) (lf 105564659351592) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1630279) (lf 1130531059885998102) (lf 1630279) (lf 1630279)) (node (lf 8523735087) (lf 936845490522554404) (lf 8523735087) (lf 8523735087)) (lf 95668451606574)) (node (node (lf 61026184060967) (lf 1008922876306948140) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159329734856) (lf 1130512370469748792) (lf 123159329734856) (lf 123159329734856)) (node (lf 17248985321) (lf 1153051258119880742) (lf 17248985321) (lf 17248985321)) (lf 819750800632234030))) (node (node (node (lf 7453250302387237781643) (lf 109961363914792) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 135802102669479) (lf 1144024269400817736) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353229) (lf 792723703900536868) (lf 16980353229) (lf 16980353229)) (node (lf 3522847) (lf 1153056757825585222) (lf 3522847) (lf 3522847))) (node (node (lf 819738705199775878) (lf 105564660269100) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564735) (lf 101165472792632) (lf 1564735) (lf 1564735)) (node (lf 16040927463) (lf 8781541973183208931348) (lf 16040927463) (lf 16040927463)) (lf 3342681)) (node (node (lf 57727649128487) (lf 123157516566568) (lf 57727649128487) (lf 57727649128487)) (node (lf 1477237857281687620) (lf 1130512369127571492) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 202317522337840) (lf 8707745998485074772004) (lf 202317522337840) (lf 202317522337840)) (lf 107213927710764)) (node (node (lf 8781442908838841073806) (lf 1008906383766503470) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 134704470319301) (lf 1130533261996294212) (lf 134704470319301) (lf 134704470319301)) (node (lf 2072701) (lf 1071971072335527984) (lf 2072701) (lf 2072701)) (lf 918834384642531382))))) (node (node (node (node (node (lf 548871) (lf 109964049014856) (lf 548871) (lf 548871)) (node (lf 26941189365801) (lf 1144019870146347054) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364932) (lf 140754334285892) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 114852565098911132447113276) (lf 8781713125362212110384) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 95118293049483) (lf 819749700382408748) (lf 95118293049483) (lf 95118293049483)) (node (lf 135801968320663) (lf 1144026468424073292) (lf 135801968320663) (lf 135801968320663)) (node (lf 17114587351) (lf 1071946880798015524) (lf 17114587351) (lf 17114587351)) (node (lf 3326245) (lf 1099008065410072684) (lf 3326245) (lf 3326245))) (node (node (lf 963870385950048390) (lf 123156846313516) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341871) (lf 13959913614) (lf 8523341871) (lf 8523341871)) (node (lf 16040911047) (lf 9076843000750429503508) (lf 16040911047) (lf 16040911047)) (lf 3539291)) (node (node (lf 57728186064937) (lf 138551351017512) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107132035269) (lf 1062939682415673380) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662547) (lf 8707755005684329529380) (lf 16443662547) (lf 16443662547)) (lf 12886179875))) (node (node (node (lf 1089541) (lf 139650862964862) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 900825490670551092) (lf 3691421747) (lf 3691421747)) (node (lf 122609976533143) (lf 134154378502260) (lf 122609976533143) (lf 122609976533143)) (node (lf 9445881521099734106334) (lf 9076689898154307928120) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 401421) (lf 900819991233364022) (lf 401421) (lf 401421)) (node (lf 12953526455) (lf 9372081006510169096264) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 1044942875219787844) (lf 1925349) (lf 1925349)) (lf 3391797)) (node (node (lf 19193643030) (lf 963870386285101110) (lf 19193643030) (lf 19193643030)) (node (lf 9445602264933595545776) (lf 747682760227078164) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040943787) (lf 936849887629606934) (lf 16040943787) (lf 16040943787)) (lf 3277173)) (node (node (lf 59926672416781) (lf 7379481350381815316524) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285601153036) (lf 138002669289510) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16980549845) (lf 1153055656032239652) (lf 16980549845) (lf 16980549845)) (lf 139648916750462))) (node (node (node (lf 2617434119) (lf 1135023662652096579) (lf 2617434119) (lf 2617434119)) (node (lf 99517816152213) (lf 9371900851529957670964) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558312547454173258) (lf 140754334629998) (lf 1558312547454173258) (lf 1558312547454173258)) (node (lf 3162371) (lf 1153030369411907652) (lf 3162371) (lf 3162371))) (node (node (lf 117108257235091) (lf 1135017067461705800) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548443) (lf 698139315498287116) (lf 1548443) (lf 1548443)) (node (lf 7852597349) (lf 140753998299254) (lf 7852597349) (lf 7852597349)) (lf 3195205)) (node (node (lf 125906229502117) (lf 963882480913006668) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 738675561106538518) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1067481769849749676) (lf 6789149506826970382372) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3539325)) (node (node (lf 130304007577741) (lf 954868685662224428) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 138002669371440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114783927) (lf 7305793449980110340134) (lf 17114783927) (lf 17114783927)) (lf 783720904101576748))) (node (node (node (lf 109961364422788) (lf 95667981844526) (lf 109961364422788) (lf 109961364422788)) (node (lf 1499191) (lf 9298113876334496874550) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 1062963870664851468) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 8781695123058330501190) (lf 3277077) (lf 3277077))) (node (node (lf 1237015) (lf 100066027552808) (lf 1237015) (lf 1237015)) (node (lf 8389107757) (lf 140747891376140) (lf 8389107757) (lf 8389107757)) (node (lf 16443547813) (lf 7231952420594004721684) (lf 16443547813) (lf 16443547813)) (lf 3408207)) (node (node (lf 127005875364007) (lf 105564793585704) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023044231) (lf 140747891458070) (lf 127008023044231) (lf 127008023044231)) (node (lf 131407344877742) (lf 9076590807967389319204) (lf 131407344877742) (lf 131407344877742)) (lf 112160387203139)) (node (node (lf 97318524510351) (lf 1144037462198173740) (lf 97318524510351) (lf 97318524510351)) (node (lf 14295916691) (lf 1130534360702631992) (lf 14295916691) (lf 14295916691)) (node (lf 140753999134904) (lf 9002839867066505691184) (lf 140753999134904) (lf 140753999134904)) (lf 1144009973803499566)))) (node (node (node (node (lf 1204357) (lf 112163071557699) (lf 1204357) (lf 1204357)) (node (lf 3288719401) (lf 1008918478394589230) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 1062958374113345606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445872513900345131196) (lf 9003083061446384140336) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 112711552966797) (lf 123156846280748) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 1144030866470584404) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1153045214564942032) (lf 114360350523430) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3309863) (lf 9076861061328427384936) (lf 3309863) (lf 3309863))) (node (node (lf 12416393365) (lf 900815593455288366) (lf 12416393365) (lf 12416393365)) (node (lf 17114341567) (lf 138004279705704) (lf 17114341567) (lf 17114341567)) (node (lf 15503777959) (lf 7305649325995941199894) (lf 15503777959) (lf 15503777959)) (lf 3309923)) (node (node (lf 3154468875) (lf 1144024264971190312) (lf 3154468875) (lf 3154468875)) (node (lf 1044949476249747652) (lf 1130537657895387172) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16309182643) (lf 1062963872275464228) (lf 16309182643) (lf 16309182643)) (lf 112160655638595))) (node (node (node (lf 4630683653) (lf 123158725681224) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 123158188687412) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951382) (lf 1062977065811017832) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9408965512754617893054) (lf 8707908139066776682552) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10109185075051545919507) (lf 1135007171857055798) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 12416622745) (lf 9298122895628379537484) (lf 12416622745) (lf 12416622745)) (node (lf 1925351) (lf 1044943974731415622) (lf 1925351) (lf 1925351)) (lf 3473719)) (node (node (lf 1368227) (lf 112163072213068) (lf 1368227) (lf 1368227)) (node (lf 1153027620096901296) (lf 1130504671472320532) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 8389501005) (lf 936857584211116054) (lf 8389501005) (lf 8389501005)) (lf 3277175)) (node (node (lf 90673421238059478307651596) (lf 7527082324569524437036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886871693) (lf 1071947981182058534) (lf 130305886871693) (lf 130305886871693)) (node (lf 16443416757) (lf 936845490656772134) (lf 16443416757) (lf 16443416757)) (lf 95668450738216))) (node (node (node (lf 1237127) (lf 1144031961552699459) (lf 1237127) (lf 1237127)) (node (lf 134702591025317) (lf 918839889314283574) (lf 134702591025317) (lf 134702591025317)) (node (lf 2056413) (lf 8707529812508821061644) (lf 2056413) (lf 2056413)) (node (lf 3318163) (lf 1107999870696734788) (lf 3318163) (lf 3318163))) (node (node (lf 117108525703317) (lf 1144026465739718732) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564827) (lf 1130500272888872972) (lf 1564827) (lf 1564827)) (node (lf 7315693605) (lf 7305649324896429572116) (lf 7315693605) (lf 7315693605)) (lf 3162439)) (node (node (lf 1026919682161262724) (lf 123159530668116) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377247941) (lf 792718756635082774) (lf 125908377247941) (lf 125908377247941)) (node (lf 1957999) (lf 8560036937906308562980) (lf 1957999) (lf 1957999)) (lf 3441023)) (node (node (lf 6936768500368374268044) (lf 1144019870012129324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 22414966854) (lf 1130533260654116912) (lf 22414966854) (lf 22414966854)) (node (lf 9372058511608756486326) (lf 9002902911963730853926) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 918828892922937388))) (node (node (node (lf 13423018116) (lf 112160656261196) (lf 13423018116) (lf 13423018116)) (node (lf 65424633159703) (lf 1144037462869262390) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305045) (lf 9076870017950147264524) (lf 15101305045) (lf 15101305045)) (node (lf 3277079) (lf 8781713137456840015942) (lf 3277079) (lf 3277079))) (node (node (lf 10256777044238822162438) (lf 116558702215208) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16980123837) (lf 137998776778774) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 8707691946493453205524) (lf 7047274567) (lf 7047274567)) (lf 3539279)) (node (node (lf 1035923583015338118) (lf 819754091852234792) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8486466154191170060422) (lf 792723704772952100) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976881) (lf 936849888569131044) (lf 7449976881) (lf 7449976881)) (lf 15033630787)) (node (node (lf 131404458762415) (lf 7527082325669036064814) (lf 131404458762415) (lf 131404458762415)) (node (lf 1744981) (lf 891820488761327684) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 8707746005082144538672) (lf 2056315) (lf 2056315)) (lf 954862087988478004)))) (node (node (node (node (lf 1204359) (lf 117660630409302) (lf 1204359) (lf 1204359)) (node (lf 401453) (lf 9371909855430677545006) (lf 401453) (lf 401453)) (node (lf 7986667603) (lf 1130538759688732742) (lf 7986667603) (lf 7986667603)) (node (lf 2089087) (lf 7305793459875714990136) (lf 2089087) (lf 2089087))) (node (node (lf 918828892453707914) (lf 963865987970154542) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772813353) (lf 138553499058300) (lf 31339772813353) (lf 31339772813353)) (node (lf 140752589668560) (lf 1071953477867782192) (lf 140752589668560) (lf 140752589668560)) (node (lf 3440941) (lf 1153055660864077932) (lf 3440941) (lf 3440941))) (node (node (lf 1269899) (lf 105565197140020) (lf 1269899) (lf 1269899)) (node (lf 106115691389105) (lf 138004682358894) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257865) (lf 6494001593950499291158) (lf 15638257865) (lf 15638257865)) (lf 3309929)) (node (node (lf 15772000427) (lf 963886874261880872) (lf 15772000427) (lf 15772000427)) (node (lf 13758980235) (lf 1130500274633703462) (lf 13758980235) (lf 13758980235)) (node (lf 68727329169461) (lf 140751448342564) (lf 68727329169461) (lf 68727329169461)) (lf 117658213859395))) (node (node (node (lf 1351813) (lf 123158994116684) (lf 1351813) (lf 1351813)) (node (lf 31339638464533) (lf 7896107282434980642868) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839167561) (lf 1130538761970434152) (lf 5839167561) (lf 5839167561)) (node (lf 17249067233) (lf 1153051259327840312) (lf 17249067233) (lf 17249067233))) (node (node (lf 1220629) (lf 117660630319190) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 1135030265627770964) (lf 516147) (lf 516147)) (node (lf 1990891) (lf 127557308629096) (lf 1990891) (lf 1990891)) (lf 3326265)) (node (node (lf 29140078370853) (lf 138551351279740) (lf 29140078370853) (lf 29140078370853)) (node (lf 680003) (lf 138002669142036) (lf 680003) (lf 680003)) (node (lf 139104127639757) (lf 1044949472826425366) (lf 139104127639757) (lf 139104127639757)) (lf 3187075)) (node (node (lf 130304007577771) (lf 9371756731943835041836) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323533) (lf 140754334040102) (lf 130306155323533) (lf 130306155323533)) (node (lf 65428660084791) (lf 9076590809066900946982) (lf 65428660084791) (lf 65428660084791)) (lf 109962102112296))) (node (node (node (lf 11208351879) (lf 138553499082876) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460757) (lf 1135012671428460598) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056415) (lf 936838891842076684) (lf 2056415) (lf 2056415)) (node (lf 3482023) (lf 9076861041537218084932) (lf 3482023) (lf 3482023))) (node (node (lf 99516339626117) (lf 123159664853078) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 114359612309516) (lf 2056371) (lf 2056371)) (node (lf 15906709733) (lf 6494001592850987663380) (lf 15906709733) (lf 15906709733)) (lf 3342663)) (node (node (lf 25841275035655) (lf 138553498763388) (lf 25841275035655) (lf 25841275035655)) (node (lf 8412634141899923931268) (lf 1130512368188047382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1040495) (lf 6789194542823244169252) (lf 1040495) (lf 1040495)) (lf 10940022936)) (node (node (lf 8707709974640019669132) (lf 9371846803936382615596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027423944) (lf 1107982275759226928) (lf 14027423944) (lf 14027423944)) (node (lf 17249001705) (lf 1153049059096592422) (lf 17249001705) (lf 17249001705)) (lf 1135014320024813612))) (node (node (node (lf 13624254603) (lf 138548935327868) (lf 13624254603) (lf 13624254603)) (node (lf 101717107957911) (lf 963880284305670216) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832804045) (lf 114359276781590) (lf 14832804045) (lf 14832804045)) (node (lf 3440927) (lf 1153052359779008582) (lf 3440927) (lf 3440927))) (node (node (lf 118207768879239) (lf 139648446742568) (lf 118207768879239) (lf 118207768879239)) (node (lf 12684992669) (lf 137999850520614) (lf 12684992669) (lf 12684992669)) (node (lf 7986798663) (lf 9076680871163843870740) (lf 7986798663) (lf 7986798663)) (lf 3211609)) (node (node (lf 31338833174565) (lf 900819985864507432) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729259987013) (lf 882795697320525860) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657385143260479536) (lf 7305793448880598712356) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 10940022824)) (node (node (lf 131404458745999) (lf 9371756733043346669614) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852433429) (lf 1044942876092203076) (lf 7852433429) (lf 7852433429)) (node (lf 2089211) (lf 1153030368069730352) (lf 2089211) (lf 2089211)) (lf 1135006073083625524)))) (node (node (node (node (lf 1335435) (lf 15033983168) (lf 1335435) (lf 1335435)) (node (lf 105564995961004) (lf 7379517383576880857140) (lf 105564995961004) (lf 105564995961004)) (node (lf 65426781003799) (lf 129756331991148) (lf 65426781003799) (lf 65426781003799)) (node (lf 14093884496544902529086) (lf 1153029269094957112) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 95667109314694) (lf 954862087250280500) (lf 95667109314694) (lf 95667109314694)) (node (lf 106115288719541) (lf 7896161336625625464904) (lf 106115288719541) (lf 106115288719541)) (node (lf 827427) (lf 1071957875914293304) (lf 827427) (lf 827427)) (lf 3408175)) (node (node (lf 990895282651873428) (lf 105565331357750) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 141300197728441) (lf 17181925518) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040960235) (lf 936845489583030294) (lf 16040960235) (lf 16040960235)) (lf 3408241)) (node (node (lf 1417261) (lf 1144031961552699432) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 1130511269750145062) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980549875) (lf 9003074047650059616292) (lf 16980549875) (lf 16980549875)) (lf 15033983132))) (node (node (node (lf 13221601413) (lf 1144026468625399884) (lf 13221601413) (lf 13221601413)) (node (lf 93089501971846011145191444) (lf 9298077846437966217268) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 23086153800) (lf 1130537662727225452) (lf 23086153800) (lf 23086153800)) (node (lf 17249050817) (lf 8560181070686570725444) (lf 17249050817) (lf 17249050817))) (node (node (lf 10182981059645083369476) (lf 918844285347528776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 11585104751533025017898) (lf 1144037465016746070) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1990819) (lf 1071984264193359976) (lf 1990819) (lf 1990819)) (lf 3522875)) (node (node (lf 88255274378863047984037892) (lf 123158725361736) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 1130534358286712852) (lf 1728707) (lf 1728707)) (node (lf 139104127590573) (lf 9076861016248450646038) (lf 139104127590573) (lf 139104127590573)) (lf 3416479)) (node (node (lf 97318390243469) (lf 9297978762848117375020) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898132676) (lf 1130511270421233712) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880279) (lf 936849888703348774) (lf 16577880279) (lf 16577880279)) (lf 15032713251))) (node (node (node (lf 13356032135) (lf 1144052852273938499) (lf 13356032135) (lf 13356032135)) (node (lf 9002857885867424759956) (lf 9298059833138968330294) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1728667) (lf 1153018271025725452) (lf 1728667) (lf 1728667)) (node (lf 3457297) (lf 1044949476047650886) (lf 3457297) (lf 3457297))) (node (node (lf 7822230220957885309074) (lf 139653010358398) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9224227824150015983770) (lf 1062934733606715404) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16443613413) (lf 8560036929110215540756) (lf 16443613413) (lf 16443613413)) (lf 3457357)) (node (node (lf 88859811084653856798556166) (lf 918828887084204072) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5839069255) (lf 1130533258909286422) (lf 5839069255) (lf 5839069255)) (node (lf 140203773485231) (lf 8560081973902582349860) (lf 140203773485231) (lf 140203773485231)) (lf 12886237336)) (node (node (lf 11142112670088899674150) (lf 9371900847131911159852) (lf 11142112670088899674150) (lf 11142112670088899674150)) (node (lf 1728595) (lf 114361558589496) (lf 1728595) (lf 1728595)) (node (lf 17248985273) (lf 1153055656166457382) (lf 17248985273) (lf 17248985273)) (lf 105564794544174))) (node (node (node (lf 1155085) (lf 116558433779752) (lf 1155085) (lf 1155085)) (node (lf 135802102669463) (lf 954875284074168396) (lf 135802102669463) (lf 135802102669463)) (node (lf 14832738461) (lf 828752500919566372) (lf 14832738461) (lf 14832738461)) (node (lf 3178789) (lf 1062977069367787624) (lf 3178789) (lf 3178789))) (node (node (lf 963853893275631750) (lf 900814493943660588) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4228309039) (lf 138001058480184) (lf 4228309039) (lf 4228309039)) (node (lf 16577798375) (lf 9002902902068126203924) (lf 16577798375) (lf 16577798375)) (lf 3359067)) (node (node (lf 57728185999399) (lf 1135007169977434152) (lf 57728185999399) (lf 57728185999399)) (node (lf 13490512069) (lf 114360216412196) (lf 13490512069) (lf 13490512069)) (node (lf 202317388120112) (lf 9076680879959936892964) (lf 202317388120112) (lf 202317388120112)) (lf 95668451639342)) (node (node (lf 8781505959783715651726) (lf 9297978763947629002798) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 117112149942421) (lf 1130534361507938372) (lf 117112149942421) (lf 117112149942421)) (node (lf 14020088513050675347548) (lf 140751448440880) (lf 14020088513050675347548) (lf 14020088513050675347548)) (lf 123157517459510))))))
set_option maxRecDepth 524288 in
private def p23797 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x188631085689fbf178c6cb4fdd83360b7a7edc11901c53f6609584fb02c13cd62818f349faf076c0524fd39fa636527eac33309ee10641b04fd38bae365a0b1c1630646365a7e8c1f10141058e09582211b2e076c0b1826f0bb2365204cc0991f75070e27882691f763d6c7e541b5838606d416f4fcf809a320a7e6c7090d1d3f2e26285149f933d4c3884fc784fe36527e2c12b09e2128a7e1c33109a20fcc1a44f5787e6364a219c33b06fe3d5a218c43108a610ca7e0c05f1e193ef61fa83489f633ef47d880ee8d4b0ce43524fbf84de3eea7d8cfb10da53ef627b842106c10a46285805306dd0a3e14782cb05213d160948f449f7704ac7db4fb9801e002c07e4fb789e2011c0b0436986760da27dac12b015609a40b080ef1f671a347d8c71b0cdd099602c836c84c3099416182609f5f11bc7d6c48309211bce02f86f29f57033c23d840a9f530f542a64fa7889e1124189862a820b00cc0328015012904060828017020119a62e386689f4b04b401e81488a9b11bc24845498a9a129c2a44fa38be211b404286130a6a06bc7d0c7430d331c8c34c469b8d861a6a7cfc4ef0a293e766cb85d11b253e6e2e88d969f3317442054f978316078a7cac4e902a13e4e0d489b087ff0ffc2324f918aae3e3e10b86529f1b0c441444f8b8ab632e27c4c5f70ad13e1e0f18eb98be63ae27c2c63f0a8904fe0948029035204fa7c1c0b101c13e06039809a9eff01cc04a4f7d9d8a0b7c2c682309bfb37ec6fe856d1bf13dde0648f769ef7190c24b43ab861a0eaa24cc33908de11c41ad44978932112424b47558eaa1afe15f86c30d7d3de63a786ad8e6a1ab27bbc47b1d31048608981209eeb0c342b24f7380e6024a7b8c1170226024a7b7c6d10e4b1ce43924f6d80e602727b5c131032a00927b4c26b02c13d9e18683249ecb076c2b34f63803213027b0c33300960d82393c6830e361c9a7afc22905bd3d76097850909813d6e2b587109eb32fa411b8b409d6317c47584f5780720d622c5c4c10bf2162c2324f5582523bb40a1434786620d1a7a9c7370d9d3d46094813e8c0317c43004f4f809e019a7a6c1f90acd17fe2f885fe9e9717c417286009e8f17e47a34f49836e0b7a7a3c58708c93d1611b84cb005a05027a0c4c906f6145204cc2990d121cdc3584097812e003404c461385ce14d430240e58bee0c3c242863b0c56141417784730c26147c0724445890a3d021d5c193043607fa1d2c3a5088a0eaa7a1c46d0a5e3ac27a0c5f70c760c3c3164f3f88fa184a072c5f50c22184c2c284df0981037e06f800f01c90cbe096803709ce093c0a7432d865e0b04196406f80de002c0364f3d809e01b279dc01d002e0272292c52507313ba602e8f3a9d97086c7654007800e00047744f3b867610a428583709e730c543174f3789ba146a79ac12f04f605c2334c3130c51193e3278668880307a40f58c7a87fb0ff420084649e67140c0b84f31825e140c0b74f2f8b76127428a4f2d84520a2a793c6810d651be639b87108c97192c37c843c800b00140008f2705313c5e0898f168c5f17dc3174f2b8e361ad2794c339025a01140124f27817e199435943b989c20ee41ad4ee7800a000477346658e721992792c64f0e513c8e58b8b1308c93c8638486ca9dcf02fc773843c9e3f1bdc340c7390d013c761c086878a023c4a328c6510d0d19ae328866a80fb045c03e4ee9887a3ba41a44f1b8e2a3c6638d86f880f701ec04e4f1788ca0b240914f1586760daa789c33b06d93c3619d8f0c9e23092427385890b613ade32b86788dd73adc3754f0f8a3e158a786c50f06d93c2e28681709e1302c407e4f0787aa124274dc4751d353c1617b811e81a7031c0698024823f11ec08f4f0388ee1022780c50b1dff0cec1b84efd8676143c1b84ef182263bc20b9c12f0a1e05ca77dc6370c7218c454b4ef985de0caa777c1131ddd3bde36486678e36199a773cee70cc93bd62fa86129de71ce436346f38a1e05c232bc6570dd51a5639f86948cab19543794edf82263b7a778c47f1ddf0bb40904eed8d961c243424eeb887a3ba63638ee78e721bda74ec47f1d393a7e2518e9f0d893b7e2408ede8c5317dc3144ee5800e000426483470a2a3b8e36387390e253b8608b809c9dbf0bec0904edd8a3e15123a4c7490af53b6e35487350e813b6628285629daf064c0fd4ed5896212dc2b14ed3894a129c2b14ed18afa1d263a4874b0e391c8632b87209d9f3a9c39d4ecd8be6155c30c4ecb85d60c92750c2ab1d413b2616982029d8f02340904ec5826204cc16f4ec383260752760c2c504053afe1cb84649d7b17d417c85410c293abe0268069001a0272353c73f0d4d3a8e19e833f08c91cf6757857e8dcb14c40d7465b83260bc416f46538be20b9c298857b0e3a1c7c32d86530dca1cf47514ebb85e61c360668e988d4b13941ac456b8e6e1a222b4c569095e15aa050c0a1002a028a32cc6590d4918762f9861c8c93192438684a29d733ad430e4eb78e461d4275ac7510d431c8c3504eb383c61c7434ec74b0d393ac62bd86051d5f1c7c756c73f0e793aae026809c8ce71d2c3394ea98ea619ee385867a9d4f1d2c3a44ea58e921d4432d86570e761bac751c605088a0f42750c2e906493a7e39b870c9d3b044c0478e9b85ee048208fc113019e047a74cc113023d) (q (ReplayFast.packedGroup 6 0x1b41bf8d7906e60cec038804f19a20fd479786c70e721bdc7a442778b0a173a0e2c37f1af20dcc0e2803500e20a440278064838b01c47748d9500da13c42a9837f1af20cc41b9833b009e2dfc5c08cd120161cc40bf817d082635bc6ae8371096a141c6c8856d1b1e320c688807904f209dc0e282de82c313c40958f5b02c1154e1338553200235322dbc24b05bd154e1b9837f1af20a442a98cd104ce01c40278f088aa701c47748d9506e60dfc6bc806d09920cc419d804f07ea3cbc36586c70e121ce438786f7087a104c2db83711f8a141c2a98d909a230a440368071009e0fd479786c70e721bdc032843d001e364a148c06d09e201c4084810d19a235bc0bf900a83b3014409781e902dd074e0e982c503b101c60368d110522320c038812f00a201246c1850f02e205ba148c071025e058c028850f02de320c038806d02e307a40fa90091ab901c66888d4d1f36011c0b1805300e23fec023816300e2014c0b8806480e301b4023816305220dfc6bc833106e6014c095810f19a202ac797802f0d8a1cdc323800900e202746414c57808e04ac8028fb31f6d0a46148810f19a205c4023816300a601a20b8c03900663e746bc817118ad3e760368027007235e41bd8f9c8523011c0b18053052209bc6ca8fbb8a163c4a148c04702c60a44029806d1eae01ac66880391af20cc4264837b093d3e6e6888d4d00da35bc0bf8d9784d23eec344c6890e6e1ac414d42918676104c20e82911b290716036856d1b1e365c0e2832104453d267a4843c9e5f00bc7ce4715803a024237cc0530dab141c78946cf89da3d6c7df469189de3cbc37c8f9e833b13840ce468f84660382291c05104f910463608690836f05fc291416380da360c1bc841102c60424688841b09de0ccc7f4836082c71c540368d8306f213bc19981b70d9e344420d83610daa1c243478f9b02c635727cdc06d02fa3efc7cd46cf836e01b46c18379082200d42778333009e02c47e383610d9e1cdc37a843d07de03841518f088d6b112c21541b78e2a01b46c1837909de0ccc6b7817f0d6a344420d81b70a453cbe09583330d121b3c7fc81608d6b1044058804f1ade360c03683790e2a05fc7f58d9509de0ccc35a8f2e9ff30d841338d938826040a38acd4d00a23fe420846b58e221c5439b871b0d9e1ad41b084130206099c14d44119b0610446688d931f3736542ec8d969b2701b41bc84191faa1b3c39b86f5087a0fdc806466f890e3ce2208cd83082235340368d6f02fe0de4668866f1b26401c11d86718e2a1c6c35a829c8cdf01b41bc817f1fd63e6c6ca44119b0601b46b7837919a213bc199812f00a219c468880ab083610441b08d950da6143433746719b06014403683790ce23654808c4191faa3fa636787370dea10fa337c71b0cde3fa4802500f80a219c2805c02f1e823b8c7ce4fed82fe13e47adcf5b0a293c2e032800d013d19c609782871e151046199841081df19c40774fbd83d2028213ec12f04f91bc639f86f09f3b0cc42648fbc9dfb10644c543fd8666402a002cb8116fe0fbc002823b07fa364a201c05f1df90ffe20183fe9e5f01b47ce85148e3313b438c434986620d22399c12b02c1148e09584f11fd901e629180788e331c643998f2e8de704bc379500d9b26177c6cb500b88360d827cec4c71f3940262b88d908de709ec3795007898e3e7a13ec50d04f9401605580ee9eaf043c7ab4ffd86760174214836e9f6b011c7da4fcf88ee102a6c6c5011fed01b67e78d8d0a0201b41b98ff78676014c1b64fdf89fa146a7e7cfcf1b0601b41b983751af23f4e01c80689f6313441fc859a9ed300740524f57806a01aa35cc74b0d720afa036cfcf00d9227e25b8566882310841368fb080db3634801806c82e33bdc05d406d9b1a3f7c6c18d6f1eae227c688806d00ca0e2c01a8d7919a205c42088d4c913f01240368065113e0e2c01a8d7919a2106c7fb4f579ade360c802838b1af23d5c0848cd11ffa05c6199812f0a0605c413382871b2a13dc20c87309eaf360c802838b1af235bc68880490836227c7ab84f71fa53d5e19983610d9e3da439b8d950dea174c7ab843c913f099c134889ea00b35bc034803318ae029c6ae8c831e623ff2801c33b0a020e141b65001825e1bca7ffc5cd051d3cce084806a913f35340978f32882335e46b78cd107ea3ffc6ca85d31b26098411d889f081b103422584109fff13ec199841904d61cc61fa802f087a1bdc37d87390e121b1c3988349093a16ea7f5c04b1fd53ff66a68fd309f6012c20c826b1faa3da636a87090e6216ec2c08f689ff733447fcc03500c93fde05583f501de10f4338c6710d821bf27fac03500d13fce2e684309f8f104c20c8fc7020502ee01580ab07ea02ea1acc33906b106de0db83609fe311ec08e4fef894e159a336c2d303f1127e01783f501560d2407786c50e6e19b224dc49f09363fb61348160833b0ce401f819c9fd73f540db84f9825613e27f0c26b04d23f846ca4e9f8d8e0fd439c86f70881147628e8e9e9e6307a47984fcd896612d401241b79f9a1b520cec3bb06ad01e60f381b700f206727f4c26702e13f9e2de84c09e93104c1b8460b8a86151c3058f489fcb04bc0b84f259e4a1b2a396c7370e593da66c985dd1b2d13e627c8f689fc7147c2a3427d84fa05c27f0c4291a21) (ReplayFast.packedGroup 6 0x3ef6280851a9e5f143c0b74f278052068c7a84733808e09a43994f0b89ce053a77bc449085d3a3e07980b49d13013c738c10d00d5395e22984908d9b1b3432881409c170fd41a44cc1846e18ac793829c893f013c34340099982127c00480a71c1538d6274814e9bb70bac19282cd03a9368601c838900d134fe274814c801300246604d0b837e0532635c3fd0836192e32586d28ccf013c08680648cc700dc0a4464f80a63f4a13cc04f04f102ee029838500d1020e029900280130134804804d0cc638d40048065021e04346858d3f01061b2433380bb093f3fec63540838cc638d4026800900ca043c68586c30c9e3a3a004c49f1bb6020c00480371b4205e48038e8e893f198c71a808306e601340b981d903d23a3c287816b099239c4133827b1a7e3c2c0248331021e342c20d849e8cc700243278e8f02fe3ef46ed464fa00e020e004804d00d2009c01b8035006636846858c6b09aa020c3278e35030a05dc74781731bb5193e2a98d3f07ea02ec77b8348810701341bd8e8f06ea3a2478e8e70801301348058d0b1ff23a3c0b98ddb201a395c01783f51e5e003401b80331b4231ac26a8ff1001238d411b81410d06199c060400989aa0fd401783310256154c69f80ab008e02ec331864f0cce002434286c91ea2020c1a54ff1809a0dcc1c283491fe239c2797c04d00d20dcc797500d80720e2c0344ff99ff2402c685804d0d8e402672b8039201201a2805c04d006a01a41b98f2f1cae40261c48e889e5f01347978e8f00d2401e1c68e88a00b0a54147826912f53fe627584f103b2376a797ce891e5e39c4026838300d13cbe38184ef1e5e3d4c1fe8ff91a7d3fc67f886c49ffb0334179847f1d313cbe2648f2e9ff701347b64ff982121b1c685468f80620d240a083ef0d1d1aae087806487931aac13943c3878611341e44ff189f6012c2b58fd702bd1cd60fa87349a27106c68943fd80920ff27f6c59f09813fa615283249fc308a412d4fd98a1a05ba7e3c19b09813f16174825c9f6f02d40124405880a0d6a7d9c4af0a853e8e2eb84969f3f363c6874f9d88fe3a6a7cdc3f508793e560ed821c9eb7067c10e4f4986260b7a7a2cf190da53d0e76a85ce836f011c0db4f3f84a2101a74fce9f0d853cf6137841d18ad3cd623784089e6311c41df4f2f8e223e7a78ac4c902c13ba677987131e813b2e26385149d8f13441a44ebd80723a9626d83569d370bb474c4d138832344a6cac05100d135c611780b49a8f178420547398e7235c46a3817d1aad364e22a84909b23014439b4d8f883610746c44d8386ae0d54272840a9af310143524d6f80a63c5238dc0530e353576281851a872f0e5c03e4d4d96f62df42324d1184d209ac6894cd189ae146a2c2c5ed0b0a17aa641c4e106ad2e06027806896ff3b4c7ef48c18c860cb23a5c637092d1cfe23a811c8e731ce46af817b1a9d1ce60bf81871a891cde0f587358a1205ba397c5dd06591c8e287836e8e3714041b7460b89be182a387c5f11d491c2e2f88f428e1313c47f641c382fe070a383c2e71f451b9617386e481470ce4051470580660192381c04d00c91bb61bc90068937011c24d46138be2184a072c0e50889181e23f8ec6827b17c43034129825204f20a1c129028505060948140868b0cc41a2434b86620d2a0adc12b02b50d86199836082bf04ac0af415d8256057230fc5f30c3d186e2f9861a8c3317cc30c46038be2180a302c5f10c091b0e1bd8f2e8cfb1b0c33e46bb8e161aea370c70b0dd91b0638586e08d6f1b0435b464d8e12193237dc7090df51b7e39186de8cbf1c8c32f46d98e6a1b62354c7350d51198639f86608c8f1cfc32346dd8e7e1b7235ec74b0d7902be3a580ae8e031c6c39740098e6e0022251c70f0945111e38384468dff1c0c22346bd8dfe111a35dc705088d19863808446857f1af415f46478d760afa057c661015d002632380088c9b19340044731896e1512365c1131fe11a260258fd884cb0cec13244cf825a3e5209fc4cf027d149619e85248c5b17d479f462b830a3d12313c30d1d950ee619c83b88c2b044c74d40b5822a02d22c8c5f90b2118462fb86268c1f17dc315460d8bee18b20b7c12f02dd05b6097816c87330cf41cc411b8226046a08ec1130239048e089812282a304b40a8414f825a053a0a5c12d02950536096814c82d704bc0b5435586720d521adc33906b514a62fd852889f317d430844278bea183a1f6c5f50c190dbe19d836e846304cc118436d867e0fb20a4c12d02910dae2fa861486af0ce41ab435386720d4a148c50b1ff9071602d8f3480f304c403c417380ae3cc20b8c05f02e5058e23e8ebc81470ecc1ab4071804a12cc0b7406d87c610aa002c0051b06058c0258d4d00e201b4641804f02e2028a002c1c500e2013c78681c5000a1cc46b7400580e20714027806d1a9a13c40bf86cb09f235340e2833b00e2013c1b58fe100da05fc1488071021233440e2833b009e0dac079836d094a12d4213803908660d5c0128397000913e66a681c5067601c4027836b1fc201b40bf8ee91b2a1a2427c473180e204340278b7f00da01ac7ab8039006633446bc83f506f623047f8886c8d9701ac01c80351af23344363c37b20150a466bc837b0521154e0868f3c838b07140388371809e00d413cc10900c907160e28d4d0a1e))) (q (ReplayFast.packedGroup 6 0x125c23883d68ca718ec177847311d613e2309c27501ca269c309894305da11d481b82170c86282424b870f061a0edc506893d0ab6194c553461381ca184c4a0827501ca3e444d34a1f8a6225de18486ae928327e44bb894093f30bbc320903292ef0c2c51b4613861209d407289a70c26085c49082ed023e11d481b8e9914b601fc0668a1f05c625dc52f8641127a14ac504830d13f2062c2ac90a703c61a74349497785c614c423586050e861a640d8813712ed184e2ab8612a16f0c3451bc2ed14130ac4321832893af0c344e9c2b12151184e13a80e5134e274c309493d85de3bd249dc2051181184e309874d0c39184e756893d0906275c233847508e211cc4a086131275275e3218492927b1a9c4368a09127a0bb423a8e99016e033451b82270c860b8c1868329052a262c09b823e93a709d407289a70316082c4ddc3091f0d269e47f82ed08ea42d44eb86432066413c4dd830d134e1564436904513a521b618485b910d942d623a90418c7623227f4c2e905560ca2754c05702d535062ac861d86121872464c4850925231e187863506511abe2ab86ae918b033408d48c389c60532453c5cf0bd522760f1904107a1224e3208ef4911711b4302487d9f421812436c0ed0c3e1d96754812681cb039432188c48d731ae434981aa8ec70ab4194469780b605aa072c86d04ea039446243c985c60f22072c2ed20be229c1808475206e411474c807f0202230c05b80ed10fa222c85a90451186417c453821501ca231c17383c9113a0ab4194830d061e224c46485590ad235021e4c227052e04dc11f8697036103963b2876301ca13e446485930b5216e444e8227052e0b8c7f483c8a16b14ac2988ef5118d42ce6b48e0d0297138c0a550b18ab6078a15fc15506020afc35081dea15f19ec35150ad88de4112855c30320f542a61768328a14f062c10581aea14b14d4236813ca1470bec77a50a1890a18dc249509f88da184a84dc2fb023d1a5e35486969fd31a543538fe8874f0e4c1d35087890612527f4c1af0576090a7c6c63d20a929de26f8fe294eb05947c64a738a3e137c2a1498186163fa2460c2b11181243e17285970c05202e175907920ad201e2ac870a84eb09d44598a79125a3c1453a8e9d05ee202c403847521123a640668a27121e29ec5398a7701ee014c4c085971fe6293414b908694e7165c17285f114e611a484d86370c0629f484ec73b1d4e426284dc3e114e611a4249848514fa0e4c18484470dfe19f432b812708360f3a84cc30920f5425e22a83c4a12b13841ac5091844e4242487c2f7121d3de6297860084e716e41398f790c35243e31e890ea1270e4c1d15087844e421c2358edaa123165c76d508f81aa102a844c4752111423624286330925422e29783a2a113185474c803b010e030c0125087816e24b417b8e9908ea29e276dc2e51db6180a842c12704e61ab63568676a10713941ab50818a1205b283fcea70c3941f61f380b4a0f7155c30e50779d5a180a838d075039d23ae187848506521754307427584ea23ac83882eb0c8641dc187904ea0ef09d447590710c86250c74e870ea0e32a94187863905d6413e158832891d70bac475904f0c4e41dc838863f127e41e676f8481038e3bd283bc627065a18fc838507589c6053a839c0cd04bd41c6184893f14162a8c74e85590422419454e504f856209d275cc2eb0436413a745c3e3085909c60aa827091d709d43218e8b11d5243e2398ef50a821c3a475c2eb20660c2449082b1065a189c102890f11d615640aa8eb903c941be2399044a0db0e4c1e8506b80ae0092834c55920c5415e158832c9d173a7445fc6430e1f0f5c24b427585d609d443688c51d3a40dc23a81c70c8622fc77a88c70a5e0f5c7454275918a09d443646af8e1e187213ac2eb08ea190c82b88c906560cb4186830b1126229c2ac8211052a0c241569045113a21f4461822702aa03b42dc827503ca1a843575067861e18e41954f0980ba3c22832c52f20c71d2430e4f438a0a3d0a830c30b054e0c9282fc30b054e0ca21b4c50b06d1107e2f9855d07a21b9c37786570cc219f43a88127083e187a82ec39320b53b6e76d8242a0b7187437583d0a0b30b4c0e85057861e18ec19540d981b23a6282ac5a909f1414e35d8752a0a3169c27c504f861a0caa826c4751d35412e2dc861aa093190c821504788a6101a822c4830925410e2378492a083196437747458a163fda360c6c10e8940fe0208148a07b0c24093861b01ce16cc146503b8a6a31b281cc657079d40de23a8eeea06b11d4090503386160a94194444187ea110478c802f0d92382a818c03702991c6e1c2871aa05f13ec0af502d816608c27b4c0551ed2041a815c03b012940a6242860ea04f016436a4f3789fa3cda763c3f91d8d40961e890238cae1bfa39ac0570e6940862788514a03f13c47a0501d8d721a4c0d74f659eca057a44fc4b1113d406e01e814ca02713a480950038082400a347c4d50d1d16262c482309fb700ec7ed50198082139c12c814e9e4f132c793501789d201141ad452580ee149280ac0b1049a0382809c04506b1402e7a983fca013136c1c380a29af3010c6bc40a3807e028a803c3a70dbe1bfa801c4dd1ff309340a74ff184723fc21c0c50107013fc626981409fa70e1c28d4395872a14a21c0c38104c9) (q (ReplayFast.packedGroup 6 0x210206ec341179201c408a8113022e03740ae8bc50d9e2f5c0868b4f0e32148c5ca876b004a0cec3cc841b17811dae089812d0eee1da60bc8b6e8e330d045e480dd00e205745e2810d022a116422f811721be10b4012812d058e0b640e784bb095a01c4072837f070626c2367cbc9022a044c22c845f022e16cc36782a9020e10ac19d8025025a04bc5b78b950de705e43bb46cf9792045408b8b4f0de60094096812f16de2e5426581790d9d1bce19c833b177a2f04024864b021e0fd4595415d81ba0d045e4845908be2eb45ca827d02ba10bc379837306f21c8c5e046f380c603920aec11508b2117c13d81070de610aa06ec341179201c408a80dd01fe03f4133827b04fe2e545eb815d179a1df45728b0115bd057622f845908560cec5eb84f10826045408b8bc5004a04b45b781790e32104457c8fd702b9037608a8117170e037419c8c3b004a04bc5ca40dd822a114422f8117177a036c595840907ea1dac3b4802481b70454089845108be037479f80da98770d045e48b87022a045c19c8f29004a2dbc0bc875a978b0dcc1bd8bbd178a30be2708ada970f0d045e48b87172a2eb65d68bcd86f61f1a5d6c77d09e22b9428a8b0196021c4a3bec1790ef92e1e5c38bc10a1e116422f827d085e3bfa5c3cb4f179213bc1bc83fd0da22c067798039006a2ef43618b2a95cf12bc2a34ae58992132c5de804516dd2b7e276851495b70ec41ab49b188c611444d84341978a0d043e7807109ae1f5a566c38d01c926c61e0854692df044c3bb47cf822a045c7e64341807201c45de80351656114422f83f508122f1426b845908be0e3428d850109fe2f045eb842b06ea106454f41dd84d625ba038c07103ba0d043e3c03917790d060ee8acd179a01c41a081a90efb00dc5b7434188a2118c1a083c703ba2b345e683a1058e0b640ea877c83bb07743d6cee11621077603882c705b20754231845103ba00e41e387ad0f8e2fcc1c690e48f8f069c3e347ad88a200e423183c703ba069c3d687c787421df23d6c03907ae2fca3bec1131201077601c8037006a2b7c2b98adb03ba177457341dd958e2b2456982c708a20b5422f8ae504c6103c1fc823d1361029613d8fb880e30b1c16c81d517f61eb416382d903aa045416781170f9e30bc03881fb025e009456f81130ef901c656f8115022e1f1c0528c3b03ba2eb40978070814b1f1c08b80a5022a045c60f812f004a0ce45804adf970e438456f4c2f8f9e1eb416382d903aa118c08a82cf08a2045c1e38339004a04bc0fd8c05183e1f1c5628b878346069c5c34c1f88c61164228845f15ea07747914c05822e02923e7c7ad058e0b640ea8463022a0b3c2288117179a2b343e783c70672009409781fb014a2be23d6c2c705b20754231811508a2045c3d68bcd159a30145b781a90f9e0f141e38339004a04bc5ca84b5095a1eac0bc8fd317911f3e5b781a9022a045c3e783a1178a2ef419c8025095a0e241ab4c05858e0b640ea8bfb822a045c60247ad8f5a0b1c16c81d5022a045c5fd81a5034e30145644c0f85b20b3c7a64c05829a04b4255802497f70b1c16c81d5022a044c08b8bfb0efa00925fdc1130ef51f3e08a81170f9e1f440124b018fa22c041d08ac48f931f240c1817d16d51f265c1817517511eb616382d903aa1eb408a811715be2eb43e48025025a2e1c0d181750f551f2616382d903aa1eb45d68adf022e0ce419d8bfb181e00ac27d804b180a2e1c0d184d502ea3d443e4867e980b12ac0a647c98ad6057c7eb8b108f5b045408b812f004a12ac3e48adf0f5a05345c347ad895614240d18c1f0f5a30bc3ebc38d0a351eb60c187ac8f9311442318339078e438c0d287d1180a1f24228846306720f1c0d287d1180a0b1c29787d715cd30160d28339058e11441d0857317ee14bc60287d78fae17741b550e389560ce487181a70fa20e840a68b76a1cb15cc5fb50e3829a2b223e4c57315b51f1e08a81170f921f1c01250e1834a2b22325c4190c963f5286fc33f067610b286ec131025e07e286dcedf007642c212cc259217943660cc81fea1af0ce419e83bea1ab062c1048a9d860e2a72869c4e51af20d6404681228363116c22a842e835b06c415a81ac91670f6c1e1427588f618f42d390ce81cb039413a88b2a1a311d424950cf85f613e2703c5591c0d1d96184876484eb039413a8a78a147120485150b1890242c2866c0cd04c1432e26f8545096f12dc2d850bd89ce05424e1c481217924b618a82018b8a121c30741fd84020b340fe46cb819e1b2a462c2f3118909d60728275138624b27c3c3e10d79270e7c38475214229f44e190bf144e0b8c50f8a7aa193039c09350c7819e1022862c3f10d79430e242863721830c5430650bf88ea3aea85ec0cd21613e1e7c390bb8c7a125a85cc473090a18cc24a50b185f63a627c3c63d125a1c3c52dc2fb1dbe0edc316493f8dbe19e2475c30f0c763fa2449c47311251c1e1878a0882db14340b646138316082438340b587d602d2072c0e504ea184c49f82ed11d6296c5514aa5860a062c54ec5591f0d296e158863f134e28de19689d5861a08724d3c2b1128318fc19448eb856224fc17689d50a620b9c475894114160c34194863912ee2a924a0c21705ce14c4182818b214e1a4c34e90b091d701fc0428ef11539184e309863b2142) (ReplayFast.packedGroup 6 0x3bb47a84387870e30ba3bec4c9068d0b5601e82d48ed3010456d4463808a2b6a06dc0db0f590b1e0e383b7012d09f67928fb084f7144c07240db858e039406d8b01025e014456b8f0d12b5076607c811081b70b1c072876903b22dbc06d827b04fa2c9c2318ba106ea2e943bc8b9c88c711640ec8b6f0ed2036c13d827d058e2c9c072846308a2117c0bb8d4d06ea00143bc8b76858f1da40ec8b6f01b60b1c13d827d071a2e940bb8004858f1df416782c701b60ca4089884100c6190c43a4841859e0b1c06d832900a221043e7870302de189c7c2477d80a204bc08a8113022e21ac38c806300491da606d81171d562bf20ecc0db03b2013457e81d9009a014457a817b15f10b5627181cd02990766038803310821f3c0ec82cf01b60b1c1928115022e1df4012812f05aa1da23bec2cf01b60b1c192871982261e3216ac51b022a044c22c8451022e0e3424887c90f1a009213ecb8302ee2ea213dc27b030a05fc5b5427b96e605e45cc40ff871e01a206dc45908be036c086827b01fe04bc13e8ad7085e0b5438c872312d91c6609781150226045c03187cf004a3f94152878c86df0edc7b842d58a060aa47f240ff81b6043422c845f01fe0b543be871a85ab09ec07f833b1362036c1b782d50e320e0c77080e506f62c3238cc11508b2114408b84910e32039403180250f93044c3cd471986f6306a1b7c27b01b60434087845908a2117c270803906fe10cc3e7840b06de175421742d596222e7207fc27b1dc209ec06d810d05b2116416787190f92018c3e7870301fe176c2f182b10c1e08842b1820281ff1c0c3e7845908be10b416c82cf05aa07e42b385db05262bb42f180ff17691f2626b82d9059e01a401980711fbe080c15882208e3309ec06d871900c61f2456d81d900e11f265718af08e3309ec08a811701ca256c3bc8f29164509ee06d806101ca036c0868061009a0144029827b0016043c228845f1356256c5919095065e102a13fc37901c909ee22c845f085a0b6416782d50e32176c101829315da2bd407fcb03059e1164317846308a2117c7918b19083609bc4fd855d14d5036e06d827b01fe1c1403841d9839a2caa07fc0db022a2dbc0ec8b47009e03fc07e827f000a116422f806f070610aa0ecc1d901b609ee026804f15d9076606d845908be2d3c0ec8b6711ee09fc21580db169e07645b388f704f601bc1c187c891ef116422f8b5b02f223dc5a54b67822a116422f80fd16b605e45a5827d200210d20ecc11501fe2d6c0bc8b4b03b205ac0f48aec83b32d9c0ec8aec96cf045c0b3809b15d92d3e08a85db169e03fc2f18b6696df00dc56d4b4f88b2117c5a78b2708552d3e22c845f16730e142154b2789ae3ef206dc0db001600cc038845908a22ce41918493164d2ce6089886a964f044c43a4841822a045c4204703822a045c25c84bb0049036e38180db160d2c8e3e4800495c72c340bc8af48f932e940bc8c1a8ed31f245e4876917292b4e282856691a30dd407240db8ef2039c22c845108be01bc032838d07060134028842d01b610245698ae315b62c8c5fb8b3911a2302a591c17d15f12b8e22f845108121164073842d15c62c444688c0b02f22dea588cb7702f22fda571cb3902f22c8a56dc1c111852b4e22f845108121164073842d17422e7459388d188360fd446847ad8f5a01345884ac984060872563c03300d12b1608b8eaa9363045408b89b093571de4029895a92df017c79748f784fa10ba3b5c86d11ed1c6600c801b09fa1daa06ec07101ba013457c40dd814e0134562407180e21c643bc80dc92db03944adc96d06f6256a4b6cbef06f22fda4adc3751815210625584ad00491de6270803907122b6a06ec95b01ba1de4096812f0f9225ba3bcc0dd0ef200dc42080a7159121063bc82c705b200dc0e789ab108200d406e896d03462b1a4b6c9ab058e0b643bc8037039e00d44b680dd02262b8c5698b4f00c62cd25a7cad308a2117c20483f510fd2cd61bd80e495c7068c47149ab8ef200dc4b680dd03062b2405380dc8ef3256c06e81150226045c01284ab0ef201943c687cf058e0b3c7508981029e3f943e4477982261de24b6c95b1dc22c324adc71901ba01c416c82c708b20b3c26b838d0a3613f428184ff0f9e07ec3178037180a073c60f89ab12da256c2ab8ae303462e2a4d5c2d9059e07ec10a89ab0aae2e2c0ba8bae8f2718fc19547198f261c6439a8b068e331c6406e8c230ae2306a595c03717f52c062818cd08e330b6416787930a061c62572c03502212b5e08a8117067200e401249b1825a00dc0124793974a037408a811308a2117c08b89b102fa05d40bd8c1b000a2f7c0968f29006e400c197802517e62cd4613840f07f21e4a4d8c1150226045c4d8812d006e1de401249b195ae037416c82c7039e00140d188418226238a3e3c59f09f11e660e785488efb176c217476b89ae0b5422f851f098217842ed85908e333b840ff816e84b3010412c46cf864a23a21a0c1831e4d05762778f4081bb0d045e480dd025e1dac5ca40dd86822f2406e86cf17720b1c167832502b91b3e1a08bc900e203941bd87c717890576089886b022a044c228845f022e018c012833909562ef43bc818516de053c0ae8b2b08120fd43c9415d86762f0419c8bbd08b2042480c80d5169e437c5e9841b07e6)))) (q (q (ReplayFast.packedGroup 6 0x42c486d80e083573ab430086950c8e08d40d5505998162ac429989e4981714bc6054aed85f22bb23e3c2f90f8d089627185428137007c00c809a83bf0aec112905903bd027e00e8017013d18be2e3862e8b1f163c1f582308b5721b454842778bd609dc2f643578812102c2d58356a22b12d425d8562a2271564436511185ca222a828c47920a13fb62ab855b143514f6117828c88fb11f429e462d8b4e179a29ec53d0b4a0fb229bc47d0c5a13e429b853d1fd9443e28084c09fb7169c1f6471580761c547ed510d8626171c31c860e8dcb062c372510b860644262988217212d09ce1818272a20f138c71c5105807a440e26e814e9c6b19d42d98ead1c6a3d2a71cc037029d07962ac8e3883c3079415c81e092df173407c8fff12de10c271ac5930bcd01160228e34a2030c3410d8326a1ff003c00b8064a1fb16ac26050fb83aa074401e8f0aa1f30e0c216505585ea41524a0c03d0076096a2cec2f5055a25022ccc59d093a166287bc30d134d2f162af8bc4a1eb1a540d7405783fe07ec02b8f6ca1e700540058094a1e3045c16f50ef80663652876c477078e116c20750eb85e6033480d88c4a1d30c0c84b50e7833202241cb50e589ba136413050e38a2615fa870c2171395437e298902aa1a70f8c781c34d1e05433e3608a82a14b04c409781fa8aef1c842bb4ba589c615122d1c2290b5a168c5d24fdd8bf63f7284bc55720c512be2578544a11f00ec01e8260a11b07fc0fc90898a123f927e6cfcd165541e60198015012141ce2d48631165541ae1f58464a0b3054c144501ba05e406c12d4eed8b263bb2825d09f1f423f9a817c25b09ce097a815c2e7035e3e8409e4b4f95862d3c559501f84ba0b7c09a81890355400e2c9813d08d616bc5084c0f84ba138c6074fef80fe3bc27f3c0850a6a06b25c1cb8305963fa27ecc4e31db93f5e183907e9e530c3c7944b9d861e18e47f44b4f85ce2d3c7d08b9c9b6306146d84fd388ba113c2044fcd84a242c27e3c211060e41a27dec2191309024e01980929f7306fc12d4fb1809a01440fc4a7581ea29d27c2c5090ac93e0616583289ee30bc42d48af9038209727b2ce9d150508b61f485bf0b4608b27b1c5030bd53d36114828881af0bc406b808b02351c160328705006a046a79fc73b1d4e2daa797cbed187206145c94f298c720ca2793c24705bd3c9601981ce9e470c3c194416da10205b43144f1580a23f62786c0511fc930be0438c2e812700540494c0586e614520b8c315180905ae1f98e1e80b705b40b8816b00b610c2770cee114d93aa62d780d504c12b5e6ae8ad704c130162b0855f180932866508ea91b893bb609a825c9dc326840aa8a1886cb112c21640c181ee0d9421840bd8182000c05e4ec78896116c1e34ebd8892425a74fc2f1028e16b412e4e0b809a01a26ffc531031606aa5fdc08f17f535760a385ad04c12e065c081109a7f0f8c7d54d0b9d5a18125e0c1150456196a0a2c14501a20982360d09f0d822f0261dcf8100163dfa617c08b00492f0623685351781309e010809c97ef12947f749db9116276c5e48bf685b30b4c16282d917dd308e07688d6983f0b4c162825c983711ac302422d845a164213ec27d16b5303e12e825f00820532605c53113b519be2e2866e980b0bc432d8ec5045a13025fdc47f02452ea606a8ba897ef2aa484f89dc97e73a64815812097df3b147e382de97bf23dc2608021013d065e16f8ec5032e13025ebc03f06b52f4e028816a979b0f646ff4bc988d614c43024bc58ac213025e0c085074d2e7629a8b9c977b153c2bd4bb98abe0e525dac1970a512ebe01e8d0a81b30bcc06c473d8a5e1cf4445c52f11152eb606a840c97530d342064ba589822e840b3828a83a7074c0eb819304412e862e085cb09812e7604281ae97330bcc74c40bf805a02fa5cac38d1ab92e2e1bd8e9e92db0dec4b6435389ca0d4a3e7c4d30f9d269e17789a6970f0f8c8634b8385e641ca5bdc2f920f12dde0bf901e96e700bc7054b6b8606412a57cc2f515f126ae02989aa96cf012c817490f88d6243a463c2ef118d2d6e0178ec6969f0b9c85240d988f603625a5c4732119181e089860684970bb408f40b3849602ca202c4e508092d1e0228d3e91270bbc4494b2b8902433a591c38b1d791c8e02f8722899f01142674b198242436c04a4b11890a0c4c307435386a611fc8694b0d8b5e102a583c2f721112c0e224845315fb16bc8474af98b52109a57ac1fb03fe01cc8354af185e2416412e4aed8a8218b256bc5a3098129ae2e18fe6817f0fdc11e80be816702cc2c449ab87062b1a347cef30d021a3a202c043080925b60bf8f148207013c05881090205256e28385628f9f08f40a0453b8ac617141b4436f84d205820e6c3b10a8503761b7837314d61eb406e896d1ee207341dd8ad700090dbe06e8a6b0f5a0dbc0e6819d0a761f3c0298051000a2b5c4ad84fd13552b5e08b81130122067c7b8839b01b621045f9453b94d614ec034484189aa210229dca6b1ee21eb408b8113012214ec1b78051009a2b5a571c10702212b5e60789aa8d9b135401886cc94d7002c0198070839b044c08b81cd0121210601888408d9b3b1c11e86cc93f713ec025856b1ec926ae16c82cf03f626aa4d8c03109aa3d424d5c0a1160d25b61b780dc91ef006c7b14841868e) (q (ReplayFast.packedGroup 6 0x332e2719030997708ac747419785e2065a5ebc4e117ad27461d089d09943043c0868fb6993b014c647c03700d126962fb82291e9125764d2820d041225724d2c9a50426259a5e6c17d16cd2b5e00b800b01c529de07681268b43168487e447988f23f6a2bbc5770ea1220e5958a7721451c3626f85468d7314c435c467b9a823b3c44541699d9e181202dc16d0cf622e4157867b02da22e40b48ffd1f7a2f3433d816d117205a4179870d08920334462881f00b608841118fb9037e4304099855f0ac22b5a33dc05b11060c540b68fbd044219ea617c55b192d308e26f84b7896e150a5c3c2272235220e0b68fbd02d2220c74e8bcd1846323c0b6881f1172016c2fb81690226220c17b8ec50b8e3e9c5c38e99018630ba647c88302d20bdc0b688b9103e016c2fb81131d8a08840c982df045e30be17b85c705523e9c1538c2f0241308e0b4888305ee044c02d8c2302d23a741ec8cba970f05b47de867a910705b40b4888305f622e44c28a2f139604dc0b682231f7a05a46b490b30292322c82c4b4f826e28ba441c16d1f7a05a464c8223145e26144e581371ad10a9e07a8165051d05b60b4805b05da0c3c3b1805b061e05a4176832b169e0a9c02d830f02d20bb40898c23170e086c74e816d07b2323c1588883115a055444c4b8780b605a4176830f054e2d3c64c82b1040204045c388831146223c09b8d1499333e9481f811a984717dc0508fd103ce3cec7be8628854f0a9c5a74bdf819e048a5c3cc2311592e0e23d8b86969f016c0b482ed1e45275e04d8bde8cf7028464c457f8116032c08d4169926a05a402d830f05d615fc19445ab801a002c04e458d806e0192213ccd919da05e466542598a7e16942134169926a05a402d830f134e21d20b4c169126907c62c6823082d321d402d830f1fd224744ab890700b60c3c43a8fe911e614c409b82b104020cb4194821d058625440b4862903d607c41458929052e31fc0a58c9c82d316cc2e38929044e0a5c18080ed2109016e02d8a9902d2096402d85ab1016237a2d5c05b1532016c4f3825902d2085c46f89c314963b7c03f90b1016e428c29582fb206629bc1e489a284b3016c54c805b02d216ac12c8eb91436268c176903314de055415889d320ae0b2c7dc8a4b052e32822d5c16900b62b0c4f382170a6209641258ab908d616ac33d818b13ae286a2d5c2b10b5519ee5618b4f1fde40aa2d5c24b1572164c2cb8b831495096602d88de82d3256402dc25900b63f348518edf165642c40b4867b14aa021c40d881f21b63f5c06180250a72137c24087c70982155c2d580f706ce1724218416984b23f3402d8edf010e19ec40d881f21b642c47eb80c3004a428c29c8b2b09be120407a82a90f8e2e842608169051d096602d8fcd1dbe2cac85882590cf6436c7eb89c3145e428c4e590e10446261409b8c7d1efe0edc0024fd78cf622e27e6c67b12693dc609b89848cf7016c33d8fcd10163ae448982ef206624a415889a7065a0b2c7b888f3123a055414b82b105de3ae48198ca09f9b016c33d90f70cf60ac410e832c8cf7016c177867b10ea3f348288235002e1c1233dc2ef0be60cb4194820505fa0c2c186889910ea22b459590a316f63b7c295888f00fe19ec2d488a28cf7062c17182272039016e02d8a970cf6016c49a8e9d1dc32a0c75ac309100d38d626f85b08cf7016c33d4c8b88fe032c890467ba1c20c2433d48078aae417233dc9cb03c714c484b405b80b6078c15888dc83c7016c0f18eb90afe3a74158889913b623322bfc2b110e907962ab870a80b7078c75c82eb065a0ca410282fd061607945368a191dc2156443681e1157a1a8c350867b0ea2016c093861f01ce16cc13684310bd6322c1c08dbe83cb0bac194830b05fa0b2c19682051d7215fc0f288071d3a38d475a86ad13e63ee60668fb911893ad64b589db132538d64fe8a6113b714bc7e3480791e6244c49486ad8ab2055430e8eb503c1079675c832d040a0bac19482fd061615fc17286ad1d3a092c4ed8227100e0a5c0f28a11141e11ac2cb852f1db638dc05b81c70235201e4b588071325276e4fe880714c11ab6479891312520a5c0f2c15503c915fe44c88750ab23a7483288cc83cb07948408dc483c73f5c158832d03c6255c17689d483c70cb41028fd70afe0c2448382ed04960ca44ee830d135215646a0874d0ea23ab4350890f03c626cc15a8ffd13b515fe7eb857f0d5a0c347f4832905da2472356c53105ce0cb41028e3505da0ca416586ad13e603344628b8304b601fc8018135225515fe2bf8531065a08cc10e830d06520bb4479813722460a5c4944e358d5a244a2bfcfd7061640cc7f482ed123a3f5c81982c306160cb410285310afe3b3471a903c8aff1d343a88ead0e423d2c2bf85930a2217b2895cfa10359442e3a68d409faf223c46e8fd7054e22b4447910b11b944a610b90e8a1eb03b41394fd790ea0bb4194832d061a081435688988e3b43d438f46ad8ab214c47eb871d0af509c61138297060e16e407682710d5a049a5fdc2f717f5449e74e8a3ca24b3db484649d593aa0ca2891ce37029635d20c6c2ef20a102060c68081035d4486046811ca23f071c10f50d99dbe436c58c8f7f21b144761a18e188b17142c2c5511b83160b8c32351198aba41b209ec2e50279445e2448464846b) (ReplayFast.packedGroup 6 0x10d45878c8f00a201341b982db05920b4426e8fdf04060f6c5048220886b323c0268457009e01441e2845d1ba22c3c27f8435055e2bec5778af715fe2c6c0bd84211f99374616882db191e013402881f9003617ec2fc812d098213740a38bcb1d422572647c373191d2bf657e9012878b0dcc64e434b88c2113c231834b0789372e5d28bbe9b5b04b426e8caa9b5715cc6104da58bee158a61bcc370ba230e20e6c5fb0bea3f2c6d28571184a073461e4da58bf617d45e781cd178d363602090148a5b14b41a24d8b86ee2d6a6c0c573182135f67719020995717ec2fc833b221d3116622856d001128362ab8a0c991315b45d28be498bf256c2b68be6868f0e841a34ba58bf617d45d2495b8bf617dc4ad4ba583822e925a7c26f16a52bc61bc8bdc95cb15c461249b198120ddc5fa496586f20dec5f84725974e012c60446b387060392358c5fb0bf204b419c84e909811a1627784f1174519fe2b88c128b332f943bc8be08acf13242638c0089f30bbc27c453b85da046a28cc3f309a2166a27bc41909ee16ea253c247205905c62fb817085eb0bd42398f8c8937013c01a8f32864f09a414c86b1064e15ac24d43278d661ac4392856b064d05ce1b9806b02e512861fb897087db05dc6dc4381809a019a1a5c1bf168d05ce27f851a82db176c2eb80931c5904fe27d8f60812701ac27f87d680d7176c2eb84db1eaa05cc0358e2906ea387a035c173069604fc0358f5502da136c26e84c30ba613fc2eb8d8b0442088c0ed819f07020dd401889b1012639ea1c0ce471cba08e4094867f0d0615ac7958b670532372c1338f0c86973d5426d84d70bae2d3c1c0413f80d6136c26b84dd0bb6174c2eb834b0d661a0409f8e371b4639640b58e96827f13fc2eb85d30bb6130c28c84dd09ae136c7aa806b06961acc34084a1094e04fc1f68d8089430e046c583ed06ea00c47148ff11cf50fb670f8e5d1be208e40d2812886973d5426d84d70bae05cc1a583819cb20dd4739434b82e601ac7aa84db09ba130c2ed85d30bae362c1c08375006238a473d8ff10127024c1f986850a5e0d2a1c0ce1f1cba08e414e413f827e35a429d856f1b4904fe01889b1027e05040d28c5f13564072193c59b09421cca0b9c4ff0a323fda0b5c0311fe1024e01883f3047216647f8406b8126136c26e85d700d636040c081771be2372c0b98caa80d701ac0b585310a5e024c7aa84db09ba130c2ed85d309fe175c1ba8e51064e173478685671ba20e04644432786ea130c38d90051d1a39ea0b5cf5509b6135c26e85db09fe175c72c8ddd06ea01447f28e730b9a1c6a049cf550bae176c26d8e1f06ea146427f832680d70fb4035816b1eaa05b426d85d30bae08841118193152e25940498a8d14620a5c52b85cd086e2a4a0b5cf5502da136c26b85db15ca2a140b583c3006602ec70c83751c4105ae0b684db0a32176c2e985d702d62a344b283da95cb3d540b684db0a32176c2e985d707362b9438783dc95cb447470c8a8d06ea10347108035017501ae2ed85d700d608646f5406b84320fb47aa816d09b6135c26e85db0ba6175c03589cd15e228c414b8a570b9a2a4c21b8a8d12ca2a5a035c4dd09b63d540b683ed00d628c409b82971ab2295c1ba85cd0e36356a035c5db0ba613747d38c1f04c20fb47aa816d09b6135c28c80351afa01ac7548109151a36345428ae5152d363629983431bdd35f60268053009e01440fc8f4d140a295c0aa8dad06ea36aa675c23d19d5024e28c806f09ae13742ed85d304c20bc486680d10212075c0348ae501252d3e28c8d8c828700c40a144799bce0fcc6f043ed9eaa05b426d84d709ba174c2eb8af908f2096423e83ed08e6272c5a78a2b14fe04dc2998da2969f2d3c2998a82969f2d3c1a18a82969f2d3c6be506588e2411271dc47121412b962ed85d309ba3e9c28c84a909fe175c23890a1208a2b947a685ce82d705ac71d500589b6137438d8d8a864f3fdc714416d82da175c27f85db0952129c28c84d709b641947bd8327200a0f5a832c51900dd05b62eb816c917f0e840d489ae864f01bc19388bea0bb0ca482f830f0b9d40f62418e8aa057114c2474e879d0e0fcc7254dd1806205dc6e88ddf0d0a0fcc1a5cf21069537460a181770472377a2b3cd8b1ba205dc714432785d611c450483270acd3d5628c80e49d1b00c41f982391ea939460028e511d1a407401883f31eab3d541a5501d800a3a3411c8e2c9bbb38dc6d181771bb92b968078ae51b29401623888c1043a124c186845513a60f1c801d079158d159e1859004864f0bac1878445064e086c2b3496588de400a393c53312c916663938598a00b41142e75003880e114c2494d8b9b160dd46c04ff38c7a2caa27cc64109f13fbe1778641065524f631f893c831b18fc0c64629862a18a23aac5f303161d546a04fdb8612049a5dcc47b218d096617c825894ef0c0453b419b83362ee23e7c02d0f9d1a46025869095eb429457a4fd7860641fa20fc309083d3f3607390049f7b03e47f94ea9855e3aa265dc0c519752f5e272835a87770eec5eb4fb9a01e10aa7dbc209139d3e9e16582c104b9007600e800f01293d260968f489efb12041b54f6785d23d9a7a4c13103a13c8e14885e88a97138c2a54e8fa11e3dfa68ac52b01b932ee1f58cba99b3120476f80731631))) (q (ReplayFast.packedGroup 6 0x36b460e843502562f840038c091b5a30740828bf509920ddc2fd85f70a0e0e842b98565178e06fc0f58ad9174e35f41a2412b800e30246d68c1d02562e9c02f856d184a1cdc20a412b800e30241268c2917ea04ac6d68c1d0bee15b41a3412b9b5a3074278812b09920cc419d83770bf611842fc82dd08ae113c096858b008213046158b370a0e16045ad851d184909360038c091b5a307419d85fb0bf204b427384c10a0e10d2082c3bf020a2b6413e8c21049a13dc61443a1830e05fc5e38d91174d09f62fd85f50a9509365fa83a1049a164c5fa844f0bea117420383f3155509365fa83a10b26113c22e840707e614c44ec410597ea0ddc01e8fa5029a08cc2738c29020a093459b827d0b0230ac2ec8c2c820b001c6048dad183a00f40a684e705aa30841df810518522fd422785f508ba101c1f9899112c214d44cd43479da63092082c03d029a3e9416482d717c240bc0c38bc7068e041221ac56d1849001e003843506ba13ec58544f789ce40c221ac007077e137421a84dd09ee001c1df835d06ee17ec2fc812d1842163426084ff0a0630ac392859515b244142968b0a8b2b13341a286c51ea63f522c6c0071842163461284f709ba0efc2fb8595175e2b641d08557107d16560038c210b1a30942b78bc68b1b17ec27e8da48acf17ec16d82d10bee158c2b4850903f114b60268037089e3dcc75d858c89f700dc02680fe89ef001c5fa44158ae62f1a112c225184104160df8104868f033404b434580560d1a0a4c5fb0bea0892003c3770bf217d4003814909de0d1427390191fa616c4127841509921b1c59784f7168617445a244f786ba17ec2fc84570bee11742d984190e1210ac3de899f16523d742ab8b3e882b0d1427385f90bea40647e985b1049e0b241bb800717b608cc0a484ef089e3a6420a8bfd0ce23f2a20ac2c905a22e943674345829213bc00383770ace0d1460085150e223d4c1fe8b55082a0fdc27b8b30882b300422e844f080e0b2416b84f7166210543698bda882b043443f434588ba113c203814909de001c1bb8345006e323c20a86ed0e221b1c7a983fd0cce2c8220ac4ef09f50d160a4800709de0ddc1a283f307ea2d0427b8f4116c6402c38843458292159c22e844f080e13bc0038377059217d416b87b9133600dc1a284f704be053c4b884e3082a13ee3638b40882b13bc19986ed0b2a1c4c38886c70c923bcc2968b3c868b17dc4ce85f5133613bc1ae85ef08ae117421689970832106c20a8b631d961c4c779834508da0e4c330874d1d9905260038aef06ba115c227845d17f213ec2038c3507e6052438084f7085a2d7420d89968e032f8c61a82c905ae2cec369c25f047625c227dcaef06ee17e42fa84e720323f4c2d8823309f50cbe2739019049e3f4c2d8400795de0ddc01b800720320cbc785823309f61c043698b2f02fe061c5948b2d174a36444a2cb3d0ada2cfa380c37715de00dc0039019065e3c2c11984fb17b6372c0bf8187173e2efc6c8856d17fd1b4e1bb8aef006e001c80c8f0b04662e2c27dcbf916760fd461b843d88323b9c325400795de0ddc227845d080e001c5fc8c3509a2052421e8b5d09ee110459d44f7809e04242c6443d87e60d74164845705a21174073841b18d610b427d84f3175630cc6c88325151105262688377191e2cec5b986c91e321b4c5ae841b1f35001e22e844f080e00dc1bb84ef0ace001c600843d07fa2d8c3338007029110f61bb86d11de62dcc5a08c8f02932fa40bf818717622f545d28d91187e15b46214007800e10f40a484f70bb20ddc27783fd0da23bcc22e844f080e323c57b44f786ee13bc22e835d08ae039c21685f905a217dc16b82890b9e141427b817f02fa2f9c6448bba89ef37445cf4149887a001c22e844f080e00dc16482d709ee1c0457f804f02922e6c032810904be3a64594823b12310526027803708c20b2422782d702fe05f45ed8bbb174a2f94032810904be3a640a481bf078e2b441d0894495ff2d340bf8b528e0317ec2fb86d3169a05f45af856d1db22d82369c0370ccd13de1f983f716aa2e7c598817f021236345ed443d800e159c22e844f080e0ddc27b843d07e60fdc6018b5516622bfc0868d8c887b001c27b803715de17a4369843d0cce2d5221ec41906ee10f437b86f51de63d4c7e180011fa91b4e3338b64887b0ddc21e44f789de0ddc20d83fd0da63c6438084f707e610e227bcc03173e160413784f6800f13bc1bb8b51000e0ff436987011b160fcc1fb8c031662160427b826704da3c345ed84a50081362e1bb8c6a800f159c5a8803706ee362c3338b6516aa0fcc20c80070c95362e5a88aef0bd12d4629184ef06ee2d446c58dcb1ba30fcc6354dcb97b62ff40c38dca9b1713bc2b6857318d60fcc5ff8d91177d2d46807852316a6061c5af8b510ada36445b04b5f96a22e945af4c8f806e09340878b0da1fe038257fcb9f0e122f6a0aec56b0e220572384c04b0e112bee2fd85f703d63e1257bcc4b180e362c5a2404180823fe24b4c98f0ab225a2577c377159910d62fd85f50a850efe230844f07820b541df43c5889e11745864377878a00dc21a9103008a0ddc4b28c0c86ef0f1421a8045006e440c647804d15de0ddc5874aef92ca2fe221acc8f086a0134585443586e601bc647804d078a2c141bc8c8f009a) (q (ReplayFast.packedGroup 6 0x1fba01dc745189a115c16882d708ba09e4603803b16d210bc20e8723176e0a4c1378a5d06f61c6c61c403b84f21d14626803b093e30e201dc0071726301c26a8031024617e42fa84ed06f609343638f4118962d1438982510162042c779868f008a00ec1f78e350a5909e63a282790a1e14042f78c4d18722edc5b4841d04de315c2c685e48bdf048c2d7c0391d1109e62d78c39185a014c13c45af8bf617e426d88f71e2516567e08bb68b1b35e45a2458b9f8230640728563802604bc2fd85f906f20dd461c8c070a06136c26041738a0a17e42fb85cf08260d841bc8173187109e636a877904f2311a091c123009a2c7a091c56317da001c5c982c9089e0b5c5638069006a2d1412d8123046e23922b1cc2d17da001c5c982db08c20b2422782d70a6a3cbc0bb8b4504b62edc11b90ef00a22c045748da11882075c1e388bf180d152e0278f328a6b001c5c9853517da05dc5db80351b2914d6087806e8a5b301c620800717260b6c23082c9089e2ba40eb83c70352274228ec137035913ee242861089f318fc82b40218c7e2bb2009c021002513de186821b1dad10ce31f8af883031ce42198181030605d46e04433886605dc6d844bd8556433225cc9d5065912ce18387548957269c158863f146d10f61768980886b001c5bc83f3171d074616d81d0886736a40bc8de2883f0a9431343ab9ad236740be8d5482d305a430e433b8c6a3be20e8c00703a10ce6159888a865f18fc82f416f85da0c920a8c30f0c72274a00dcda71c2605d46ef401380b6207c3cf87710496211425c84ab002612f431f863910ae006c41b8ffd1d3a1fd42d887d502a215142cb85310756367a00dc857103e1e7c3b8824b108a12e42558339073614bc2a1801b06e60d0c1ee8e4a803714bc42e881f0ee20ac441787c3043205bc31387e3003615643a4416f8f8608641cd87d505ce0cba00dc85d097212cc19d801b0fc615940b783070ab23764737861f0096404220ac5a90c7e2caa202c5af17590ed623b80d5081d0eae09b87c286ef3b3c30e434785f6048a1a2c88b0a5e1d0c36f83a4865f0cec19c873d0a220f641c7429f84520a7c185828880430cbc010838d07690cbe85d832e867f0e4c20f432f865e1d2c1978e3b00420cf61c683d6865f0ddc0108acd065e0cf419f87a4867b0cbc4308557097212cc2b184ab0a8620ec20a8e84865f125c25c84b30ac60084255832f08ea124424185d7068a0cfc2a18347067a32e21a3c43300123a142ab83ab068e1cea1d5c83f213e1f6a1a3c5f11d4e426441f885108da0e4c20b86bc867f12e4255833f1d3a151219ec5570ab620ac1d587e8865f3dec3c6402186ee03941a384b909560cec19c838f07aa00842a18811104a14bc3d6833d065e11d43c6433d8f5a12e425985631056155c74a8c3d067900865a583471056155c25c833906760e3c2598b4b0ac617d41a3801b00421c6419e809d19890d1e321843d080a11cc23a8497068e10d2220c5b10bd910d600d8021013a1e94661852f0f2110163218493080a121424184b3097a10d417783290616229a21ac6430926121421e8405065a08142208861086a118e1849096888310f425c84ab0a86008432184930036101404e8483096612f42f5905d05d610cc661443d8c86125c1ea83b4886b105441d44338a5e14c43e844158a5e3ad443044058036004c1e2c2b100c90efe241842c876b0ddc0724347897212ac1da834687430aac7b343778026006c1b980688697121c232434788e6150a1a2c01b184d0cfe23890d6867b0cf419f848b091a1192197c5f7090a3a8a16ec4a515cd07360288f5682930eec2028122825732dc1bc8cac82070e2c26d8fde808b00c41a4404188e613e2003c5f90bf60ddc003833909d21ac416e804117c201141f7901706962f1c0958c1d02063d74572410388662e9c0c38c091fd615c461585051849011616e8041000e1ac4275804504660ddc22b82d105ae11740a48c1d1b5a13fc2818c09185610ac1458c6b087a2d640818b3682930b7400386b106ee052461285070a12141460487250c9630aa0a4c2dd00822f8400386b109d6011411984e906ee153c0a48bc7030e19c40e6414985ba001c231856d1841010616e8007008a08cc35884e906ee113c22e824f008230a42058b37202e0fdc1a58bc7065e30742638ae50a0e14242828c090e4a0524615432f800e011412784e90082113c22e840b2026145c35842dd800e0114227845d07122bf4037427d8712404a13cc56d18810896248864483872f0c20c8bd882f7012c0a4c5811faa3dbc2cd412b800e01141c5901300de03541e241058ada304a003c007020a04ac0a48225181905266d6838d02f504ae00382dd02562fc44ad8bfe82570b74082812b029215cc262800706ee113c22e8c13178600dc57d8ba30d0a070c5ee827d080e323c2208b3283870cbc0e186c716ae09e4599432f830e05fc5e18afb17450b76082856d029109f62fc85f5065d05ee01b8e0b16090526003822517e230445d28bc302f6303433f82d515aa00ac0bd8c0d09922e945e1837702920e6c3be8ef30e262c1439a8ba302fa40820bdcba509c62f0c1bb82db05a217dc1c68b951fbe2e8c60981fb12d205ec60c85e317b909367748fc2844b0e0c64e412b86ee1aca082c5fb0bea0efc11280071812) (ReplayFast.packedGroup 6 0x140d3ca2312e6069c5cd8b4f17d5069e0bb8bb304da2d320cec2d7008a00ec2eb80270bba068c00382c904ba113c22e8407033a28ac3218a42833b0b5c168828b000e0b2412e8435034e0fcc5f48bb1033a31220d3c2d705a20a2c5ed8b9f033a300a0d1c00705ae0b2412e82db08c2115c168844f0bea117428190ef1e1a2c0428d81d7051a136c24d8407078e04fc78b81a317fa24641f98c3e8347068c298852f135d068e51f8533136906760bb81dc82fb2f8411c8c2881632f6c11c8c0080e70114013803b000e0b2416b80730bba0972039c03b004e0114039804f0bba113c22e80b109b600e41ac8f33081502c62eb804f0bba05f422e844f080e0b44164832514560b441648325144e115c22e8687085610dc51640738bea00ec2ee802702fa0b44164832508ae113c2fb845d0bae10bc322849100e6101c5138a2d086e28aa039d00900e61de405889ac82fb177409f80350bae152c2ee82d108ae0b5c22e828d085e1c6c052845d08ae10bc16b82d1051a0b24192800702fa06745a48b6d1b1e3444529417d88ba115c21782d705a20a345a98b9b17d609bc0be419d88ba115c217823916c62ec4624826902fb1074529413f800e04fc5ba8b8f04762c9209fcf59047208f4597410b89ae1512058c00701622dc456781a9179d02962818f0c80cf09b45d9404580de009c60e800705920b5c022895b00a630cc052806704b6034403440a580a6001c5c28be3046e3fd459d40678592113c2fb845d014a042459d8e9900ce2fe420483f50aae291a052cff5022101166068007170a2f8c164844f05ae1174022810904b62cec74c823700ce2fe4204837507ea28d2033c007170a0b6c16480390ef2050c61883b315ba075c0d488fa808b30340038b8517c60b2422b82d105ae11745ae842d0222039420d803506ea36545fc8289175635e4134825d186a08e451040278216019c0138045181a2c3c02680e506ea36845fc4045804e042c587845708ba09942858d6f0aa610ba013c02700ce0114072895b0ae215cc61e837b0ef22ffa022c02700ce01144b2877906f23602022c027008a00ec342812308ae11742ef85d9034a10ac0d187110ad63d4c0528bb3182e2f3434483fd1636076c1338f6916c902960528123800e060c0be8b6c814b117422b842b000e068c38987110d0215ac77e8b7d17460d047df8ad5160a2d5c019804d1ce101160528066804f019c01d8027008a2e5c052c123021a02947444123827e048c072413f80a23682022c1a702f213c40ce81c50a2a1c440228f530bf6256c5e189fb027e14140e14045838a054c16d82d10bee2f440fd8044838b0de41bd8bc3177e256c3bc8bd10ada2f3a013c03b034e067419185d9038a13c40bc845708ba01bc086810f0442088c21781db033e073434586811ea2009c0168e0b15d507365b3815f008e35bc5ab41c580ce03941bc837b038a0144037810d1b42048e0918964838b2e8c3278b9e834f0394003837906f62df43278b78833b177c0d240678076019c0ce8bc6834b001c26584c7171d068e810851509da2eca0cec457089e17d42fb8323044905ce0c181751755050e227845d1b05048e22b845d0a4610bc39140678216019c60e81231b5502c6003814301622e220a1c1a503462b82091c20500e617ec2fa84e10a8901ce00382db0592073c0ce81d080cf042c60e8123040a001c002818315ca2fd4003800500e617ec16885f51f12019c25690dd1dba150c813819f073626c44204073800e0b6c23082c9089e17d40a1406782e6159c009803305ae11740398ca100cd05ce026856682870f043cc4123821630842b98c1c8217178c01d40b1834e2b2a02ac55b0aae285a022c55b141900ee0038b93024600ec60c80551872011429a8b450216301c26a837516e61b147a9858b176e02c409f410b80aa30e426d80450a6a048c227845d0072351c1ac404580aa30e401d8c190246115c22e80450bb602c4215810b06ea16bc603410b96d2313416882d70ac62edc149826f12f5011602a8c390076306409180450163176c20c8c4c808b015461c803b1832048c4c58045188e13cc05886d70822042c5db804b02be17dc2ae898e8217115c22e81c5085902c609f8361176e01240e28b68808b004c02a8c39007630640918007172617ec2fc85f509fa1edc4c685e10982312c26184db180e1b345a280450da204fc0e68bb6808b00c47798681008a165c0a040558076306422b85f708ba0de40a18c4700aa313421584190aae2a8202ac123000e2e4c02a817902e5015601d8c1902460de427780071726132c2ea851518961c4c38886811ea61f3c1fe8b4516d22c7c08580b100aa1a440b9c523176d050e01d8c190246050c5db8523002617e42fd803b1832050c5db8f5d0a1204bc1bc851108ae1174626842b083217942d084e5153e301c1fa8b450a6a262a0a1c379000e2e4c26581790096050c6268adf1f923f520a1c04b000e2e4c0bc837909de132c81081610e22099c7a981728077001c5c9803b028630e40bc8594828700ec29a8b450e8a3134091800717260b2422785f505ae117428085e11896098c11e8279180e103c1fc8a450fde32ac26b8c410b02134c28c872b0ca214c40a1427980262d140038b93189608f416b82c904c617ec2fc844f08ba136c260840b07ee))))) (q (q (q (ReplayFast.packedGroup 6 0x244174812f025a09c414c82d91ac236cc6fd845708c21bcc7004461871a22cc1ee44578032368216cc4bb095a151214cc0dd1d8a0ba417682710022007c04884bb095a1514053812f025a316462e8c6702ea0f641ed839b06e60e246318217108101c60088019003e044c048807084eb04c409982eb1e92345416f427184e20196008801900c909c616c82750022006422b82710532072c260846106ea01a2260c2b105da12e214cc4bb095a15140968781086a1dec09b8da284e3115c16c84c10f021e2415888c105320bac10d90a1208a40cc3bf87a70f2a09c43c144c188ae0b6413a84b5095a12fc23a8e9d03963c1417b904508c216c481985cf0562179a22bc6370c86115c16c82750022006423083d500d111863f68821104e20342ab82e504321c2a22bc2751ef6208422b84bb095a09d42a18f7b002212fc3c48461101a3c1429785b110260d6c74344579ef61e2474e84608533125c13a84b5095a12fc22482990fae17b216cc77705b2190c3da42d988ea428425a8019097e007c249904508ae1eec77f809d196a10643da8cc705b2173a24fc4bb095a3a7417b85431e91118613a88210fda0b943e685310f1211d48508977104d10d63d085310ef50fe623790a084eb18f4239801f07f20bec8518275086a428424b8121076e2c645bd905710260bec239863d208a04bc00c801f013a2c6488a8b7b03fa415c40b8827101a0fbc3ef443587f209d4011823487f31d5c1fc89f90f110fe631e8473208a42841fc82b10f11103e1af80e4880f344c7cf43fd852e1fea1fcc4b50022006401184bf020e173c088862d01c50fbe234833e878703e47ff43c188d20e661c99006870f18f4837437587aa125a1b7d11504050d0608985f505f63b12193c5310fed0b6608982d885130b0414442d986160bb476242d7810a242a168c1810f550a6e11482a104bd0a6682485b0852717c4235866084f30d7c1e9426d81860db2132c6370395098e24182558c7a124a11dc2af02210896242863b061e183a0fdc48121462cac0d4870c83bb14ac49e41cb88ea23220ddc1bb03960b7a0e8c4850ad1073613682691b6d0726690826b1a2d071603180610049070e5a38ccb078506a617c87c704b23bd429c8072834f171c58841a58786133c00241a3890601b20cbc2ef0f2500f601e81c904aa42f203bc52100ee0e62009c013032d067600985a082fb004c29b41718026168a0b0c0131789057e00981708287004c5f7414180260b6209fc01315e904a60098a6a820b004c583410380262e82069c01301a502c60098f6a8133004c7ae407380261302012c0130049019e24385c50c2101161518f2c807700e41aa400181ca0004022803b008a00041bc8fc118121de4608810515f615cc5e1403b9f822592014c007005202c45ba4029800e06140bf8b6c804f1d142164001808a009c01d8001005202c4033849b00e62e6c6608b2880e7019c24d8029016213c4039810301ca2bc462f859880e70b5c16880670936001c164825b0ba20a2c01480b100e6026409480e506f22cdc599877912b62512094c4f10bf2113c2fa845d166210241bd896d1dca16c452f84df0a5e2cf204cc26b0ba22d0a039c4f1099618ac11b86c70d061a0479587130532408413583790ba2305c6158c030ef2256c6224067805202c40398b9b169a019c5948d79166a2e7a033c62b046e1a0c79582990ba2019a039c029016201cc5a98099165e174479e8bea82072cbc3638bda813335e459a8bda80e7365c0398b211af22cd45aa40738c5608dc3418f2b053217441358b648053001c5b684f116ea05fc2308457089e11740148b4909362c943638b790ba22e4413580730d1a1a246a68af3204e2e342b68b890ef20012039c17f1e560a6a014c4f102fe001c134804712da2de46bc8b251f6a174420e8b9080030114013800708c2115c227845d034a00045ba8b6d02fe00a409f849b169209a4023896d06de2de41bc80051a9a256c3bc8b8d0ada2e22014c00716ea2db40bf8029169209a404c4029800e2e3c16b82c904ba14442308457089e117424d840b164a0fdc51a83790bd20a446a64001804e01142888073093604fc01485e9052200045d883f7165100a6227845d05ae126c205813f000e0b2412e8511146a3c8c0814001808a13c401380730162069400382d7059209742fa85f70206408451d8a390e261c44340856b028204a401482e70a6200040af8161214e15647eb86928207001c16b82c904ba0b6c227845d12ca0de401c8c09182a3d3c3bc81091822102c0a18b3307660fdc56a81d71f2501ce013804500e6014c2888fbb0bd101ce0138073008902c60c28179173501ce072845708ba10b416882d70512001c164825d15e206140398379182a2e8c5ab832704d210dc510407386f206a2022c0270076115c22e804500e617742eb81a3033a04fc24d842f0e36069c0d480e506ea02c4081817c8353305411c8bdc834f001c5be80e506ea00145bc81038ef2040a0cec027008a01cc01d85dd0bae068c00382d705920974227845d033a136c01c83590816126c0d48103034e0012081c0390206001c16d82c905a2402470581d71591069e22b82d105ae0a2c2278491034d06a622b82d1089e177422e84db00720d64205849b0bae0b5c0d1828b000e0b2412e83870922) (q (ReplayFast.packedGroup 6 0x1e3a0fdc5f1066e0cd437f81c58cae06ee1998335079d06e62f881a9866e0ccc19a883108da40e437f419d833a1e3c125880e833b0f547d4834d1ef6114c5dc878a82fb05ec42687a30ee629dc1769033100505ee198889305de14ac1d2807f206e1e5c3ac8a7720661e120bac839106629dc3fe876713f2203a0b8c2e91ebd02560dc809482db0cd419b866082c30bec24090d8829b0bec66c4133883a10646924131833201f2097c2f7024104b62358297212104a61658ec8821718dc27d41059da241ea081cd25083234a2008c0110389037600881a881a700440fd40bf80220672055c01102f9026e008817080e700440b04065802204a2016c0110205009600880d280470044082401f802201ca00dc011004900660dd814c8023019400f812f059204b400c8181002204cc00d82d100460b0417b82f30f9a0bd43f681371aae0a2c18c4023803e04bc164812d0032060400d82d10136208401187cd05ea12ec085801f025e0b240968181002204cc2ee853104ba37946b08e0904721fb2011c01b05a20064098831e8037007c3c488c10f35006615783af059202ac00885e30fda00442ef810f003e04bc0968019021a006c11e85d9055235146868d6704de1fea00dc2c9003e04bc0968d651b6a05e470140198592007c097812d1992335c0bc8ce28023007c00d8023033e0b24008801904ea0374355802c8037006c16480ab842a09d200dc0ab103609c400d802c81570b2400f80dc8037094411982950592007c0978019025a35a46dc817502da006c2698f5707160e1470a83731be237dc1f9817a805b0b2400f8011025a33946b4817501ba00b42f085db0036385411e83f709a616042cd872b0e5219ac79083271d12348c05580be864f0dcc1c58fc31be10c7e138881a863b11d47d642d1803e0c9c01142c98f6a1f0400f88c10eb507760bb8dd682e738c46e281791ae904c60668172803f007c3c4801f103609c485f875e813b0c54168401f813612b425d801f05d615141768321063a04bc09684351bba1dda00fc1dd0592026c25684bb0436151400c801f07860c7c04e812f02620dba1e1c113086a1eb20eec2c9097612d425684bf13ae0f0c1e281dd0c762c7418f41dd897612d42b283ed1d8a044c0ee8b1287db156c58b43c5897e12b425d84b513ae1f2418f8ec50aca21642ac8b1687871f8432183290786016a164c31b00b612fc25684bb096a0c344eb830f06160b2418b831b078a0fb41fec55919890fb6099812d04e2096c3bf80cd0eb90f1609788050fce1f140aa8c9287870ab413843af802200641e24285a0023ee2071c4df01c63b7c25b4281850a0a0416f43ab871a2b1a1a3c04d20190d062368393088d0cb6297839885470bec7be411982321c520b8c2a302e10c9e04d849e8377001c0dd41d38416074a192c2a907850b6e175910082830b340a041a78c6e069a03bc3af00ed0b6626e8e38856f0e0c37c41df856e077a0b8c31102e1074e1738dfe82830b6c0a041638b4e34fa047c2fb02c615040478bfb2032074a100c30f0c72080213ac09b04220b64102849f0f1209d43bf431f826204cc2fb830f05bd09d609784f704ea17dc88a42d9840a008c3e642c9897612d41878f748307089c87a4175825e0b640ba8db902f238120bac1750306375a04dc09b0592206a04dc2c9063e0d04186809b097612d418785650fc2016c42c831b0422156464b4275861a086c13a431f85921e6a18cc3fd0fd90bd63da82130f990b46242860c85930bd413841dd8efe15643d341cd855225ba0e4c5770c3905ce099812d02470bc412d40fd8c6e0802048c54d08de411a038c481068d008e04882ad065a008c03882c1012204cc09682ad04ba0c3409785dd03020b4410587ae804701c41858091058204cc09682ad04ba096c0118123025e03f42e8832c81fb03f40b981c91a3505ce13781cd1b5103f66f481cd1a41008e00c8023021203f2091c07101220c2c3d982c1025e04cc09682ad04ba1cbc0c040dd825e04b46b483ed1bd5024613887d3059201c4186830f012207743fc409184e201c418687e1059203740aa820700e204bc6dc83190121037616481230f6102461648173012201c4186830f05fa12ec25a856501b90b260488071061a0c2c097812d0f961fac3ee87b3040e04dc6b48d65063217740c040dd897612b42fe8545059203741938e0681bb089c06e42c985a2156470885dd1c1d03762f880dc824705cc091807082e701c4186830b061e05cc3fc87d9100a07763f387c5025e04b41038155026e35120b9c071061a05cc3f284f9061a1d720b9d10b0be601c418582fd04e205cc3ff8b870fa505ce13887f08247089c2f882fd01bb446c8854091812209c4038830d06160c3c3e988590ffe1f843f88853044e0b94259409184e2164c31f8b2b0f3501c603882c90656048c048827100e2178c06e87c0824701c4164832481bb04bc09680dd17962dc40bc8b9681bb04bc096812302e62e12048c07105920ab41924071826204cc03882ef05be11440ee80dc80e301c417483ab012201c418f905680e304c4099807105bd006e097812d00350eae138876c81230c9417680910ef50b46097812d05a10246192809105da14c43d042d9825e04b41d5428b8bae0a2a14cccef1a1208e466a409181ba3b141768011003e) (ReplayFast.packedGroup 6 0x2e0a251c44b1ded127e8418d3e84a3179412885ea88fb001c79344618b7e174419b43e987d210ba0e2c2a30a7e14e40e28461003d0cde19b82a288c30fa42c843f181ee0fc2045c0870115115e07b80530859111e5428a7f121e28a21d1c73b0e861b7c1c990c5074510d6029843087e303cc00d43ed810e073a1e7c0f3018604421e6c0b105bd0f1631f880a81a71714069843081c7038c0eb412f810e01f4226812e87370e6c02a8149075e13e45bd82b105de12e21d7c0550c7e05221cdc14900aa0bbc20a90b1031a0e6c382407780ee445a1cdc01700160382038c48100e10526499839b00aa2a4445b909b15123b7c03f90db05f611cc31e8ff304ca16948518a95027614ac7f181491efe17cc54084690aae0e641f88ca88737015476f80871d3a2a4485888b7018618f412cc0110e1d04ee52d849682730f14151408b8116006a055c139027605b2038c259062a0bec08985f520e618c40558b2b2146167c2d282dd00e6050c33480b30462007403840ab85f618c4595847d0156167c1cd42598c62096406e87c7073701cc2e1862886a716f403940c987ce03220d7c0850a6606ba1a8c55b1f2d0cde29f8539003d0cae2ad906c837314342e7405583720154102832b1182015410c8982837301540dc821713c106e61958a9100aa08441dd8a1280ab01544a9805506a20cdc4f1832b06a642d41768ac1154a06e450a433786560d441a982eb037201544a9805506560d441a9839b15820cdc50a439b85d61c1a1a9c05515250cde74e8337155d0d4602a8abc85b712a439841e58bce024c2f64055875e0cac0f2805506a211c418682b10c86282485082db13a60b844aa8a1f12090d461d781e500aa0c3419582b10c860b6c4e98905012e0e6c2a4903b128d01561d781e500aa11c432190a106a501561d7832b03ca0d4405085690c8601521a8c30f216a24444a38a0905d60d420f2c32b075e0f3454a81e5126642fc74e8a2d13920b9450f41e5926642fc51682e503ca2a021e6c26512650f162c983fa875f254454883af0656054455f82b10c4e3e444f043c385ee15fa1ddc2b10c4d0ebe548895114260cac1d789e10316054454e8abe875f284c1958e9d155a05444ed8abe8753023477843a19d9e243a1b5c21b074105b61b5816c837b249c48d829711e106ce0d981bd05bd0e6e4a3808512090e16066811086df032c045853a86570cac46c416d82da128a1b5c16d0c990d463098904866b156c1a8432b91ae22dc19a836b10e60cac74e853111190dae4658335116e235c29788730657190c18682ed206e41348548eb920be0cac03f80b7055a220444688ab040a0f24450433591ae22dc44b8873216a236c108855906a226ec465818b06690d4e050856900ab0154662413d88d6165c09e43518a5e0844385857b056a0acc759434d85ce2f2219cc52f08da0e9c36d86df1d4e1d0c19c907a8677156c7c74337a2321bac6a043359d3a2232199c30f0c721d8a198d0e700350b26187833a8193032478141fb84360ab47b341cb8c86417a0e2c5c90b7e007a0bec53f06d505b60b6879d066e0cd40e58843038a21542f8846b03f6212c21b882d0ede1af439d82c910b605f448788010fe60aa411482f3019a2314088901b01e2021c00842c982da1e743b78151103907ee0b6876f02da072c42181c510aa11ac3ce8331066a0ccc42d82c90db61cec48787f31ffa231441a807f03f50cce0b68201103907160b6805b0c62071442d432781ea02320e5c16d0f3a072c3b74319883a3912069c63100ce428c28382fb0c62019c055851f01a509d617d831906a609d4038431f81ee3b7c046c089011a006a18cc0431af24254151427587760a8a0e5c24b103906a631f805a82eb191402d416d82ea05b40e581c5109e194c42684450a9e06a419b8333066a0a4c13a4175835205d417ac43701c90b2619b83350be61af20e5c1a902da20640ba8437101106a60d481c510520fe440a41a9838a072c0d487a904df121482441a9838a212432988470be218ec242849308e206a20e5c1c5039642d442441cb8c86092c0e587748377190c868416d8376120c0b68475092205d41eb416d890606ec1378331066e0cd40b682f5101e20a45a588230be20b2217ac16d04021ea20b6c483037605b2168c4730c82124a0b6c16d04df119c137849282db155c2f98333066a05b413ac6e7079909be13786410f1509be13787a28377120c238849306660cd432183cf0cae1d4484c86371051067685c863314b50096012801b06a210220bec5f3066e0cd48298b6a82eb05d40ce8b4b105206742398175169617f43208375092620f424181bb0dce1bbc36e867d02f905d60ce863d02e905ee2ab905a82eb05ec0ce84730bfa0ccc19a849707aa0f3c377867d208a05d20bdc5f3033a11cc1998335079e1b9c37786dd02da19f423482750c8241140bd42758ec2205484d878a83730c34504419d84ea06e41ea8f7b04ea06e4145848507360cdc19a876110520c2483d874d0526067440a41fb8a5e0ea20dcc337066a0b44407876703f606ec0dc82930dcd0b462f88331066e0cd423682c98d7a1b6c845428b88e23c1a13ac275090a217c0e2d099038a1d4213ac33506660f3c32b875104ea208c31d909910bd09d624984750f4509c62a7866e83f7092c0fd826f88da))) (q (ReplayFast.packedGroup 6 0x12aa2c0c24b0142054450e8ab50b022aea2c1c579213602842a68b4b140e2a3c54385818ad2156c1f0846907260cac58a90228a9b02845418a0315160f641c983e108d215341954579952e099454d4561852e060a291c5230009154e17b808b1d850c3e1878639209d15365849022895311ec5ef44a78bd617b42738064823b3e9481f811c83670bdc08981bf0366053c08d84a9094d081e17182068a8f03c46b845298a520192258c441096216c2033c5c50976019a0e7c1cf04f106ce00381b289a7112426941058aae04122a2c55b122914f684e890e8a7314cc042851c857f3bc40448010846302dc7ce41438462050a103c18b040e0afa28fc3b30811145e75a8938857f089c15f40c781e2031a0a5c1370295141e15482a706220a8400d44779a3e106c6f944599a76106c732442794fa438c4c443858aa6273a14dcffd118a43cc00e80cd055e0a6c1e38ae2845708ac0084335866a407a068c41301a10a6e06682f3022608a4188809b0535034615780cd0a763ff4879801d01a2041c1c243c7855e08b42e2866f0ac2157c039845d21ca17a20fecfe503f90d46111908c84af095c2db4341950e2dac527430186120c044584339a0023c342868430866307a40b28330866b001c12e409b9fba026a0dcc1b90bd50cbe20181fd03f23b54769850702810c5e0cc8396834b16340d243138a620b9c19a40959d76113c066811305560ba41858229087a06cc7f04075928201d404a428984160d420d2c305024d009623b802482db3e940b6414b800a052c0d241ab85120b942f881aa85670c4c2e382a9054303c429e42898d3e0d42137c285085d09566d183231ae5003e007800b020d08d611a8255030a05dc6ea42559b3205fc6a842359c5e35cc0bc8dc2845f227c5fb85b083230b0c14440c7845e031c83e418f855a0bbc2ce85a90a8905b6267814b078d05662ad8a77215e3e5a0abc2a101a102b6107855b072614bc23685f1060a41b444e86e70dde0ad40c781910dba3ab4330867d0cb20e9c8498f79024e078401584d10b0602b40ab815902d9073e75b8a7681c30c4c31740d1845243aa053c0c501a2006a04fc2b30a9a038443780e1013e073c16888770a5e0c2484b80a70671073e070809f040221e2070c09f01bf120c0dd409f813e037c02a80e110de0bb4321905f038222a2070c0df119e42d443740df81be027c02a8eb501c209bc43c40e1a06e0bb485a807f11c211b4297864320be22c41d3893f14ed037e04f80e10c86073c43b852f01be3ae47e38866839f027c070903700fe0ce432182ed20be015445781c18aae21b2070c09f00aa038443c887110ee121488683e110d207041a083010cfa049a0e0c0ed10d1038681b90b500fe238446a85f108da14bc2ca40df8a92025c2c08c6c813f037c437818d209a436c465864100820bbc2d480e1065e08d47c18b7b1d7222a404f889501da084463940df831a224c29586410082194c17785a110f216a406f851f1d7221c412a85690aae07047f782cd10e6166c03f9107039d070622c84730c820374449853905de0cbc02085a90ca621e42fa82050382218c18b88930a561904177870f084e125a18bc3170c1643fc2c444278a2e0ca42f582fd0b66143430f875107121c842bc842702fe06146a94427884e0fd470e451f85de0cbc08085a10082167c32988791126137c16e8547012e16042e7851f0aae314c637841d10e51686020904d21b616a4586459b87c211a42f983988b330b9c43242d189060b422cac3e1073115ee79f909e8a9b1534159425588e609522a6c8b50a9a3ad445e454d84ca21aa19ac55902d10ace46688b905660bac02d82b911ba14bc19a8899043607ec31c90611146237c2a688ac857306a445c42b391722334447853300b6021410b859511be155c84b857b05720acc38e45958c6a1b0446e4591840201522c7c52b1125102e237840a8b1b19f41a0458b858a06645f94585977a080a070c63d01c1160604288648aff18dc49645778b8a042a2b5c94b0a6224022b3cfa10a391596174905e8a8b151421942d385d6419a12fc2d3058a097a2b1c2ef065d147610a851c8aa742ac4dc454d85ca152a17dc215026e3582070c2fb09023b7c86d90b120a203822a5c3030d5d15161658c0e898302c426041af842e06ba1a0c5f106810066271801888fb094c23e438585560e1218fc0f3063d05c6185817086670ba4199424d86f609322a0c185198114fe318806681c3415400e80e08a6f085c4e245359f6e281a22ec22d0b5a007a1a5c45d069514b601c835a879b07c41e64523847233aa1a5c5f70695148622584490859146e0bf8dae8a33065403e4515807200d4204450f809e014c745450b8b9201ac28d41dd80722f5a0b9c17303ba05fc0c28d548a130014284818502ee374a284ce2b02f236fa0eec1dd1b3913ee2248455078d13de2528fb288bf117c22e44b18962146a279c1931f6201a401b8f2489bb37f426e8e7f0ae23a1226ec56f0ae63a02220c5850881134e22584a31e1210aa0eac1d509c6073a07dc16501f63ffa22ec45d0b1e0b7a260c01b011601f2097c195025d12fe5288a4f0686293225dc42f085603dc36a44b58072320a17cc11520d505f617c85a502f912ce07b80f301163b7a230c4810b92118406e44ad9f7a3f04192449f893e) (q (ReplayFast.packedGroup 6 0x367c39d87430ba219cc34c80091fce10747ed8ab281030b9421e8205054a0c34125899913461efc235890f0a620c2439d874302d219cc75386990aaa154430d85b30b6a0a9c15083a9132602040758fda81c3107c12589e70a7a2772047c065049601d4176841f193205442b18ac3156e0c24047847f1de2022474d80c3002210dc551408f93ca268409b8ab10a924164042853918b200143498ea70c3610644d58d8680e7382c640406581c6272c04785fd00ea05d402d853101c229540b680e90e76243c7a58a8b0b26033c7d5840d08a60f94267834f00e63ce42ec806503360ec4291416da19e272a070c08f0bfa05d407189cb00ea0aa415985c7054e1b04541808d01c2165c3658a8a81c317f40ba89cb1f1e153c070845508a60acc15485c7054e1b04541808d08fe085c2988223130a05b417d8137029635941d88bb92195038e047807505ca17f40ba80e31eca295444581398e7603a63398a7681c70bdc2f882a90566171c153808b09522a2c235890f0e763e1c1c98f64811f2a5c071808f13960c2424085f50c2e104c08982170912425c0bd852b072242c484d82a308ca3d1c136408f8612023c4038a8281c701d404aca9700e22a6203bc0850a6611a41d383990dc60af434d81ae80eb01dc03a90bf012a04e4176824b216a27c44fb83e101d227d4504830b13d603b42dc8fdb01c621b209cc075217e01dc04a89ec81d301dc03a90bf012a426c4f883e11dbe01fc13289f70be618f4851813b0a560f044f7409580ea099404a86430ad202841fe8075012a230410282ed14120c2c81b807f04960a2413290bf00ee291c51283e101da29dc0d2867514821a5474e86e5136d02560748095051201d403b90bf135a184c1048a2881d301d485f8077004618547828087002e00445158437144d025603a8265217e01dc519407580ee01d44f980d914223aec2338ffd141e231403f89c31432280c0a88a1b0a5e02544fe8b6b0e9a1b7475683a507e617fa03ac07700ea04e407441958e9a0b9c2988d0a827305440ca84151ffa231403f819d0272276c2ac886d14c104e65378a770cf2197c09c419d94da444c56141959446444c52541279e7e180a074c07700ea28bc1798ffd023e03a452a8a83151603b40934139842202a2093c3e1034901d603b80750ac605440938095812a055a093c24b1496290c524846b13b60c4c093407580ee28bc03a8ebb08ce3ff454c833f150501d617980cd055208a47f08113134a23147fe8074824f449c4d940e9952e270c51740af8a6214bc4ec40ab819e1cfc15480c7064e044203bc0ab015e01da071c6750cee0a4c32a83cb084502be057821d118102be81b80871d3a4134061864304b101de05780ab00ee0b941328a07041228042978976815f02ac03b80e305da092c81b904d216a01fc05b88c10376190c10281d120660284057830507fa03a44ef815914d103a62cb846b01d227042ad8a77039e19d41138ead0de21a9c17283e10b2e11ac149813d07f6090c122839d052e2102074c18b21bd038e055807704ca038c10f895d0b01038e74e8f050466038c05cc0b9151d038e2fe89db1a823b3c22340b988d60f8430a807f1d3a17c41968a86815f413406190371d3a021c12c40ab80ee0b9411981271406092c0a88a111436243c39d8ea716d63b344fe85b3087a038c10e40818a620b9404083e1035e3f9c15d80ab01d202e405740e3887a081418582b10542092c1768e9d06de283c4b5873d0a26144450580110bd206540438f0b01c614ea093c077024e092c782819c824f01dc1728139033a054415881c1121e1cec3398ea714ee049c6a08a6e824f0c2c21e8205024d07062bc8ab8824f0c142f8873b0e8e19cc753869d024e039c0ef86bf031635044f3419d8676272a09cc07705ca04e40a88e9d0382243c39d867314ee0674537867b14c1067674e819c83832ae433d8aa8833b10f4102830b0562054418282e50b2e11ac487873b0e8219cc753869d0d52049c07381df033a02dc76d8245083a3b3455989a3030a1cf20cec2b1022104e674e854c80ef04e4176819d073e01dc29a81c10513067409c839f00ee14d474e82ed078a40cc050855d0c2e15a4183886d137e3e2c14483d50d46297c3708278878b04e4321807782720e7c74e819d00ee286486a89e480ef11fc74d80c31de2092c30b84130c7e17d40898b2b214601dc2c3836c873f04e4176819d073e0f141f781c18c8640cc0e089fe87df067409c83c504960bb42c190330b1a157443683ef14c516368898a668b0704e4321839f8272092c0ce85f303522ac450c8ab708d21564108830907c21874831874d0ea2198432f839f015115e686a89dc8273067409c82099d3a257410f8617014215a410444ab92ba280c55289ca8273067409c84ab140a2a1410885791e0a1b2c2a4821f187627342998c948af32a141f78a8c89573b7c85880c30c7a428c88f90d10e1e07440508011010e2574104c557192d04e62f98a971506280c184909b216235041088a8b016e1d343a9906907c211a437886bb0a560e7409c419d895606741768e9d02a215e44f48a1d060a08242c1903302b229c22c1c643158515e60d485358c82296c7bd419d8af212ac0ce8e9d0a6a281c10f8581814215a4617419d833a3bec02d44ab8b0616042c183c5878a) (ReplayFast.packedGroup 6 0x8c038805902e9017e1f8801b002210c41b38ff680b3019425990b11dbe10c40d880c30116016402f4071803a0e6c011806503260f0c17b8071090e0c54337845f097610bc06083f100ee04ba032c3c305ee173407c85070946021c0904023803a0e6c03284610b8a3a740ba801788ea3eb40118015002e00441eb4065814200741cd83c305ee04bc1f884310362128c74c805300c901de0c982f7003a0e6c08983150cde3cec7b6807b0abe3f440fa855303aa0c942a1847f0695016607b80590861019606580c30981017e240817d002e0d9c02f80dd00ee04a403281c480ef12040c9817d0bea0bdc0898ed51e1e0cdc0a181ef21f501d6770809480cb167c3048bb5003d007603a801d007a0dac068403d80ca007485f803d00ea0a6c0ba4065807a00741578075217e03340898d5d118a3aec06b8449089a113c0ba8193062a057c5e0813f1e72071c294403d9386007603a8065216e0074032803d1d3a00fc1328057946626b47c88a30807f18f409d403d803a019451482651d6a28ca00ec06500ea42dc032826500ae0074868849708a600f474e8a5b007e11d4067851f0d9500f6032847500ae01d401e858b00ee047c36582c121e6088c892407780ca015c00e803d00ee0994047407780ea3b7c8518883029a43cc16e822303f900f600e806501c61c3a00ec06504ca015c31e801d1d3a026408f82e10d9601fc23a80cf0172164c2ef8111009e02341f38409015e00f41d980050192039c2ee85d1015601dc11385b916d6049c139874f088608dc072865508460de468340b99f9e103422983b3092102be52c89cf042e29dc33c865f01510266032826500ae18f400e8e9d007f00fc055807716d60c0c3a68ead121e44244e340779f2226e201fca5915362a3c09c890e803b015c032847500ea00742ef80770b16088c04c80cf023e1b2c20682c121e600fc7bf908c8133019413280570c7a01dc047401d80ca18f402b841300ee02e400e80e9013202bc39d8ea716d6293421b8a50803b033c36590f3003903a603280b900ee18f413280e8803b1cfc088801d020d03a653e8a9b151e273c54382e5068602141a240b980ca11d403a80770b1618f402b826501d2023e070808f01723b3c05740e9823e1b2c03182c121e63dfc1a840b9870a1b041a0408f94ae059489489cc80ef023c032861500fe3c1431e805704ca01dc05582e5015e1cec7538b6b068212fc1a240afa222111a055ca570ac2261a04cca7b086e2a32047c0e300c9020675a8a8480ef3c1405c8a9a80af019423a808f21a2125c2298057019e02ac78286cb081243cc6d0405780ca023c03a80571d3a322c1ba80ea80af01940478497055201d4188826508ea1c3c071858b013204741118057206a0b0c111814b05ca020405785b3051a039c20b8076815f052c057808080af0aa418890f300ae3b4c1d58440813301d4188888304460582047c07500ca023c04c86cb0552033c08880e7015611d4782858b0622088c02b854f0eca187204cc07501323a7464580e901d7088c70582a901d60542074c06501323a74047863d05160f540748089206a3af4170852b12ee05a64e6821708c50266032863d04ca11d403a809902d2162c1118eaf05520c4407581f903fe3b547698b7f0b6217a41438111019601a20b4c09907ae019415480750826008c15385d706d20134095c12b01c9026604780650c7a0aa403a831108ea038c04c873f206a0b0c08e822302120a342d980af82963b34057874c829715244e6898702ca0bea03bc0771fb619d4057cead088e243c84f89c680ef2734546807715090266032847500ea0aa4071858b0c7a023c18882650826044c00e90f31eda0474111805703f20cbc2a78ed50a4a3b4c04c836d0b6217ec232848b0a9202bc0a580cb06b60e3c288819505ca05a40e4846d0a6d06564e68217039102be0b280af06ee243a0b2c9cd0a662a120a5c299000a08f411b8e3281c7008c30a8087002e0042047c2a900ca099403a808f02ca1cfc81a80cb01860b0c1628a750036038c1cb8e0b07aa273c0a5898882cb019404782a900ea038c04480e90446054402680ea82a3322c03440eb862205943368a7481d30a2c00884530186151a071c065011e18f413280e181022a6a047c63d055201d4188826508260bdc01186151d3a0f0c043801702ca29d415380111c1604a42eb836907ae13cc2a7820501c20b9404740e182562a9a047c70b150d02064e786c1150d0196032807500b602045118a2f04960eec0a8863f148626cc5258a4908d606545b5408180ca01d402d8311055202040b7824b0776054431f8205148626cc5258a4908d614c417386050e761d0c753865f1d9a16cc15382a1075228f404280a8810328bc032c08100ea0194176830d0496023c64c80e1056205440b7820501d203ac23f8ef11d3601fc05b80e302da05ee29883c882db299448785310acd038e172897d1332038c4d140eb840a17f42a4905901d604dc8258255052e2982075c97d134615ec4c940e985ca26f44ee89e701c7165c235812681c3019403a8081061a05444d389a114da1584561408f80ea0eec032408180ea0194176824b083e10f48198c99040a023c0a880e1010204dc071847f1de2022474d80c300220f6c00240e3826e412c2fe8c0b0a922aa409b8597121e)))) (q (q (ReplayFast.packedGroup 6 0xc344718fe9001501c64858907112614ac46089a7040a0c3483488f880cb4284483405980ca01644854065920e0dd447f84710aae42643a88657208a09e448240599c76241a005c05904360c343218a0913a63dec331806503d607a4038800b08e20dd48228493017e032403a850d1ec5032616d80c919a206e205fc453058a0b0c53a816700ea432c1db80c7072e009203ac2c5072a02fc25884e509b213ec2f58119201e0442005c1e90a920cf40058cbd1c6e06146d140719ef6190c0f240658436198c1868a09058a0b0c7bd864300b201942388375208a124c0f2845300e23abc10140719daa3b4c5bf85b10bd63d0c28a8a7500d10196321833d02e5016610d830d088a18ec81490b503d601d485082b100d611c43318549046a002e484852f1201001e068821b00b606a406b809b111e001c0058639049601c439d8ea713ce0c2402c400b8436026c48340078352034410d80d70136223c005800700ca3ff4483406580b6416406d806501c6241a061c63901d5026e0058007043603a404d80c312ae14c4173805b125218e42a589588187030c46e809f114622b42988ef100fe0362061c2050496007402a80c3019629245368137052e31541e780d920b2034c1d440d9852e04dc10283c904aa02dc2a483bd1d35032e12580c3003a015429880cb01b21d0c39090e301ca0f3c15f811a819704dc0b683c904620372061c07f010a3bc429d8ab1147a2aa453080b70259026e074805b0016001c10d820501f6026c125801d0186015482c8549023e01fc042853b147a032c09b8c85000a015c705411f8a92416408f8a49026e31647de89ab0009047e06e813702371b0451e40dda096037204dc32111ba027c45185311de2181c03f851d0c721a4c34c88df0ce63a9c3a183090c36243c2d988d301363ddc19840fb81f6041e31c805a81f7255c29882e701d725dc4ac40c3803a11fc02a8e9b018603ec1d440e98016001c07480eb0a62255a075c05b0c72036c0328929040a43a44ac40e980b6002c003821b022618e403280e311ba3e4446f40e39ffa3aec25e801d20b2152422584490bba174402a826f046903862eb8b3881b329241a68a4281af03440d4805b01ae18e44d140d79342086c7c88962813743241474065861a0ba4114809b04b9001e003800b8646016a003c0070436198a003c0d7001604d410d8205000e01fc5d784a509ce019443a8097120e255c29882e7035a400c34c8ba90e86306c4a74065968e04d406c806513ba223c7fe905907b23a1a032c07f061a038446e80cd02ae3ff412f90591d1e43cc0d68fe50d2a0192070c0d905ce412c06e8ffd0a6206b434c87430c0a11ac46940dd85ce416455481ad08d621f2003c0d700160ba410d830d000e03744628ef1013d03765a38135040a21d448389570a620b9c82587ad129240c40e18ec7062e139c1da894f08d618143a18699066a08ac1ed400785d2086c5a38007026a0c3410281e7158a11f416f811b049221d448389570a620b9c825894921da253c23586050e7619cc11d830f01ce3f6c4ac40d78866002e10d818f05d21da416a811b0436230c00584e30a56001c7ec88f301b616ac18682db0192050410181711fc9034e0268c7e81a3244c7ad89a911320dbc00b801d118a03345098087810e0fc411d40c9894a12ba060c2d7129902e674e8874816b0e2c01c8358815f0dec77586c28157247c49480af088a153c31d848501561ba4836892308e212541ea892104f21642057c92b0e9e4262055c91f1252194c49585570c8211cc33b86e90e9e0c2430f8fdb07a64114210892681332a5c45d8937012b11d475d803e811f120c14540898bf217ec00f408191c60214476407b871a1d2a03bc63700ea0c54814407586a6430a02cd07b13cd015e1c18fbc807f00741cd8017004600fc02c80750906099414584ad00ae01dc4e389cd07420e1203bc023003a0e6c02c807509060a2c2568265002e00fc02b80771f222a3c48782170a621d0c390842680ef0b8c54d816914ae17cc18482172132089c3a687510c8e197c0d080a880b3033c69f83e3023e1b2c86982c30112016408680b5004a175421a4075802e008c01f8a97151611ac4e5801d07362a5c1738175042e14c419d8eb104e2280a01fc01d073600fc85881631dbe01ec4e580770186022454c8011042e09d41ed8a79061204141bd8ca48047008c00b826500ea038418480811d6a271429b81e2804701d400b89cb15062a5c01190e1209501d600e839b002e17f4240807b04c62a6403a84aa80f714fc0698631063e220a03bd0b101863b7c0a6804d011901c64d989e5121e2772032c71f0b09017e4e58a971506184c501405988f6033c1f186cb0a2a127c1e7811101ee0232011c9cb1ee228ba00bc01d0736005c06f805b003a0e6c00b83bb039a0ac41e7836f05ee044c02c831b0366008c000805f1dde112c224845701620f3416f81d70856162459385e880bf0f3c0898087036a07c402f4023803a0e6c00b83bb05620f3c011801080b3005c00e839b05620f3c1b78e9d05ee05bc166806507ba0164043808b009a017c2eb80530255019615883cf06de0044032808720ea376a032c2f7079e05bc00882cd07d901668388dda804702840974017803a0e6c74e8017003a0e6c01185c508c205d2011c01d0736) (q (ReplayFast.packedGroup 6 0x17c48e80491252089c003891305fe00b4479405f86660116022891d000e244c43a802909f20402022c05f12b2001c48980eb12ae0ab46a08ea7008a0b04165800b025a026a02fc87512b217cc0248929000e244c0148ea10016247410388f2800f030c02f80068187001c172812d03f62472003c1db000e0c340cb895680bf017c29880c300b501260d480488203002c0c5820b12ae14c418281aa8093012443a409b8a621a4c39d81d31dda1802024c029001623cc024809b04390126014800b11e608541858101123a04dc0244059827a05040a18059028a14c40cf859912ed04f60a18059027a21da0a0c14300b2002c3218140828706a40a188dd111e14c417389770289012633180488283052c0a0813f1d7215a405085571989052e30b81458282051471d809e828b050408388b8828702e404f4141917a237c02c8878827f027c74e886a827b0ae431e8497013e0f54037402b899200ac066413b842e2222093c459083a10646974103883a106463a4095843221ec0788103012a049a090c12119462cd4657412191a209fc6534103927603c6081802901e1007600e839a8207049c01fc03f012a0462077c4110df902de07780d280930014081838d07060e246af8d5b1ab22e2c664804908360dc4686404982060e346af83891ab20e0c6ad84ef171633241b88d0d01a6012405b41038206356c4688d590072382c63e41039fee001415b8d630a02357c59a8d590ef215b46b040b79e8a02da065c1030836032a020c121008104e623a801d208a0e6a09ac2e9055612e2096c2e70015047e1759032823710c41c18078822b19043874105856202b2072c117022a004206cc483092e124c1c18364815b046c08280ad125e00f428b40ad823604140728149015a2d2c0968938815b24bc15782a9052a026408f85f108da0fe431b80ad126202741c9854f01b104ce2418da106fe03442164125807204941aa412f9cc62344726412588de0d5a086cd8511a235ea013c48301a2009c03c4087889a021a082c0e508e2046c0868133208a023c2f18eaf011e11c409388e904f631e40928105025d04ce072847102360524096812fa14224e2096c55710da0aa448f4127843223a2090c41b0832350a08fc917123e060c49c411b812a039207ec2190422259a072c2b1055e00fc49a40d386e610fa066c373069103261b98438816f0dcc1b040b586fa0392045c0c9016d022602f893480cf136c05a40138112004a02ec149031a015201ec0670afe15dc31b803d0b8a42b4822874b0166128c02e8f1d0bca0e1c1174067807a0804033807b807e22e2033c201126900f603380eb040201ec49a803d173101ee0338201126a033445c4067890e171431b81a701a6094403d80fd091e022c03384d281fb171431b80d304a201ec83283d681a718dc83280fd05820b2c069825b055e027a069c0fd05820b2c2bb86370b8a046c81780d30bd5046e31b824f0bca01ec79b41138b7e0fa2080cea110e903b620d84191a41010673c8d33086210740a4804100a9035e68e841d1be902de698841d1cd502ce24180d680e3155c2a2405980b2155c04f8f7b07aa039403890ab0ea2195c13c80df073501660388267216a0c0404f8e9d112211d4176904d022602dc2fa88930c82010452d908701660e6c080821701da056468f8c77113607b402c40b7a16a2384442809f1d3a42d4448903700e201fc82680b70426046c0bd88a48237027c74e82ed0c860ab425c4071a16a046c03888b08237046c2ab82ed0c86417c18482171f22418c2c788ae8237027c74e8071110d04660668b9901d600f207dc4991f5903d622d83eb0a32006a078c2170432258a075c0eb1172105443a40eb938624d402f82ab01d6231c86a895881d7001c7b3891281d33e5400340d987c24092045c44b2055021e22a849280bf241c022c02910e900b610782e50be2062c09b86b88053017c479805f05d60ac418786270432011402f82b10c4e244c175830f12b20c1c10c802d061635043a687510d4e1a843908029020a244c2ac821902fe0782014c21912262474043851301ca14442ac8a9d03c2062415a82bb02a605e40148241047e164c05b85e9022203c414190f10021021e2ac82190af900b6016805f06d6016c31c808704320112043c05f11e5011648989290d5a2562016c02d01ea014414f402d80be016c016863912b100b602f836b1226350402f836b0ea21a84199802d11e6244c10688f3125225640aa855903c100b602d805f06661d4435082ab05d60c2c4c08205000e25642ac802d008a054c0f0402d84523a7c2e585c10ba200b40448013028a1c0a02fc36f002e007406688c5010e0e6a01ec8b902ea00f449a847f0892112c01f80d91976033422b808b078e017a01eca91126a00f445c40e38a6615aa06ec7652131036e06d87271329036e298852f12bd0366462803e81af1ad42494085810a002a057c3f5015d034e03d8fde81a3112c72b40cb8266389a064c419083634f2056c90d11d21e1c056892e817f11346c9407989463eb203ac2810d2d01c617681ca80cb0d7c4a1405980f20b7a005c9070016190c47e400b91fa219448380591202002c32988eb121223ec2f8846d0a5e01942378903074604f2005c05912022194483890b061201c4484852f11820ac4102906911f2) (ReplayFast.packedGroup 6 0x239c11c826b19fe174c6804075820a01cc03c8063006600dc01a84ad00620294023817d07ea024c49881410165015e0828035006605f401b88e911ca0ba412d82cb032d011e288817d19e235dc05a8dc7046e1b640bb80ab11ca09ac13085d31c8900c601a8063006e01cc2098019021e2cd42a08d76803338fc0868cf9046e0fd405e86650dee10ea001c073082601a41c1838d0006042400c8e3f19f20fd401780c90dee3bcc33280cd09aa01ec6c28f0b046602f200cc413020a01cc084802b07e203e4079816d00d203940188cf101a61bdc340862b1aee00640bf81871b8e37b41428f0d17a607a422d84a5175e04c200cc41301a61bd43968bf102da015c2158e4509da041c24e84c3008e13142dd9031029e390413580b105e2092416a80191b8e01d40f980f480af034c37e86b7201e371c27881070986053c119829c8063104c0828073021200ac07c8069099202bc06986fb0e2e2ddc66e8f0d211213ac67e81070ada061c0c28cfb19c22b6c667402b9c2e388c0578ce8800701cc034838d0706041420981110062406403d80570006385c7118e2507e610ec37b8ef3005631847b68c9a80af015c034407b808e38fc2688e68808f13242638e428007104c0018dcd1b9e371c1f980d30dee3bcc0158c5b1eda3232001c07b1c7e34c4734804704d20fcc06980b70dee000c77980cc80f713c40bf8106806301a406c838308620e34082841300f600c47118d3101d2015c6e640e982ee011c13480ef0e66056c27a81db0c42399a018c0d9070610c4039810500ae03a470b8dbd006205e4278824d0ba23892074c4cb0862104c0c285d1020e034c27886f71b8e373c340816a80f70e0c1c68105082636146b68d0f022e352c02bc057067101e60b6816902f60f8c2878515037603a4034407382da01cc0bd850f1b4101ce01c807309d209f407d407380f200e403d807300f60e24002407b80f2041403d812f07123882097c079020a00e47058c9a80f7019c03c803900f604bc7058cae825f01ec033816d00f204140308389034e04cc06881dd021203e414282611cd233e40978dcc80f7019c0b680790072041420984cb030a06dc5c081d902220e2406980d10df60a1438b807b026d06de0c2816d00f200e408481c1089603440ab83891b4212b4705805118ea3234134814112e904de6e68cdd1a9618ac78f80d2825f08dc0bb84a0820f041c0694117836e03be07780d280f300e4029837f00d1010e2eb8430802b010c03c8e48801b003400a8068821f043c4688b3519f1043e67a827f19e103fe13f8e5480f3234472f404384fe2cd471e402d8296045c75f40138322004c06880ff021e0424016812f0322004c0bd804301fe0424016814d0296056427b8f0d16de01e42e8810f02ea06c409b8095126211e428d8df8826f06c447440ff82b2004c2eb810900f1004e0ac80ff0bba004c068810503b204be0d881750112016e28488e8802703fc26f805b0322052c0a684510a5606c41248175035208b42a484f700260bf404a9097127103fe02d8105022206440a5817b026e05b4068845702b2098409780370bd210a407f412f82da04ba02dc16d02b2034402d812f8bae020c215405b82f606440a6814b184605d40828111026e06c402d89310bd20a4409783f707e633ca02dc105022206440a5817b026e05341c784290bd2016c25b404380860ee2071ce1911a23882003c0e3000d07167d18006802f005c00340898112001a06cc0d9000d04ce0998006827304e400341c3a07a001a08dc11b000d0106020800683830efc0034125824a001a0ddcf35000d045608a800683734104003408f811e001a06fc0df000d009e0138006836b3cc400341b38816001a043c087000d02ce059800683630c74003407980f2001a0d7c3f9000d06b6168800681f703ec00340d181a2001a05fc0bf000d01de03b80068357430c003410b8216001a0d4c74b000d069e1458006813b027400340918122001a0d2c1a7000d068e11280068343068c003419f83a2001a0ced0bf000d066e4fc8006832f282400341959126001a0c8cfad000d063e8228006831b42b4003418ba086001a0c4cb4b000d060e460800682fb1cfc003417b9f5e001a0bacf7b000d05c6329800682df1114003416d8906001a0b4c46f000d059e242800682cb1904003416387aa001a0b0c63d000d057e31b800682b3125c00341578926001a0aac491000d054e246800682a3122c003414d88e6001a0a5c471000d050e2ab81448283190c003413da142001a083cf1b180903c61f989308173101c0c288e880f713c4602405b89ae137c2f44029a20e0602003c05b00f6001c0148007013e03c446f8f910172223a078c10700f500a631f88dc800f001c078807b00b600a431c82b102de0c3405085691fda325a014c13d005103a608490f8805303a40148e9d013d04f63218138826f1384296412da06636540c841199da61372080c33d01db110411a84a51e1903ae69a841d1cf901ee49a80eb00f5005e85f801681d7046445c40d781da035a071cd6f1fee129407d40c38a5e026204dc8d11ce902262419001050a0efa02fc5d70855012673f827f1cc1002e071800a808b03e4016c5cd0945001e49a805b0c7225640168205000e244c5528088805b011401682d3001500b602282c912ae))) (q (q (ReplayFast.packedGroup 6 0x9401780710282012473b402f8002041427281410bd9009600d8ed3002235bc000801d020a048401c834f202613946d080471b2a2b5c0948fc4801b009400880011ade00340c180391b2a000400d81051d5e017410d802f0a0a0504019405d9d5e00446b7801d009e09fc029c56900e232fa027c56900e232c2012c00107ae052c008801b020a3abc0a0827702ae1594029845308821454063812d009e042401281bb01460e5a029c2cd058a065a017c105014900060c1810500221c6c02980010fad006e0c18011003a04140b781a302e206e45ce8f291b220adc049814b05d60f5c04b85490712087433181db0016004e11a808118d231946318c5d02ba2d9a008c0110282004c0ba4011811e01740d6801f00060d74082805f028205d406f85ed1f7a063c0ee844b038204240088549026a198c00d800b0201006e04b854901b602046318c691716313a008c01b00c60414001835d0282063c22581c101e600440d6810901ee17b40c18fbd014a172478684670b26081404380df05d6189c0588197014201f4165802f00fe096c0b988e511ea02a417290770cb9006e00d805f80060d740b6816907c6063403681c302123e6202ec33d02e9015e02b8169160610141c4815480af101406a82af008d014e26c806b0282179a028c0851295012646880fe808f00e45c0403b83620072007ce5f083634da003c03902b203440a08161000e027c01d8125096a3a94067800f00320122003c15901a200e40a58191000e0ebc02381c500ce17740d9849b024d011e0ac8141029606441d78039000e011c00e840f1cbe013613d88e8808f0e040954043808600740a140459f1e222201bc045006e3a542b88e0c808b3a4401bc0370ada15cc70840379d2615bc702402d805a106420d8d2c805b0c64695402b85ea24c2007c17b1add00060ba82b1028213fc05980010a0613f419e8eaf0066008408f80550206013c0078068800300ac016806f0002050401b400180de00b40158001006f00e40828b811af20792000c06f044608840c9802d09fa00ac28181510bc6000459183ad0072019c1a38b8104060b3c1ff402d80560f5c27f806f09fa00b4085801f003a00dc0a08042806f13fc037801f003a13f4082802d0216140c75780370087155c49c403780662bb402a855700ca32ca019c21d09720c34760402d8136396a015c4ff1cca23447278067201a068402e804f024d007e001835d02da052c0d3801b07c614540e181a1000200b200dc01f028200fc015800306ba007c00d84310382009c01e85d70b660f5c49c85571d9a1d4439080330a5609fc2ba403386ba3b1c7fd8120805700ac01e893901ce0372006c00d1d560482015c0f3009e04240d8817d011a0f5a00fc01302b1006e082802b0076052c0b68191075a000417c80390d4a0d64033801f005a0444006801b009a014401e8ed3006600fc56b4033a02606747d38c1f040608840c088e8805b05b41f884250059007e01c801e805700ec0a5816d0282055a00fc0670d4a17a2009c18f000b052c1eb400380e600ac0018005003e2cd40b68155029a02fc00981b50362104c0ba8031021200640578d04806305b40aa817502b2053405f8013036a06c403c811b0ba200647438930803f00ac001807302da05540a680bf002606d40d881751c960066061892e800b00ac0018073000a3924041816d0056000c0ac80d100bd00160b6802b000601cc0ac80d1000a038400c838f06c6018c0b68155029a114422780bf002601e4082801f02220fc421480310bd2139c7858f112062196c22e8bb503ee32da018c0bf014200bc26e81a90ad100be10e81bf0a31007e0ac80130212046c00f862102ea088426e401f8212046c00c9019071e0d8c0d88079020a007c331862701e23a0a00fc10902da0554228844f017e004c0ac80a704a6091c0cc82df061a188c089802f028e007c5da81ef012a37e2017d0310446046200cc16d02aa0114009838f02da05540a680bf036a03440828089003210a473f8e2b0a12374c69b826912f214bc4bf401981a20224009801902da05540d881050826128c084803107ea00ba018cced00ea334a017c02f019a1b2478c80c8803313542668d98800b00ac001807301a206c403c8105095a01a47fa8089006e006404180051c56374c05a8d0280330564068816d082610ac07185d7003100ae039816d009e013402980610382112c0ab80430241000e0398079020a104c0018063006600dc01a84ad022200c402b8047005602bc6b5405799d2339c0418b3519d900ae0be8413008e14440159001085202bc6dd8179014a23a2023c0470852142c7114047808e385c0418e1a808f05f4023808301660fd40a08930808f05f40554031820a000c01a8111006605f403184ad006e01cc03c8031200210a40418057008e02ac03d40b582ee0fd447740ab87ea24c4052c1410bd501ee0be80470a8205f472980b51b921b6413580aa808f01d40c28b3519ee011c66d40759a0e337c135817711cd015e0be8057199a2cd4669405780ae35245c58d4e80af01d46bd80571afd01d659a83f51b3609ac492405782fe011e13588e68063041401a803302fa018c256803700e601e401880a5008e015c6678d4b07ea2494135850b1b11015e0318033006a12b401880a502fa01d466e817700ae) (ReplayFast.packedGroup 5 0x24342a781aa80130014004800302da002400e81671271000e06e80e7000500260b68167013e002c435813f02b2296c0218008801705840b3816d008604fc004c0451175001e45d85311111001600080588007001c03180050002000c1c6838b017617742eb803b0122046c0a4802d01e20102001c00502be001c0828061000200242d98003003e069c0b18149003a3c04021893911d218643a88657001e002c20d83d28017349c69c818702fe067c23b84011a31000e000800311d206740114003801200140af80030a1a3c342e6800a800700140af800d0006002e000801d0015000e00485b3000a057c00380610266000c03c835d006207040a983df0022067400b811c802300044978939126217cc1c98ecd08d2414a006c00502be05840828001030208141118017127200642314009800e046c0828111000217a480c8149003a00241c1840300b5002606580b90115001e003835d000635ba003c00707ae007c00e80010292001408280090bba175c02080cb001a015c015400d85b2245c11c84068013001c1eb801f003a00040a48009009a022a004c005000e0f5c00f85b302be00740008149008624e42078ecd0ea2195c1e94007800a00242eb8007002900260008027024e0522002c001000a05640048163071a041400681670312062c04c8139000223a4497852f013a157c2f68077034a129c53985ad01d900360ac800902c6000409c800b92723ad449740098016056404980091ade00040a48139081e23a413d8e6c801700040048d6f0292103c0754005800204e4474800d029605342268221015a00240a48159022200d4008800500c20e0c1c680a1001600dc78a80290a92060406280a701620b5403e4011800202b40888159001a05a40a68451089e00240a482b70016024c2b48bf715a6189429385ed04ae1102006c13d000200240ab80430142067c000822101fa325a005c001044203f406b40098006063c1ae8520800305d40c18011003a041400d800102ca066c0ca82ef010e00345b78779058e0ca4166830d0ad2028403e84b917a6008408a833d00c20e0c0048071009e014c64f8ca91922012c00581bd0ed625b2005c56900a606146434009814e048a000c01b0306004400e810500aa00040b1838907060e3401282e105d60ba410e866303b6002c004805112ee0302004c0970a92319420d8013083231448078008804b0504000838d07060e2400880550036060c00e81050972086c0508025021201c42b4804f083631ea012c105030612e410d8011003a02842b4807100a632a45c58c70801b0b0c7c0400180020f5c00d800d1da600446b7801d1d5e)) (q (ReplayFast.packedGroup 1 0x119c4988149125e0f841c980990be2408c00540038006001e0048005028a04fc09d800708c50026004814d02c2055a000c001007d002e1c9832b07a2) (ReplayFast.packedGroup 0 0x50012001c0008003127204f40d7803d0296))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23797 : (runProg 6 (evenMask 217) (s23797,get4 s23797 0) p23797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4285 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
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
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h15 h16 h39 h44 h56 h64 h68 h72 h79 h80 h84 h103 h108 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := (R u39 (R u15 (R u8 Z309 8) 15) 39)
  have u14 := (R u16 (R u15 (R u8 Z779 8) 15) 16)
  have u12 := (R u16 (R u15 (R u8 Z782 8) 15) 16)
  have u32 := (R u16 (R u15 (R u8 Z785 8) 15) 16)
  have u48 := (R u16 (R u15 (R u8 Z786 8) 15) 16)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u56 (R u39 (R u8 Z2040 8) 39) 56)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s23797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4495 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1199,(R Z5533 u32 32),Z1199,Z1199⟩,⟨Z2179,Z6560,Z2179,Z2179⟩,⟨(R Z3180 u64 64),Z7673,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u8 Z250 8),(R (R Z4946 u12 12) u84 84),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨Z1400,(R Z5719 u32 32),Z1400,Z1400⟩,⟨(R u109 Z2365 109),(R Z7086 u7 7),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3489,(R Z7804 u40 40),Z3489,Z3489⟩⟩,⟨⟨(R Z561 u79 79),(R Z5093 u14 14),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6130 u7 7),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2604 113),Z7263,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3735⟩,⟨⟨Z1000,(R (R Z5363 u32 32) u84 84),Z1000,Z1000⟩,⟨Z1850,(R Z6372 u40 40),Z1850,Z1850⟩,⟨(R u49 Z2895 49),(R Z7530 u64 64),(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4138 u14 14)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4546 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z5592,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨Z2209,(R Z6612 u40 40),Z2209,Z2209⟩,⟨Z3242,(R Z7697 u40 40),Z3242,Z3242⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),(R Z4985 u12 12),(R (R (R Z350 u72 72) u79 79) u103 103),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1442,Z5778,Z1442,Z1442⟩,⟨(R u49 Z2496 49),(R (R Z7127 u7 7) u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3540⟩,⟨⟨(R Z721 u80 80),(R Z5128 u14 14),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1647,Z6172,Z1647,Z1647⟩,⟨(R u113 Z2713 113),Z7341,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3829⟩,⟨⟨Z1105,(R (R Z5410 u48 48) u84 84),Z1105,Z1105⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨(R u124 Z2975 124),Z7559,(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R Z4182 u14 14)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1329,Z5624,Z1329,Z1329⟩,⟨(R (R (R u44 (R Z2268 u12 12) 44) u48 48) u60 60),(R Z6688 u64 64),(R (R (R u44 (R Z2268 u12 12) 44) u48 48) u60 60),(R (R (R u44 (R Z2268 u12 12) 44) u48 48) u60 60)⟩,⟨Z3306,Z7736,Z3306,Z3306⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z5014 u12 12),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1484 93),Z5862,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2521 113),(R Z7165 u7 7),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩,⟨⟨Z907,(R Z5155 u14 14),Z907,Z907⟩,⟨Z1712,Z6224,Z1712,Z1712⟩,⟨Z2780,(R Z7394 u64 64),Z2780,Z2780⟩,Z3876⟩,⟨⟨Z1134,Z5453,Z1134,Z1134⟩,⟨Z1972,Z6458,Z1972,Z1972⟩,⟨(R u124 Z3029 124),Z7582,(R u124 Z3029 124),(R u124 Z3029 124)⟩,(R (R Z4294 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4732,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨Z1357,(R Z5675 u48 48),Z1357,Z1357⟩,⟨(R u109 Z2325 109),Z6983,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3401,(R Z7771 u40 40),Z3401,Z3401⟩⟩,⟨⟨Z509,(R Z5056 u12 12),Z509,Z509⟩,⟨Z1500,Z6084,Z1500,Z1500⟩,⟨(R u113 Z2554 113),Z7229,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3677⟩,⟨⟨Z960,(R Z5320 u84 84),Z960,Z960⟩,⟨Z1789,Z6280,Z1789,Z1789⟩,⟨Z2831,Z7507,Z2831,Z2831⟩,(R (R Z4079 u12 12) u32 32)⟩,⟨⟨(R Z1171 u7 7),(R Z5494 u48 48),(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨(R u45 Z2084 45),(R Z6504 u40 40),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3093 124),Z7633,(R u124 Z3093 124),(R u124 Z3093 124)⟩,(R Z4402 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4515 u32 32),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u8 Z1204 8),Z5545,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2184 u108 108),(R Z6572 u40 40),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3195,Z7679,Z3195,Z3195⟩⟩,⟨⟨Z282,(R (R Z4955 u12 12) u32 32),Z282,Z282⟩,⟨Z1407,(R Z5732 u32 32),Z1407,Z1407⟩,⟨(R (R Z2433 u79 79) u103 103),(R (R Z7094 u7 7) u64 64),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3498,(R Z7810 u40 40),Z3498,Z3498⟩⟩,⟨⟨(R u68 Z593 68),(R Z5100 u14 14),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z6139 u7 7) u40 40),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u113 Z2614 113),Z7284,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩,⟨⟨Z1042,(R (R Z5372 u32 32) u84 84),Z1042,Z1042⟩,⟨(R u68 Z1857 68),Z6384,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2928 113),Z7537,(R u113 Z2928 113),(R u113 Z2928 113)⟩,(R (R Z4146 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4551 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1281 93),(R Z5599 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2235,(R Z6620 u40 40),Z2235,Z2235⟩,⟨Z3259,(R Z7704 u64 64),Z3259,Z3259⟩⟩,⟨⟨(R (R u8 (R (R Z376 u4 4) u7 7) 8) u40 40),(R Z4993 u12 12),(R (R u8 (R (R Z376 u4 4) u7 7) 8) u40 40),(R (R u8 (R (R Z376 u4 4) u7 7) 8) u40 40)⟩,⟨(R u124 Z1449 124),(R Z5797 u48 48),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u113 Z2508 113),(R Z7133 u7 7),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3566⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5133 u14 14) u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1655 u80 80),Z6184,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2731,Z7351,Z2731,Z2731⟩,Z3848⟩,⟨⟨Z1114,(R Z5426 u48 48),Z1114,Z1114⟩,⟨Z1949,Z6426,Z1949,Z1949⟩,⟨(R u124 Z2985 124),Z7567,(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4187 u14 14)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4671,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1342,(R Z5645 u48 48),Z1342,Z1342⟩,⟨(R u109 Z2313 109),Z6704,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3318,(R Z7742 u40 40),Z3318,Z3318⟩⟩,⟨⟨Z492,(R Z5020 u12 12),Z492,Z492⟩,⟨(R u93 Z1488 93),Z6046,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2525 49),Z7203,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3637⟩,⟨⟨(R Z930 u84 84),(R (R Z5160 u14 14) u48 48),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,Z6240,Z1736,Z1736⟩,⟨(R Z2784 u120 120),Z7491,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3880⟩,⟨⟨Z1138,(R Z5458 u32 32),Z1138,Z1138⟩,⟨Z1976,Z6470,Z1976,Z1976⟩,⟨(R u124 Z3033 124),Z7591,(R u124 Z3033 124),(R u124 Z3033 124)⟩,Z4316⟩⟩,⟨⟨⟨(R (R (R u68 Z190 68) u72 72) u84 84),(R (R Z4909 u12 12) u14 14),(R (R (R u68 Z190 68) u72 72) u84 84),(R (R (R u68 Z190 68) u72 72) u84 84)⟩,⟨Z1368,Z5692,Z1368,Z1368⟩,⟨(R u45 Z2334 45),Z7022,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3418,Z7784,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5077 u14 14) u32 32) u84 84),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u93 Z1527 93),(R Z6100 u64 64),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2558 113),Z7239,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3683⟩,⟨⟨Z982,(R Z5330 u84 84),Z982,Z982⟩,⟨(R Z1812 u103 103),(R Z6292 u64 64),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z7511 u64 64),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩,(R Z4094 u12 12)⟩,⟨⟨Z1180,Z5508,Z1180,Z1180⟩,⟨(R u109 Z2121 109),Z6524,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7641,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4520 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5567 u48 48),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨(R Z2188 u108 108),Z6584,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3207,(R Z7684 u64 64),Z3207,Z3207⟩⟩,⟨⟨(R Z294 u72 72),(R Z4965 u12 12),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1411,(R (R Z5738 u32 32) u48 48),Z1411,Z1411⟩,⟨(R (R Z2483 u80 80) u108 108),(R Z7103 u7 7),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3506,(R Z7836 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R Z5109 u14 14),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1590 93),(R Z6150 u7 7),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2628,(R Z7312 u40 40),Z2628,Z2628⟩,Z3793⟩,⟨⟨(R u29 Z1057 29),(R Z5383 u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1871,Z6396,Z1871,Z1871⟩,⟨Z2942,(R Z7542 u40 40),Z2942,Z2942⟩,(R Z4156 u14 14)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4595,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1304,(R Z5606 u32 32),Z1304,Z1304⟩,⟨(R Z2239 u108 108),Z6656,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3291 124),(R Z7722 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z5001 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 Z1458 124),(R Z5809 u48 48),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u113 Z2512 113),(R Z7141 u7 7),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3581⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5141 u14 14) u32 32),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6196,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u56 Z2749 56),Z7364,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3856⟩,⟨⟨Z1121,Z5436,Z1121,Z1121⟩,⟨Z1962,Z6440,Z1962,Z1962⟩,⟨Z2997,Z7572,Z2997,Z2997⟩,(R Z4262 u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4692,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1349,(R Z5656 u32 32),Z1349,Z1349⟩,⟨(R u109 Z2317 109),Z6927,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3328,(R (R Z7747 u40 40) u64 64),Z3328,Z3328⟩⟩,⟨⟨Z499,(R Z5036 u12 12),Z499,Z499⟩,⟨(R u93 Z1492 93),Z6060,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2530 49),(R Z7207 u40 40),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3644⟩,⟨⟨Z934,(R (R Z5178 u14 14) u48 48),Z934,Z934⟩,⟨Z1756,Z6248,Z1756,Z1756⟩,⟨(R u56 Z2789 56),Z7496,(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3884⟩,⟨⟨Z1143,Z5464,Z1143,Z1143⟩,⟨(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),Z6480,(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2001 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3079 124),(R Z7604 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩,Z4336⟩⟩,⟨⟨⟨Z194,(R (R Z4914 u12 12) u14 14),Z194,Z194⟩,⟨Z1382,Z5707,Z1382,Z1382⟩,⟨(R u109 Z2357 109),(R Z7049 u7 7),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3430,Z7789,Z3430,Z3430⟩⟩,⟨⟨Z541,(R (R Z5082 u14 14) u84 84),Z541,Z541⟩,⟨(R u93 Z1531 93),(R Z6114 u7 7),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2579 49),Z7248,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3708⟩,⟨⟨(R Z986 u84 84),(R Z5345 u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1817 u103 103),Z6356,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2847 56),Z7516,(R u56 Z2847 56),(R u56 Z2847 56)⟩,(R (R Z4104 u12 12) u48 48)⟩,⟨⟨Z1184,Z5514,Z1184,Z1184⟩,⟨(R u44 Z2138 44),Z6536,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7651 u64 64),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,(R Z4450 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4531 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u56 (R u8 Z1220 8) 56),(R Z5579 u48 48),(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨(R u44 Z2197 44),(R Z6600 u64 64),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7689 u40 40),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4974 u12 12) u48 48),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5746 u32 32) u48 48),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7117 u7 7) u64 64),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3531⟩,⟨⟨Z714,(R Z5120 u14 14),Z714,Z714⟩,⟨Z1639,(R Z6162 u7 7),Z1639,Z1639⟩,⟨(R u124 Z2668 124),(R Z7324 u40 40),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3800⟩,⟨⟨(R u93 Z1082 93),(R (R Z5398 u48 48) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),Z6406,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2969 u60 60),Z7552,(R Z2969 u60 60),(R Z2969 u60 60)⟩,(R Z4168 u14 14)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4615,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1322,Z5615,Z1322,Z1322⟩,⟨(R (R (R u44 Z2263 44) u48 48) u60 60),(R Z6672 u64 64),(R (R (R u44 Z2263 44) u48 48) u60 60),(R (R (R u44 Z2263 44) u48 48) u60 60)⟩,⟨(R u124 Z3297 124),(R Z7729 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z469,(R (R (R Z5007 u12 12) u32 32) u48 48),Z469,Z469⟩,⟨(R u29 Z1474 29),(R Z5846 u48 48),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u113 Z2516 113),(R (R Z7148 u7 7) u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3589⟩,⟨⟨Z900,(R (R Z5147 u14 14) u32 32),Z900,Z900⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6210,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2769,(R Z7373 u40 40),Z2769,Z2769⟩,Z3868⟩,⟨⟨Z1127,(R Z5443 u32 32),Z1127,Z1127⟩,⟨Z1967,Z6450,Z1967,Z1967⟩,⟨Z3018,(R Z7577 u64 64),Z3018,Z3018⟩,(R Z4285 u84 84)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4706 u48 48),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1353,(R Z5662 u32 32),Z1353,Z1353⟩,⟨(R u109 Z2321 109),Z6954,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3339,(R Z7762 u64 64),Z3339,Z3339⟩⟩,⟨⟨Z504,(R Z5045 u12 12),Z504,Z504⟩,⟨(R u93 Z1496 93),(R Z6072 u40 40),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2550 113),Z7216,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3654⟩,⟨⟨Z943,(R (R Z5186 u14 14) u48 48),Z943,Z943⟩,⟨Z1762,(R Z6264 u40 40),Z1762,Z1762⟩,⟨(R u56 Z2796 56),Z7502,(R u56 Z2796 56),(R u56 Z2796 56)⟩,(R (R Z4051 u12 12) u14 14)⟩,⟨⟨Z1147,Z5474,Z1147,Z1147⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6488,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3085 124),Z7623,(R u124 Z3085 124),(R u124 Z3085 124)⟩,Z4366⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4920 u12 12) u14 14),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1392,(R (R Z5712 u32 32) u48 48),Z1392,Z1392⟩,⟨(R u109 Z2361 109),(R Z7062 u7 7),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3464,Z7794,Z3464,Z3464⟩⟩,⟨⟨Z548,(R Z5088 u14 14),Z548,Z548⟩,⟨(R u93 Z1535 93),(R Z6122 u7 7),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2590 49),Z7259,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3729⟩,⟨⟨Z993,(R Z5354 u84 84),Z993,Z993⟩,⟨(R u44 Z1826 44),Z6364,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u56 (R Z2863 u40 40) 56),(R Z7523 u40 40),(R u56 (R Z2863 u40 40) 56),(R u56 (R Z2863 u40 40) 56)⟩,(R (R Z4128 u14 14) u84 84)⟩,⟨⟨Z1195,Z5522,Z1195,Z1195⟩,⟨Z2156,Z6548,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7661 u40 40),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4466⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4507,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1200,(R (R Z5537 u32 32) u48 48),Z1200,Z1200⟩,⟨Z2180,Z6564,Z2180,Z2180⟩,⟨(R Z3181 u64 64),Z7675,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z257,(R (R (R Z4947 u12 12) u48 48) u84 84),Z257,Z257⟩,⟨Z1402,(R (R Z5720 u32 32) u48 48),Z1402,Z1402⟩,⟨(R u109 Z2409 109),(R (R Z7087 u7 7) u40 40),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3493,(R Z7805 u40 40),Z3493,Z3493⟩⟩,⟨⟨Z562,(R Z5095 u14 14),Z562,Z562⟩,⟨(R u29 Z1566 29),(R Z6134 u7 7),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2605 113),(R Z7266 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3738⟩,⟨⟨Z1002,(R (R Z5367 u32 32) u84 84),Z1002,Z1002⟩,⟨(R u68 Z1851 68),Z6378,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u49 Z2901 49),(R Z7531 u40 40),(R u49 Z2901 49),(R u49 Z2901 49)⟩,(R Z4142 u14 14)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4547 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R Z5593 u48 48),(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R Z2215 u47 47),(R Z6614 u40 40),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3244,Z7699,Z3244,Z3244⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),(R (R Z4986 u12 12) u48 48),(R (R (R Z351 u72 72) u79 79) u103 103),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u124 Z1443 124),(R Z5781 u48 48),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u49 Z2505 49),(R Z7128 u7 7),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3542⟩,⟨⟨Z722,(R Z5129 u14 14),Z722,Z722⟩,⟨Z1650,Z6178,Z1650,Z1650⟩,⟨(R u113 Z2714 113),(R Z7342 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3830⟩,⟨⟨Z1107,(R (R Z5411 u48 48) u84 84),Z1107,Z1107⟩,⟨(R Z1945 u40 40),Z6416,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u124 Z2976 124),(R Z7560 u64 64),(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R Z4183 u14 14)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4655 u48 48),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1330,(R Z5633 u48 48),Z1330,Z1330⟩,⟨(R u45 Z2298 45),Z6692,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3309 124),Z7738,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z486,(R Z5015 u12 12),Z486,Z486⟩,⟨(R u93 Z1485 93),(R Z5868 u48 48),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2522,(R (R Z7166 u7 7) u64 64),Z2522,Z2522⟩,Z3620⟩,⟨⟨Z908,(R Z5156 u14 14),Z908,Z908⟩,⟨Z1723,Z6228,Z1723,Z1723⟩,⟨(R Z2781 u120 120),Z7395,(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3877⟩,⟨⟨Z1135,(R Z5454 u32 32),Z1135,Z1135⟩,⟨Z1973,Z6460,Z1973,Z1973⟩,⟨(R u124 Z3030 124),Z7583,(R u124 Z3030 124),(R u124 Z3030 124)⟩,(R (R Z4296 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u68 Z182 68),(R (R (R Z4905 u12 12) u14 14) u84 84),(R u68 Z182 68),(R u68 Z182 68)⟩,⟨Z1358,Z5678,Z1358,Z1358⟩,⟨(R u109 Z2326 109),Z6996,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3412,(R Z7773 u40 40),Z3412,Z3412⟩⟩,⟨⟨Z510,(R (R Z5073 u14 14) u84 84),Z510,Z510⟩,⟨(R u29 Z1505 29),Z6086,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2555 113),Z7232,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3679⟩,⟨⟨Z962,(R (R Z5322 u48 48) u84 84),Z962,Z962⟩,⟨Z1799,Z6284,Z1799,Z1799⟩,⟨(R (R Z2834 u103 103) u120 120),Z7508,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩,(R Z4082 u12 12)⟩,⟨⟨(R Z1172 u7 7),Z5497,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨(R u109 Z2110 109),Z6512,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3096 124),Z7637,(R u124 Z3096 124),(R u124 Z3096 124)⟩,(R Z4404 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4516 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u56 Z1205 56),(R Z5546 u48 48),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2185 u108 108),Z6578,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3202,Z7680,Z3202,Z3202⟩⟩,⟨⟨Z290,(R Z4956 u12 12),Z290,Z290⟩,⟨Z1408,(R (R Z5733 u32 32) u48 48),Z1408,Z1408⟩,⟨Z2469,(R Z7096 u7 7),Z2469,Z2469⟩,⟨Z3500,(R (R Z7811 u40 40) u64 64),Z3500,Z3500⟩⟩,⟨⟨Z594,(R Z5101 u14 14),Z594,Z594⟩,⟨(R u93 Z1580 93),(R (R Z6140 u7 7) u40 40),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2615 113),Z7285,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3763⟩,⟨⟨(R u29 Z1044 29),(R Z5376 u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u68 Z1860 68),Z6386,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u113 Z2933 113),(R Z7538 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R (R Z4147 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4552 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1286 93),(R Z5601 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2236 u108 108),(R Z6624 u40 40),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3260,(R Z7706 u40 40),Z3260,Z3260⟩⟩,⟨⟨(R u1 Z408 1),(R Z4996 u12 12),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1451,Z5800,Z1451,Z1451⟩,⟨(R u113 Z2509 113),(R (R Z7136 u7 7) u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3574⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5137 u14 14),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1656 u80 80),Z6186,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2734,Z7353,Z2734,Z2734⟩,Z3849⟩,⟨⟨Z1117,Z5430,Z1117,Z1117⟩,⟨(R Z1950 u40 40),Z6428,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u124 Z2986 124),Z7568,(R u124 Z2986 124),(R u124 Z2986 124)⟩,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4675 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1343,(R Z5646 u48 48),Z1343,Z1343⟩,⟨(R u109 Z2314 109),(R Z6708 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3324,(R Z7743 u40 40),Z3324,Z3324⟩⟩,⟨⟨Z496,(R Z5023 u12 12),Z496,Z496⟩,⟨(R u93 Z1489 93),Z6048,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2526 49),Z7204,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3639⟩,⟨⟨(R Z931 u84 84),(R Z5163 u14 14),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1737,Z6242,Z1737,Z1737⟩,⟨Z2785,Z7492,Z2785,Z2785⟩,Z3881⟩,⟨⟨Z1139,(R (R Z5459 u32 32) u48 48),Z1139,Z1139⟩,⟨(R u39 Z1989 39),Z6472,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u124 Z3034 124),(R Z7596 u64 64),(R u124 Z3034 124),(R u124 Z3034 124)⟩,Z4322⟩⟩,⟨⟨⟨(R (R u68 Z191 68) u84 84),(R (R (R Z4910 u12 12) u14 14) u32 32),(R (R u68 Z191 68) u84 84),(R (R u68 Z191 68) u84 84)⟩,⟨Z1369,Z5697,Z1369,Z1369⟩,⟨(R u45 Z2335 45),Z7029,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3420,Z7785,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z5078 u14 14) u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u93 Z1528 93),(R Z6104 u7 7),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2575,(R Z7240 u40 40),Z2575,Z2575⟩,Z3684⟩,⟨⟨(R Z983 u84 84),(R (R Z5335 u48 48) u84 84),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1813 u103 103),Z6350,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2838 u103 103) u120 120),Z7512,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩,(R Z4096 u12 12)⟩,⟨⟨Z1181,Z5509,Z1181,Z1181⟩,⟨(R u109 Z2122 109),Z6528,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7642 u64 64),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩,Z4422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4526 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u8 Z1213 8),(R Z5572 u48 48),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2189,Z6588,Z2189,Z2189⟩,⟨Z3208,(R Z7686 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z295 u72 72),(R Z4969 u12 12),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1412,(R Z5741 u32 32),Z1412,Z1412⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7106 u7 7) u64 64),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3527,(R Z7839 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5110 u14 14) u48 48),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1592 93),(R Z6154 u7 7),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u56 Z2647 56),Z7318,(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3794⟩,⟨⟨(R u93 Z1070 93),(R (R Z5385 u48 48) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6400 u64 64),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2946,(R Z7543 u40 40),Z2946,Z2946⟩,(R Z4164 u14 14)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4599,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1307,(R Z5607 u32 32),Z1307,Z1307⟩,⟨(R Z2240 u108 108),Z6660,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3293,Z7724,Z3293,Z3293⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5002 u12 12) u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1468 29),(R Z5810 u48 48),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2513 113),(R Z7143 u7 7),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3582⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5142 u14 14) u32 32),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6200,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u56 Z2750 56),Z7367,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3857⟩,⟨⟨Z1122,(R Z5438 u48 48),Z1122,Z1122⟩,⟨Z1963,Z6444,Z1963,Z1963⟩,⟨Z2999,Z7573,Z2999,Z2999⟩,(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4702 u48 48),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1350,(R Z5657 u32 32),Z1350,Z1350⟩,⟨(R u109 Z2318 109),Z6928,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3331,Z7757,Z3331,Z3331⟩⟩,⟨⟨Z500,(R (R Z5037 u12 12) u48 48),Z500,Z500⟩,⟨(R u93 Z1493 93),Z6062,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2531 49),Z7209,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3647⟩,⟨⟨Z936,(R Z5181 u14 14),Z936,Z936⟩,⟨Z1759,Z6252,Z1759,Z1759⟩,⟨(R u56 (R u39 Z2790 39) 56),Z7497,(R u56 (R u39 Z2790 39) 56),(R u56 (R u39 Z2790 39) 56)⟩,Z3885⟩,⟨⟨Z1144,Z5467,Z1144,Z1144⟩,⟨(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),Z6482,(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z2002 u7 7) 39) u40 40) u47 47)⟩,⟨(R u124 Z3080 124),(R Z7606 u40 40),(R u124 Z3080 124),(R u124 Z3080 124)⟩,(R Z4350 u48 48)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4915 u12 12) u14 14),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1383,(R Z5708 u32 32),Z1383,Z1383⟩,⟨(R u109 Z2358 109),(R Z7056 u7 7),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3460,(R Z7790 u64 64),Z3460,Z3460⟩⟩,⟨⟨Z542,(R (R (R Z5083 u14 14) u48 48) u84 84),Z542,Z542⟩,⟨(R u93 Z1532 93),(R Z6116 u7 7),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2587 49),(R Z7249 u40 40),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3719⟩,⟨⟨Z988,(R (R Z5347 u48 48) u84 84),Z988,Z988⟩,⟨Z1818,Z6358,Z1818,Z1818⟩,⟨(R u56 Z2853 56),Z7517,(R u56 Z2853 56),(R u56 Z2853 56)⟩,(R Z4115 u12 12)⟩,⟨⟨Z1191,(R Z5516 u48 48),Z1191,Z1191⟩,⟨(R u44 Z2150 44),(R Z6538 u40 40),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7652 u40 40),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,(R Z4451 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4534 u32 32) u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1229,(R Z5580 u48 48),Z1229,Z1229⟩,⟨(R u44 Z2198 44),(R Z6606 u40 40),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7691,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4978 u12 12),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨(R (R (R Z1438 u12 12) u32 32) u60 60),(R Z5752 u32 32),(R (R (R Z1438 u12 12) u32 32) u60 60),(R (R (R Z1438 u12 12) u32 32) u60 60)⟩,⟨(R u49 Z2490 49),(R Z7119 u7 7),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3534⟩,⟨⟨(R Z718 u80 80),(R Z5121 u14 14),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1641,(R Z6164 u7 7),Z1641,Z1641⟩,⟨(R (R Z2677 u84 84) u120 120),Z7332,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,Z3823⟩,⟨⟨(R u93 Z1083 93),(R Z5401 u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨(R Z2970 u60 60),Z7555,(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4170 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1323,Z5616,Z1323,Z1323⟩,⟨(R (R (R u44 (R Z2265 u12 12) 44) u48 48) u60 60),Z6674,(R (R (R u44 (R Z2265 u12 12) 44) u48 48) u60 60),(R (R (R u44 (R Z2265 u12 12) 44) u48 48) u60 60)⟩,⟨Z3300,(R Z7731 u64 64),Z3300,Z3300⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z5010 u12 12) u32 32),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u29 Z1477 29),Z5852,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2517 113),(R (R (R Z7151 u7 7) u40 40) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3591⟩,⟨⟨Z901,(R Z5148 u14 14),Z901,Z901⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6212,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2770,(R Z7375 u40 40),Z2770,Z2770⟩,Z3873⟩,⟨⟨Z1128,Z5444,Z1128,Z1128⟩,⟨Z1969,Z6452,Z1969,Z1969⟩,⟨(R Z3023 u60 60),Z7578,(R Z3023 u60 60),(R Z3023 u60 60)⟩,(R Z4290 u84 84)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4707 u48 48),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1354,Z5665,Z1354,Z1354⟩,⟨(R u109 Z2322 109),Z6962,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3341,Z7764,Z3341,Z3341⟩⟩,⟨⟨Z506,(R Z5046 u12 12),Z506,Z506⟩,⟨(R u93 Z1497 93),Z6078,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2551 113),Z7217,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3671⟩,⟨⟨Z957,(R Z5313 u84 84),Z957,Z957⟩,⟨Z1763,Z6270,Z1763,Z1763⟩,⟨(R u56 (R u39 Z2797 39) 56),Z7503,(R u56 (R u39 Z2797 39) 56),(R u56 (R u39 Z2797 39) 56)⟩,(R (R Z4058 u12 12) u84 84)⟩,⟨⟨Z1148,(R Z5476 u48 48),Z1148,Z1148⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6496,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3087 124),Z7625,(R u124 Z3087 124),(R u124 Z3087 124)⟩,Z4368⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z4941 u12 12) u32 32) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1394,(R Z5715 u32 32),Z1394,Z1394⟩,⟨(R u109 Z2362 109),(R Z7064 u7 7),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3465,(R Z7795 u64 64),Z3465,Z3465⟩⟩,⟨⟨Z558,(R Z5089 u14 14),Z558,Z558⟩,⟨(R u93 Z1536 93),(R Z6124 u7 7),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2591 49),Z7260,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3730⟩,⟨⟨Z994,(R Z5357 u84 84),Z994,Z994⟩,⟨(R u44 Z1832 44),Z6366,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R (R u56 (R Z2864 u40 40) 56) u64 64),Z7525,(R (R u56 (R Z2864 u40 40) 56) u64 64),(R (R u56 (R Z2864 u40 40) 56) u64 64)⟩,(R Z4130 u14 14)⟩,⟨⟨Z1196,Z5526,Z1196,Z1196⟩,⟨Z2161,Z6550,Z2161,Z2161⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7662 u40 40),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,(R Z4470 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4510,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1201,(R Z5540 u32 32),Z1201,Z1201⟩,⟨Z2182,(R Z6566 u64 64),Z2182,Z2182⟩,⟨(R Z3182 u64 64),(R Z7677 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u8 Z263 8),(R (R Z4951 u12 12) u84 84),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1403,(R Z5723 u32 32),Z1403,Z1403⟩,⟨(R u109 Z2411 109),(R Z7090 u7 7),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3495,(R Z7808 u40 40),Z3495,Z3495⟩⟩,⟨⟨(R Z563 u79 79),(R Z5096 u14 14),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6136 u7 7),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2612 113),(R Z7267 u40 40),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3739⟩,⟨⟨Z1004,(R (R (R Z5368 u32 32) u48 48) u84 84),Z1004,Z1004⟩,⟨(R u68 Z1854 68),Z6380,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u113 Z2921 113),Z7533,(R u113 Z2921 113),(R u113 Z2921 113)⟩,(R Z4143 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4548 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1254,Z5597,Z1254,Z1254⟩,⟨Z2231,(R Z6616 u40 40),Z2231,Z2231⟩,⟨Z3255,Z7702,Z3255,Z3255⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4990 u12 12),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1445,(R Z5782 u48 48),Z1445,Z1445⟩,⟨(R u113 Z2506 113),(R (R Z7129 u7 7) u40 40),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3543⟩,⟨⟨(R u16 (R u15 Z730 15) 16),(R Z5131 u14 14),(R u16 (R u15 Z730 15) 16),(R u16 (R u15 Z730 15) 16)⟩,⟨(R Z1653 u80 80),Z6180,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2719 113),Z7344,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3843⟩,⟨⟨Z1108,(R Z5420 u32 32),Z1108,Z1108⟩,⟨(R Z1947 u40 40),(R Z6418 u40 40),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u124 Z2983 124),(R Z7563 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R Z4184 u14 14)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4656 u48 48),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1332,Z5636,Z1332,Z1332⟩,⟨(R u45 Z2299 45),Z6696,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3314 u120 120),Z7739,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z488,(R (R Z5016 u12 12) u48 48),Z488,Z488⟩,⟨(R u93 Z1486 93),(R Z6030 u7 7),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2523 49),(R (R Z7169 u7 7) u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3632⟩,⟨⟨Z926,(R Z5158 u14 14),Z926,Z926⟩,⟨Z1733,(R Z6232 u64 64),Z1733,Z1733⟩,⟨(R Z2782 u120 120),Z7489,(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3878⟩,⟨⟨Z1136,(R Z5455 u32 32),Z1136,Z1136⟩,⟨Z1974,(R Z6462 u40 40),Z1974,Z1974⟩,⟨(R u124 Z3031 124),(R Z7587 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩,(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R (R (R u68 Z188 68) u72 72) u84 84),(R (R Z4906 u12 12) u14 14),(R (R (R u68 Z188 68) u72 72) u84 84),(R (R (R u68 Z188 68) u72 72) u84 84)⟩,⟨Z1359,(R Z5688 u48 48),Z1359,Z1359⟩,⟨(R u109 Z2328 109),Z7004,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3413,(R Z7774 u40 40),Z3413,Z3413⟩⟩,⟨⟨Z511,(R (R Z5075 u14 14) u84 84),Z511,Z511⟩,⟨(R u29 Z1507 29),Z6090,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2556 113),(R Z7237 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3680⟩,⟨⟨Z979,(R Z5325 u84 84),Z979,Z979⟩,⟨Z1800,Z6288,Z1800,Z1800⟩,⟨(R Z2835 u120 120),Z7509,(R Z2835 u120 120),(R Z2835 u120 120)⟩,(R Z4084 u12 12)⟩,⟨⟨(R Z1173 u7 7),(R Z5501 u48 48),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u109 Z2115 109),Z6516,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7638,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩,Z4414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4518 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1207 8),Z5550,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R Z2186 u108 108),Z6580,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3205,(R Z7681 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z291,(R Z4960 u12 12),Z291,Z291⟩,⟨Z1409,(R Z5736 u32 32),Z1409,Z1409⟩,⟨Z2475,(R Z7098 u7 7),Z2475,Z2475⟩,⟨Z3503,(R (R Z7816 u40 40) u64 64),Z3503,Z3503⟩⟩,⟨⟨(R u68 Z599 68),(R (R Z5104 u14 14) u32 32),(R u68 Z599 68),(R u68 Z599 68)⟩,⟨(R u93 Z1581 93),(R Z6146 u7 7),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2616 113),Z7308,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3765⟩,⟨⟨(R u29 Z1050 29),(R Z5380 u84 84),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u68 Z1863 68),Z6388,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u113 Z2934 113),(R Z7540 u40 40),(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R (R Z4148 u14 14) u32 32)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4571 u48 48),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1287 93),(R Z5602 u32 32),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2237 u108 108),(R (R Z6628 u40 40) u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3261,(R (R Z7711 u40 40) u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4997 u12 12) u48 48),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u124 Z1452 124),(R Z5802 u48 48),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u113 Z2510 113),(R (R Z7137 u7 7) u40 40),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3575⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5138 u14 14) u32 32),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1657 u80 80),Z6188,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2742,Z7360,Z2742,Z2742⟩,Z3850⟩,⟨⟨Z1118,(R Z5432 u32 32),Z1118,Z1118⟩,⟨Z1951,Z6430,Z1951,Z1951⟩,⟨(R u124 Z2987 124),Z7569,(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4687,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1347,(R Z5653 u32 32),Z1347,Z1347⟩,⟨(R u109 Z2315 109),(R Z6712 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3325,(R Z7745 u40 40),Z3325,Z3325⟩⟩,⟨⟨Z497,(R (R Z5024 u12 12) u48 48),Z497,Z497⟩,⟨(R u93 Z1490 93),Z6054,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2528 49),Z7205,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3641⟩,⟨⟨(R Z932 u84 84),(R Z5164 u14 14),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1749,Z6244,Z1749,Z1749⟩,⟨(R Z2786 u120 120),(R Z7493 u40 40),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3882⟩,⟨⟨Z1140,(R Z5462 u32 32),Z1140,Z1140⟩,⟨(R (R (R u39 Z1998 39) u40 40) u47 47),Z6474,(R (R (R u39 Z1998 39) u40 40) u47 47),(R (R (R u39 Z1998 39) u40 40) u47 47)⟩,⟨(R u124 Z3035 124),Z7599,(R u124 Z3035 124),(R u124 Z3035 124)⟩,(R Z4326 u32 32)⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u72 72) u84 84),(R (R Z4911 u12 12) u14 14),(R (R (R u68 Z192 68) u72 72) u84 84),(R (R (R u68 Z192 68) u72 72) u84 84)⟩,⟨Z1370,(R Z5700 u48 48),Z1370,Z1370⟩,⟨(R u45 Z2337 45),(R Z7030 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3422,(R Z7786 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5079 u14 14) u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u93 Z1529 93),(R Z6106 u7 7),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2577 49),Z7242,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3686⟩,⟨⟨(R Z984 u84 84),(R Z5339 u84 84),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R Z1814 u103 103),Z6352,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2841 56),Z7513,(R u56 Z2841 56),(R u56 Z2841 56)⟩,(R (R Z4102 u12 12) u48 48)⟩,⟨⟨Z1182,(R Z5510 u32 32),Z1182,Z1182⟩,⟨Z2133,(R Z6532 u64 64),Z2133,Z2133⟩,⟨(R u124 (R Z3104 u108 108) 124),Z7643,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩,(R Z4426 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4527 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 Z1214 56),Z5575,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u44 Z2191 44),Z6592,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3209,(R Z7687 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z296 u72 72),(R Z4970 u12 12),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1413,(R Z5742 u32 32),Z1413,Z1413⟩,⟨(R Z2485 u80 80),(R Z7113 u7 7),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3528,(R Z7845 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5114 u14 14),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1594 93),(R Z6155 u7 7),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2652 u60 60),(R Z7319 u64 64),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3797⟩,⟨⟨(R u93 Z1076 93),(R Z5388 u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1905 109),Z6402,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2953,(R Z7544 u40 40),Z2953,Z2953⟩,(R Z4166 u14 14)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4603 u48 48),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1316,Z5610,Z1316,Z1316⟩,⟨Z2241,Z6664,Z2241,Z2241⟩,⟨Z3294,Z7725,Z3294,Z3294⟩⟩,⟨⟨Z455,(R (R Z5003 u12 12) u32 32),Z455,Z455⟩,⟨(R u29 Z1470 29),Z5816,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2514 113),(R (R Z7144 u7 7) u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3585⟩,⟨⟨Z883,(R (R (R Z5143 u14 14) u32 32) u48 48),Z883,Z883⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6202 u40 40),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2754,(R Z7369 u64 64),Z2754,Z2754⟩,Z3861⟩,⟨⟨Z1124,Z5441,Z1124,Z1124⟩,⟨Z1964,(R Z6446 u64 64),Z1964,Z1964⟩,⟨Z3011,Z7575,Z3011,Z3011⟩,(R (R Z4270 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4703 u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1351,(R (R Z5658 u32 32) u48 48),Z1351,Z1351⟩,⟨(R u109 Z2319 109),Z6948,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3333,(R Z7758 u64 64),Z3333,Z3333⟩⟩,⟨⟨Z501,(R Z5041 u12 12),Z501,Z501⟩,⟨(R u93 Z1494 93),Z6068,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2532 49),Z7210,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3649⟩,⟨⟨Z941,(R Z5182 u14 14),Z941,Z941⟩,⟨Z1760,Z6256,Z1760,Z1760⟩,⟨(R u56 Z2792 56),(R Z7500 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3886⟩,⟨⟨Z1145,(R Z5468 u48 48),Z1145,Z1145⟩,⟨Z2067,Z6484,Z2067,Z2067⟩,⟨(R u124 Z3082 124),Z7618,(R u124 Z3082 124),(R u124 Z3082 124)⟩,(R Z4352 u48 48)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z4916 u12 12) u14 14) u48 48),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1384,(R Z5710 u32 32),Z1384,Z1384⟩,⟨(R u109 Z2359 109),(R Z7059 u7 7),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3462,Z7792,Z3462,Z3462⟩⟩,⟨⟨Z546,(R (R Z5086 u14 14) u84 84),Z546,Z546⟩,⟨(R u93 Z1533 93),(R Z6118 u7 7),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2588 49),Z7251,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3725⟩,⟨⟨Z990,(R (R Z5352 u32 32) u84 84),Z990,Z990⟩,⟨(R u44 Z1820 44),Z6360,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R (R u56 (R Z2861 u40 40) 56) u64 64),(R Z7521 u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64),(R (R u56 (R Z2861 u40 40) 56) u64 64)⟩,(R Z4119 u12 12)⟩,⟨⟨Z1193,Z5519,Z1193,Z1193⟩,⟨(R u44 Z2151 44),(R Z6540 u40 40),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7658,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,(R Z4452 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4535 u32 32) u48 48),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z5586,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u44 Z2199 44),(R Z6608 u40 40),(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7693,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z4981 u12 12),(R (R (R Z348 u72 72) u79 79) u103 103),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R (R (R Z1439 u12 12) u32 32) u60 60),(R Z5756 u48 48),(R (R (R Z1439 u12 12) u32 32) u60 60),(R (R (R Z1439 u12 12) u32 32) u60 60)⟩,⟨(R u49 Z2492 49),(R Z7123 u7 7),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3536⟩,⟨⟨(R Z719 u80 80),(R (R Z5122 u14 14) u48 48),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1643,(R (R Z6166 u7 7) u64 64),Z1643,Z1643⟩,⟨(R u49 Z2682 49),Z7334,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3826⟩,⟨⟨Z1091,(R Z5402 u84 84),Z1091,Z1091⟩,⟨Z1930,Z6410,Z1930,Z1930⟩,⟨(R Z2972 u60 60),(R Z7556 u64 64),(R Z2972 u60 60),(R Z2972 u60 60)⟩,(R (R Z4171 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4619,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,(R Z5620 u48 48),Z1327,Z1327⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6676,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u124 Z3302 124),(R Z7733 u40 40),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z5011 u12 12) u32 32),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u29 Z1481 29),(R Z5855 u48 48),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u113 Z2518 113),(R Z7158 u7 7),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3594⟩,⟨⟨Z905,(R Z5151 u14 14),Z905,Z905⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6216,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2777,Z7386,Z2777,Z2777⟩,Z3874⟩,⟨⟨Z1132,(R Z5449 u48 48),Z1132,Z1132⟩,⟨Z1970,Z6454,Z1970,Z1970⟩,⟨(R u124 Z3026 124),Z7579,(R u124 Z3026 124),(R u124 Z3026 124)⟩,(R Z4292 u84 84)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4708 u48 48),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1355,Z5666,Z1355,Z1355⟩,⟨(R u109 Z2323 109),Z6966,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3393,(R Z7767 u64 64),Z3393,Z3393⟩⟩,⟨⟨Z507,(R (R Z5049 u12 12) u48 48),Z507,Z507⟩,⟨(R u93 Z1498 93),Z6080,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2552 113),Z7218,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3672⟩,⟨⟨Z958,(R (R Z5316 u32 32) u84 84),Z958,Z958⟩,⟨Z1765,Z6272,Z1765,Z1765⟩,⟨(R u39 Z2807 39),(R Z7504 u40 40),(R u39 Z2807 39),(R u39 Z2807 39)⟩,(R Z4066 u12 12)⟩,⟨⟨Z1155,(R Z5489 u48 48),Z1155,Z1155⟩,⟨(R (R Z2082 u72 72) u120 120),Z6500,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u124 Z3089 124),(R Z7626 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩,Z4374⟩⟩,⟨⟨⟨Z244,(R (R Z4942 u12 12) u84 84),Z244,Z244⟩,⟨Z1395,(R Z5716 u32 32),Z1395,Z1395⟩,⟨(R u109 Z2363 109),(R Z7083 u7 7),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3467,(R Z7796 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z559 u79 79),(R (R Z5091 u14 14) u32 32),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1553,(R Z6126 u7 7),Z1553,Z1553⟩,⟨(R u113 Z2602 113),Z7261,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3732⟩,⟨⟨Z996,(R (R Z5358 u48 48) u84 84),Z996,Z996⟩,⟨(R (R Z1841 u4 4) u40 40),Z6368,(R (R Z1841 u4 4) u40 40),(R (R Z1841 u4 4) u40 40)⟩,⟨(R (R u56 (R Z2865 u40 40) 56) u64 64),Z7526,(R (R u56 (R Z2865 u40 40) 56) u64 64),(R (R u56 (R Z2865 u40 40) 56) u64 64)⟩,(R Z4132 u14 14)⟩,⟨⟨Z1197,(R Z5527 u48 48),Z1197,Z1197⟩,⟨Z2170,Z6552,Z2170,Z2170⟩,⟨Z3158,(R Z7663 u40 40),Z3158,Z3158⟩,Z4479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4514 u32 32),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1202,(R Z5541 u32 32),Z1202,Z1202⟩,⟨(R Z2183 u108 108),(R Z6568 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3183,Z7678,Z3183,Z3183⟩⟩,⟨⟨Z281,(R Z4954 u12 12),Z281,Z281⟩,⟨Z1406,(R Z5724 u32 32),Z1406,Z1406⟩,⟨(R u109 Z2420 109),(R Z7091 u7 7),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3496,(R Z7809 u40 40),Z3496,Z3496⟩⟩,⟨⟨(R Z564 u79 79),(R (R Z5097 u14 14) u48 48),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u29 Z1568 29),(R (R Z6138 u7 7) u40 40),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2613 113),Z7281,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3741⟩,⟨⟨Z1007,(R (R Z5371 u32 32) u84 84),Z1007,Z1007⟩,⟨Z1856,Z6382,Z1856,Z1856⟩,⟨(R u113 Z2927 113),Z7534,(R u113 Z2927 113),(R u113 Z2927 113)⟩,(R (R Z4145 u14 14) u32 32)⟩⟩,⟨⟨⟨Z35,(R Z4550 u32 32),Z35,Z35⟩,⟨(R u29 Z1255 29),(R Z5598 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2233,(R Z6618 u40 40),Z2233,Z2233⟩,⟨Z3258,Z7703,Z3258,Z3258⟩⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4992 u12 12),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨(R u124 Z1446 124),Z5788,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u113 Z2507 113),(R Z7131 u7 7),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3564⟩,⟨⟨(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R Z5132 u14 14),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47),(R (R u15 (R (R Z750 u7 7) u13 13) 15) u47 47)⟩,⟨Z1654,Z6182,Z1654,Z1654⟩,⟨(R u113 Z2720 113),(R Z7345 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3847⟩,⟨⟨Z1111,Z5421,Z1111,Z1111⟩,⟨(R Z1948 u40 40),(R Z6420 u40 40),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u124 Z2984 124),(R Z7565 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4186 u14 14)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4667,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1341,Z5637,Z1341,Z1341⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u47 47),(R Z6700 u64 64),(R (R u45 (R Z2312 u13 13) 45) u47 47),(R (R u45 (R Z2312 u13 13) 45) u47 47)⟩,⟨Z3317,(R Z7740 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z489,(R Z5019 u12 12),Z489,Z489⟩,⟨(R u93 Z1487 93),Z6034,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2524 49),(R (R Z7172 u7 7) u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3633⟩,⟨⟨Z927,(R Z5159 u14 14),Z927,Z927⟩,⟨Z1735,Z6238,Z1735,Z1735⟩,⟨(R Z2783 u120 120),Z7490,(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3879⟩,⟨⟨Z1137,(R Z5457 u32 32),Z1137,Z1137⟩,⟨Z1975,(R Z6464 u40 40),Z1975,Z1975⟩,⟨(R u124 Z3032 124),Z7588,(R u124 Z3032 124),(R u124 Z3032 124)⟩,Z4314⟩⟩,⟨⟨⟨(R (R u68 Z189 68) u72 72),(R (R Z4907 u12 12) u14 14),(R (R u68 Z189 68) u72 72),(R (R u68 Z189 68) u72 72)⟩,⟨Z1360,Z5691,Z1360,Z1360⟩,⟨Z2329,(R Z7011 u40 40),Z2329,Z2329⟩,⟨Z3417,Z7783,Z3417,Z3417⟩⟩,⟨⟨Z512,(R (R Z5076 u14 14) u84 84),Z512,Z512⟩,⟨(R u29 Z1509 29),(R Z6098 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2557 113),Z7238,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3682⟩,⟨⟨Z980,(R (R Z5329 u32 32) u84 84),Z980,Z980⟩,⟨Z1811,(R Z6290 u64 64),Z1811,Z1811⟩,⟨(R (R Z2836 u103 103) u120 120),Z7510,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩,(R Z4087 u12 12)⟩,⟨⟨Z1177,(R Z5502 u48 48),Z1177,Z1177⟩,⟨(R u109 Z2116 109),Z6520,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7640,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4519 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 Z1208 56),(R Z5554 u48 48),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2187,Z6582,Z2187,Z2187⟩,⟨Z3206,Z7682,Z3206,Z3206⟩⟩,⟨⟨Z293,(R (R Z4961 u12 12) u48 48),Z293,Z293⟩,⟨Z1410,(R Z5737 u32 32),Z1410,Z1410⟩,⟨(R Z2482 u108 108),(R (R Z7099 u7 7) u40 40),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3505,Z7835,Z3505,Z3505⟩⟩,⟨⟨(R u68 Z605 68),(R Z5105 u14 14),(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u93 Z1583 93),(R Z6148 u7 7),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2617 113),Z7311,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3773⟩,⟨⟨(R u29 Z1056 29),(R Z5381 u84 84),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1865 u108 108),Z6392,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2939 113),(R Z7541 u40 40),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4155 u14 14)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4572 u48 48),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1292 93),(R (R Z5603 u32 32) u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2238 u108 108),Z6654,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3263,Z7718,Z3263,Z3263⟩⟩,⟨⟨(R Z429 u13 13),(R Z5000 u12 12),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R u124 Z1455 124),Z5805,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u113 Z2511 113),(R Z7139 u7 7),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3577⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5139 u14 14) u32 32),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1658 u80 80),Z6192,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u56 Z2748 56),(R Z7362 u40 40),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3855⟩,⟨⟨Z1119,Z5434,Z1119,Z1119⟩,⟨Z1960,Z6434,Z1960,Z1960⟩,⟨(R u124 Z2988 124),(R Z7570 u40 40),(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4691,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1348,(R Z5654 u32 32),Z1348,Z1348⟩,⟨(R u109 Z2316 109),Z6912,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3326,(R Z7746 u40 40),Z3326,Z3326⟩⟩,⟨⟨Z498,(R Z5028 u12 12),Z498,Z498⟩,⟨(R u93 Z1491 93),Z6056,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2529 49),Z7206,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3642⟩,⟨⟨(R Z933 u84 84),(R (R Z5173 u14 14) u48 48),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1755,Z6246,Z1755,Z1755⟩,⟨Z2787,Z7495,Z2787,Z2787⟩,Z3883⟩,⟨⟨Z1142,(R Z5463 u32 32),Z1142,Z1142⟩,⟨(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),Z6476,(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47),(R (R (R u39 (R Z1999 u7 7) 39) u40 40) u47 47)⟩,⟨Z3051,Z7602,Z3051,Z3051⟩,Z4334⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u72 72) u84 84),(R (R Z4912 u12 12) u14 14),(R (R (R u68 Z193 68) u72 72) u84 84),(R (R (R u68 Z193 68) u72 72) u84 84)⟩,⟨Z1380,(R Z5701 u48 48),Z1380,Z1380⟩,⟨(R u109 Z2356 109),Z7032,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3427,Z7787,Z3427,Z3427⟩⟩,⟨⟨(R Z536 u12 12),(R (R Z5081 u14 14) u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1530 93),(R Z6108 u7 7),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2578 49),Z7243,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3688⟩,⟨⟨(R Z985 u84 84),(R Z5340 u84 84),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1815,Z6354,Z1815,Z1815⟩,⟨(R u56 Z2844 56),(R Z7514 u40 40),(R u56 Z2844 56),(R u56 Z2844 56)⟩,(R (R Z4103 u12 12) u48 48)⟩,⟨⟨Z1183,Z5512,Z1183,Z1183⟩,⟨Z2136,Z6534,Z2136,Z2136⟩,⟨Z3105,Z7647,Z3105,Z3105⟩,Z4442⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4530 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5576,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨(R u44 Z2192 44),Z6596,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3211,Z7688,Z3211,Z3211⟩⟩,⟨⟨(R Z297 u72 72),(R Z4973 u12 12),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1415,(R (R Z5745 u32 32) u48 48),Z1415,Z1415⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z7114 u7 7),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3530,(R Z7847 u64 64),Z3530,Z3530⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5116 u14 14) u32 32),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1637,(R Z6156 u7 7),Z1637,Z1637⟩,⟨(R u124 Z2662 124),Z7320,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3799⟩,⟨⟨(R u93 Z1077 93),(R Z5397 u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1906 109),Z6404,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2965,(R (R Z7545 u40 40) u64 64),Z2965,Z2965⟩,(R Z4167 u14 14)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4604 u48 48),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1321,Z5611,Z1321,Z1321⟩,⟨(R u44 Z2244 44),Z6668,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3296 124),(R Z7726 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z459,(R (R Z5006 u12 12) u32 32),Z459,Z459⟩,⟨(R u29 Z1473 29),(R Z5845 u48 48),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2515 113),(R (R Z7146 u7 7) u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3587⟩,⟨⟨Z894,(R (R Z5146 u14 14) u32 32),Z894,Z894⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6204 u40 40),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,(R Z7371 u40 40),Z2768,Z2768⟩,Z3866⟩,⟨⟨Z1125,Z5442,Z1125,Z1125⟩,⟨Z1966,(R Z6448 u64 64),Z1966,Z1966⟩,⟨Z3015,Z7576,Z3015,Z3015⟩,(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4704 u48 48),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1352,(R Z5661 u32 32),Z1352,Z1352⟩,⟨(R u109 Z2320 109),(R Z6951 u40 40),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3335,Z7761,Z3335,Z3335⟩⟩,⟨⟨Z502,(R (R Z5042 u12 12) u48 48),Z502,Z502⟩,⟨(R u93 Z1495 93),(R Z6070 u40 40),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2549 113),Z7215,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3651⟩,⟨⟨Z942,(R (R Z5185 u14 14) u48 48),Z942,Z942⟩,⟨Z1761,Z6260,Z1761,Z1761⟩,⟨(R u56 (R u39 Z2795 39) 56),Z7501,(R u56 (R u39 Z2795 39) 56),(R u56 (R u39 Z2795 39) 56)⟩,(R (R Z4050 u12 12) u14 14)⟩,⟨⟨Z1146,Z5472,Z1146,Z1146⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6486,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u124 Z3083 124),(R Z7622 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩,Z4364⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4919 u12 12) u14 14),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1389,(R Z5711 u32 32),Z1389,Z1389⟩,⟨(R u109 Z2360 109),(R (R Z7060 u7 7) u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3463,(R Z7793 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z547,(R (R Z5087 u14 14) u84 84),Z547,Z547⟩,⟨(R u93 Z1534 93),(R Z6120 u7 7),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2589 49),Z7255,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3726⟩,⟨⟨Z991,(R Z5353 u84 84),Z991,Z991⟩,⟨Z1821,Z6362,Z1821,Z1821⟩,⟨(R (R u56 Z2862 56) u64 64),Z7522,(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩,(R (R Z4126 u14 14) u84 84)⟩,⟨⟨Z1194,Z5520,Z1194,Z1194⟩,⟨(R u44 Z2152 44),Z6546,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7659 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4536 u32 32) u48 48),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1251 u72 72) u120 120),Z5588,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z2205,(R Z6610 u40 40),Z2205,Z2205⟩,⟨(R Z3237 u47 47),(R Z7696 u64 64),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4984 u12 12),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1440,Z5768,Z1440,Z1440⟩,⟨(R u49 Z2494 49),(R Z7124 u7 7),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3538⟩,⟨⟨(R Z720 u80 80),(R (R Z5127 u14 14) u32 32),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1645,(R (R Z6168 u7 7) u64 64),Z1645,Z1645⟩,⟨(R u113 Z2708 113),(R Z7335 u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3827⟩,⟨⟨Z1095,(R Z5407 u84 84),Z1095,Z1095⟩,⟨Z1934,Z6412,Z1934,Z1934⟩,⟨(R u124 Z2973 124),Z7558,(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R (R Z4172 u14 14) u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4620,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1328,Z5623,Z1328,Z1328⟩,⟨(R (R (R u44 (R Z2267 u12 12) 44) u48 48) u60 60),Z6680,(R (R (R u44 (R Z2267 u12 12) 44) u48 48) u60 60),(R (R (R u44 (R Z2267 u12 12) 44) u48 48) u60 60)⟩,⟨(R u124 Z3303 124),Z7735,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R Z483 u12 12),(R Z5012 u12 12),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z5856 u48 48),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2519 113),(R Z7159 u7 7),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3596⟩,⟨⟨Z906,(R (R Z5152 u14 14) u48 48),Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6220,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2778,Z7390,Z2778,Z2778⟩,Z3875⟩,⟨⟨Z1133,Z5452,Z1133,Z1133⟩,⟨Z1971,Z6456,Z1971,Z1971⟩,⟨(R u124 Z3028 124),(R Z7580 u40 40),(R u124 Z3028 124),(R u124 Z3028 124)⟩,(R (R Z4293 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4731,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1356,Z5670,Z1356,Z1356⟩,⟨(R u109 Z2324 109),(R Z6981 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3395,(R Z7770 u40 40),Z3395,Z3395⟩⟩,⟨⟨Z508,(R (R Z5050 u12 12) u48 48),Z508,Z508⟩,⟨(R u93 Z1499 93),Z6082,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2553 113),Z7221,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3675⟩,⟨⟨Z959,(R Z5318 u84 84),Z959,Z959⟩,⟨(R u39 Z1770 39),Z6276,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨Z2828,Z7506,Z2828,Z2828⟩,(R (R Z4078 u12 12) u32 32)⟩,⟨⟨(R Z1169 u7 7),Z5493,(R Z1169 u7 7),(R Z1169 u7 7)⟩,⟨Z2083,(R Z6502 u40 40),Z2083,Z2083⟩,⟨(R u124 Z3091 124),(R Z7631 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩,(R Z4378 u32 32)⟩⟩,⟨⟨⟨Z247,(R (R Z4945 u12 12) u84 84),Z247,Z247⟩,⟨Z1396,(R Z5718 u32 32),Z1396,Z1396⟩,⟨(R u109 Z2364 109),(R Z7084 u7 7),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3488,(R Z7803 u40 40),Z3488,Z3488⟩⟩,⟨⟨(R Z560 u79 79),(R Z5092 u14 14),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R u29 Z1564 29),(R Z6128 u7 7),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2603 113),Z7262,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3733⟩,⟨⟨Z998,(R Z5361 u84 84),Z998,Z998⟩,⟨(R u68 Z1848 68),(R Z6370 u40 40),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R u56 (R Z2866 u40 40) 56) u64 64),Z7529,(R (R u56 (R Z2866 u40 40) 56) u64 64),(R (R u56 (R Z2866 u40 40) 56) u64 64)⟩,(R Z4134 u14 14)⟩,⟨⟨Z1198,Z5530,Z1198,Z1198⟩,⟨Z2171,Z6556,Z2171,Z2171⟩,⟨(R Z3179 u64 64),(R (R Z7666 u40 40) u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩,(R Z4494 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23797 ok23797)
