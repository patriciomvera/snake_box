import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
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
private def s30235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359103) (lf 57349) (lf 57349)) (node (lf 532497) (lf 774702701744472088) (lf 532497) (lf 532497)) (node (lf 141300197728441) (lf 882790748511567884) (lf 141300197728441) (lf 141300197728441)) (node (lf 7986798663) (lf 9002677717688710758412) (lf 7986798663) (lf 7986798663))) (node (node (lf 9739988966106397196292) (lf 100060054863902) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154485291) (lf 1135002771930857502) (lf 3154485291) (lf 3154485291)) (node (lf 15638012041) (lf 137998776008726) (lf 15638012041) (lf 15638012041)) (node (lf 68727329169461) (lf 8707691946493453205524) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 81605370723245044590043142) (lf 1135002774548742190) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12282388627) (lf 1008916278968844360) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 134150821412912) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3219847) (lf 140753058463792) (lf 3219847) (lf 3219847))) (node (node (lf 118207768879251) (lf 819734300642754576) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719529) (lf 8265105215404137693238) (lf 106115288719529) (lf 106115288719529)) (node (lf 8389369933) (lf 1130537662861443182) (lf 8389369933) (lf 8389369933)) (lf 3506491))) (node (node (node (lf 1597579) (lf 774698305241579536) (lf 1597579) (lf 1597579)) (node (lf 10773348927598900822020) (lf 6420241640352802766872) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 46734412161093) (lf 698139315632504846) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257865) (lf 1062926485121531916) (lf 15638257865) (lf 15638257865))) (node (node (lf 110511187370117) (lf 107213927809068) (lf 110511187370117) (lf 110511187370117)) (node (lf 90673421238059478307651596) (lf 1008911876090232862) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601103884) (lf 137999715532836) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7986667575) (lf 828752495148138532) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140957193) (lf 1008906378532118582) (lf 1140957193) (lf 1140957193)) (node (lf 101716973740197) (lf 7527082324569524437036) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653068487) (lf 1130537659237564472) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293453) (lf 9076861034940148318264) (lf 3293453) (lf 3293453))) (node (node (lf 1677910025) (lf 92368641048592) (lf 1677910025) (lf 1677910025)) (node (lf 2056381) (lf 9298122900026426048596) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 9076428662987640897544) (lf 15101321431) (lf 15101321431)) (lf 3260743))) (node (node (node (lf 11074084997) (lf 1008885487811190800) (lf 11074084997) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 7896107267041817853976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 1071941932995690510) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 1153055654421626892) (lf 15906676909) (lf 15906676909))) (node (node (lf 11476787339) (lf 123158389915744) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 1135023662652096542) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322920488879339913230) (lf 140754334023716) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7852597305) (lf 9003074047650059616292) (lf 7852597305) (lf 7852597305))) (node (node (lf 1220629) (lf 1135017065582231619) (lf 1220629) (lf 1220629)) (node (lf 65424767508503) (lf 8264952088618760306734) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510256201) (lf 140750642962500) (lf 6510256201) (lf 6510256201)) (node (lf 3178789) (lf 9076861042636729712710) (lf 3178789) (lf 3178789))) (node (node (lf 101715094462613) (lf 6715425569931664982032) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 137997836484616) (lf 8389140541) (lf 8389140541)) (node (lf 1892547) (lf 1044909887320358920) (lf 1892547) (lf 1892547)) (lf 3359067))) (node (node (node (lf 4764852231) (lf 954852741401444376) (lf 4764852231) (lf 4764852231)) (node (lf 92919941079177) (lf 783720896249823262) (lf 92919941079177) (lf 92919941079177)) (node (lf 7047028807) (lf 882790749048438804) (lf 7047028807) (lf 7047028807)) (node (lf 17248936169) (lf 7305793436785970806798) (lf 17248936169) (lf 17248936169))) (node (node (lf 112711552868493) (lf 954857689941966892) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 1008901985317683246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916691) (lf 1107976778201088038) (lf 14295916691) (lf 14295916691)) (node (lf 9445872513900345000124) (lf 1153055656166457382) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7822230218758660702340) (lf 756688309945827344) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 8265096203806836424750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827019) (lf 1071984265065775208) (lf 1827019) (lf 1827019)) (lf 3457327)) (node (node (lf 2080563215) (lf 7896071233846752313360) (lf 2080563215) (lf 2080563215)) (node (lf 4362592287) (lf 1130538755527983112) (lf 4362592287) (lf 4362592287)) (node (lf 15906709733) (lf 1153052355618258952) (lf 15906709733) (lf 15906709733)) (lf 3309933)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10625756967207314849808) (lf 918817891967811608) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 140750441922748) (lf 1044920335097200652) (lf 140750441922748) (lf 140750441922748)) (node (lf 16577798375) (lf 7305649320498383061004) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740205143287027277830) (lf 109962102112286) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11745452171) (lf 1008905279020367902) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 891797948437413910) (lf 15772262603) (lf 15772262603)) (node (lf 139104664330421) (lf 8560172037099036901396) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 79174434898054) (lf 98966985883700) (lf 79174434898054) (lf 79174434898054)) (node (lf 1482805) (lf 1008922876038611028) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 17181925424) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 1108016358136594480) (lf 3449251) (lf 3449251))) (node (node (lf 118209782145171) (lf 79170071937040) (lf 118209782145171) (lf 118209782145171)) (node (lf 106115288703129) (lf 8265060184905422045248) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101305037) (lf 140754334629998) (lf 15101305037) (lf 15101305037)) (lf 3408193))) (node (node (node (lf 872488965) (lf 878297594512916496) (lf 872488965) (lf 872488965)) (node (lf 99517145063557) (lf 7527046284777389129752) (lf 99517145063557) (lf 99517145063557)) (node (lf 97926681115941660810297348) (lf 747682759824424974) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1049465172316979368) (lf 7305793435686459179020) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110512261177481) (lf 100066833752118) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812884133) (lf 954873077803057182) (lf 130304812884133) (lf 130304812884133)) (node (lf 13758931085) (lf 891802896575283236) (lf 13758931085) (lf 13758931085)) (node (lf 135805928259766) (lf 1062939679261065252) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 79724190736521) (lf 918839882200670272) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460757) (lf 8265006130714777223212) (lf 134702859460757) (lf 134702859460757)) (node (lf 1108007568553951382) (lf 891820488761327684) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277077) (lf 8707755023276515573828) (lf 3277077) (lf 3277077))) (node (node (lf 3825410071) (lf 6420241635954756255760) (lf 3825410071) (lf 3825410071)) (node (lf 2056383) (lf 1130480481410842632) (lf 2056383) (lf 2056383)) (node (lf 17248821469) (lf 7305550239107557474312) (lf 17248821469) (lf 17248821469)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 89620398456856) (lf 13221601413) (lf 13221601413)) (node (lf 100617059377319) (lf 1008889885857792024) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821735768159698950) (lf 1130538755930636302) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139104127590573) (lf 747675606690611214) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1155085) (lf 878297596391964716) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 783720904437121068) (lf 61026049810471) (lf 61026049810471)) (node (lf 1843405) (lf 882796796832153638) (lf 1843405) (lf 1843405)) (node (lf 2072827) (lf 1107976775717486630) (lf 2072827) (lf 2072827))) (node (node (lf 46732801155093) (lf 1135019264605519939) (lf 46732801155093) (lf 46732801155093)) (node (lf 93694038668630720082395158) (lf 7896026214343152943150) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 794697) (lf 1062958374113345606) (lf 794697) (lf 794697)) (node (lf 3309861) (lf 1153052362060709992) (lf 3309861) (lf 3309861))) (node (node (lf 84122707067016) (lf 810727102998806544) (lf 84122707067016) (lf 84122707067016)) (node (lf 499757) (lf 1130511267736879112) (lf 499757) (lf 499757)) (node (lf 1990819) (lf 7305793433487435923464) (lf 1990819) (lf 1990819)) (lf 3490139))) (node (node (node (lf 9597689991) (lf 1008889885857701912) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 918828887084204062) (lf 128104447402121) (lf 128104447402121)) (node (lf 4899512329) (lf 1044920335634071572) (lf 4899512329) (lf 4899512329)) (node (lf 1941737) (lf 9076861011850404134926) (lf 1941737) (lf 1941737))) (node (node (lf 918828891648401546) (lf 1008913530458210348) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416605713) (lf 1008905283852566580) (lf 35737416605713) (lf 35737416605713)) (node (lf 7852433491) (lf 101165472088112) (lf 7852433491) (lf 7852433491)) (node (lf 210014640652350) (lf 1071957873766367280) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 17044108140563) (lf 7084234350616960499728) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653868811560468630) (lf 8265006135112823734324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056403) (lf 1108013062084804712) (lf 2056403) (lf 2056403)) (lf 3244337)) (node (node (lf 253969) (lf 900799095546380304) (lf 253969) (lf 253969)) (node (lf 516151) (lf 698139315498287116) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 6124958620587021942796) (lf 16443613413) (lf 16443613413)) (lf 3375481)))) (node (node (node (node (lf 1335429) (lf 734170311808974864) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 1008889885857398808) (lf 1351843) (lf 1351843)) (node (lf 581699) (lf 1071941932861472780) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 747674507178983436) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499207) (lf 116553870237726) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131661) (lf 954863182198259742) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 1062934734277804054) (lf 1679437) (lf 1679437)) (node (lf 1135041812513849524) (lf 1153055654958497812) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 95667109314694) (lf 1008905279020490804) (lf 95667109314694) (lf 95667109314694)) (node (lf 31339638464533) (lf 6641611587432091074604) (lf 31339638464533) (lf 31339638464533)) (node (lf 5839052823) (lf 1130512370469748792) (lf 5839052823) (lf 5839052823)) (node (lf 3178761) (lf 7305793459875714990136) (lf 3178761) (lf 3178761))) (node (node (lf 963870386017198226) (lf 1134986279256309776) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 833265998702641304) (lf 9298167925027583557696) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 16980353229) (lf 140754334695542) (lf 16980353229) (lf 16980353229)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 864770297789153296) (lf 1409392645) (lf 1409392645)) (node (lf 125905692565637) (lf 783709903281045528) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111478853765) (lf 1130504671069667342) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224444023324234301610) (lf 8560181039900245147660) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7379454313395251101828) (lf 112161461657676) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062944631225090188) (lf 954875276826345502) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 61028197556295) (lf 1062939682415673380) (lf 61028197556295) (lf 61028197556295)) (node (lf 1112522164304265398) (lf 140748494602276) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 79724123619464) (lf 963877535526600768) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002857885867424759956) (lf 8265042159511796252716) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6510272597) (lf 1062957274601717828) (lf 6510272597) (lf 6510272597)) (node (lf 3440925) (lf 8781695121958818873412) (lf 3440925) (lf 3440925))) (node (node (lf 31337759285257) (lf 7527046280379342618640) (lf 31337759285257) (lf 31337759285257)) (node (lf 1400987) (lf 1130484879457419272) (lf 1400987) (lf 1400987)) (node (lf 106994141370981130044981282) (lf 9076437670186895654920) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055))) (node (node (node (lf 7231862348606289805445) (lf 878296495538143256) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 100617059360903) (lf 94569274638366) (lf 100617059360903) (lf 100617059360903)) (node (lf 963880284776317062) (lf 738675560972320788) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449927727) (lf 1044913185855242254) (lf 7449927727) (lf 7449927727))) (node (node (lf 5167521805) (lf 878307491996762156) (lf 5167521805) (lf 5167521805)) (node (lf 91277957943850287122169870) (lf 918828893258481708) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 15101141137) (lf 1044926383417786406) (lf 15101141137) (lf 15101141137)) (node (lf 1711436585663037532) (lf 8560172046994641551398) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 117108257235091) (lf 1008922871206674499) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 8265006131814288850990) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1098987171132375110) (lf 761931) (lf 761931)) (node (lf 3227943) (lf 9076870070726705397868) (lf 3227943) (lf 3227943))) (node (node (lf 101165338624136) (lf 7084369458605781860368) (lf 101165338624136) (lf 101165338624136)) (node (lf 12953559213) (lf 1130531058946473992) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 8560181037701221892104) (lf 7852597349) (lf 7852597349)) (lf 3342691))) (node (node (node (lf 10134610055) (lf 13087604766) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160329) (lf 810743593928343582) (lf 128105521160329) (lf 128105521160329)) (node (lf 128106595147973) (lf 1071941933398343700) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990771) (lf 1153056754067488782) (lf 1990771) (lf 1990771))) (node (node (lf 25840603766799) (lf 900815593925050414) (lf 25840603766799) (lf 25840603766799)) (node (lf 1369129474381430800) (lf 963870387090407478) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 5704818709) (lf 108862053597232) (lf 5704818709) (lf 5704818709)) (node (lf 17249050849) (lf 1062957271447273520) (lf 17249050849) (lf 17249050849))) (node (node (lf 30238650327059) (lf 7822104113566684741648) (lf 30238650327059) (lf 30238650327059)) (node (lf 3825655861) (lf 8265096207105371308084) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 1071986464089030764) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3424565)) (node (node (lf 4362330137) (lf 8265060158517142978576) (lf 4362330137) (lf 4362330137)) (node (lf 12953575607) (lf 738675560435449868) (lf 12953575607) (lf 12953575607)) (node (lf 16443547813) (lf 8559928838321111941132) (lf 16443547813) (lf 16443547813)) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 107212047630352) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 864783497632940056) (lf 1351717) (lf 1351717)) (node (lf 1630403) (lf 1107970729880502284) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 828739301008605196) (lf 15503777959) (lf 15503777959))) (node (node (lf 84122371432581) (lf 123158389325854) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350157) (lf 918839882200645662) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249052438445024641036) (lf 1130538756467507222) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 974963) (lf 8560172038198548529174) (lf 974963) (lf 974963))) (node (node (lf 26939175854093) (lf 954863187500105782) (lf 26939175854093) (lf 26939175854093)) (node (lf 93089501971846011145191444) (lf 7822203208151649861676) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 103367511432038389123694614) (lf 1130533261190987832) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3326217) (lf 1153030368606601272) (lf 3326217) (lf 3326217))) (node (node (lf 1253401) (lf 819747500822282256) (lf 1253401) (lf 1253401)) (node (lf 1564861) (lf 1008918473160114252) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 7231754255613330292744) (lf 6376054815) (lf 6376054815)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 918813493921603600) (lf 4630683653) (lf 4630683653)) (node (lf 8412526037914533249156) (lf 7896026202248525037592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7822338331541218279556) (lf 1130512367651176462) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13429720636300764741676) (lf 8781713105571002810380) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1138699) (lf 116559508168788) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 123151745400862) (lf 1433647) (lf 1433647)) (node (lf 61028197523471) (lf 1098968479434702884) (lf 61028197523471) (lf 61028197523471)) (node (lf 974953) (lf 1153029267752779812) (lf 974953) (lf 974953))) (node (node (lf 5570224147) (lf 918844280247222339) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 9298077842039919706156) (lf 1499191) (lf 1499191)) (node (lf 794711) (lf 1098986071620747332) (lf 794711) (lf 794711)) (node (lf 3359007) (lf 1153052359644790852) (lf 3359007) (lf 3359007))) (node (node (lf 204809) (lf 783705505234534416) (lf 204809) (lf 204809)) (node (lf 1548349) (lf 1130493675550572552) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 738665108900970504) (lf 1876163) (lf 1876163)) (lf 3375445))) (node (node (node (lf 2617319431) (lf 819744752580083736) (lf 2617319431) (lf 2617319431)) (node (lf 8486285992611741450374) (lf 109962437656606) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1646665) (lf 85222083657748) (lf 1646665) (lf 1646665)) (node (lf 131407344877742) (lf 140747018207246) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 95117487743115) (lf 918828892922937388) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071961176664260774) (lf 864786797241565230) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 1071947981182058534) (lf 1728595) (lf 1728595)) (node (lf 14020088509751603462204) (lf 1153049059096592422) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 117110136283269) (lf 1008923977362178134) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 8265060175009817395246) (lf 135801968418983) (lf 135801968418983)) (node (lf 1810643) (lf 140750777180230) (lf 1810643) (lf 1810643)) (node (lf 3375405) (lf 9076897093423981297774) (lf 3375405) (lf 3375405))) (node (node (lf 761877) (lf 7379562399781945344016) (lf 761877) (lf 761877)) (node (lf 16980091053) (lf 1130534357481406472) (lf 16980091053) (lf 16980091053)) (node (lf 7315693605) (lf 1153049057083326472) (lf 7315693605) (lf 7315693605)) (lf 3309929))) (node (node (node (lf 13355901063) (lf 107214061027358) (lf 13355901063) (lf 13355901063)) (node (lf 8560118005452542083208) (lf 95662746484766) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128106595147913) (lf 738675561106538518) (lf 128106595147913) (lf 128106595147913)) (node (lf 2007157) (lf 1153011674492731412) (lf 2007157) (lf 2007157))) (node (node (lf 43433863667727) (lf 107214061289518) (lf 43433863667727) (lf 43433863667727)) (node (lf 7717969971) (lf 1008911880922333248) (lf 7717969971) (lf 7717969971)) (node (lf 117112149942421) (lf 129752774836272) (lf 117112149942421) (lf 117112149942421)) (node (lf 141304157438144) (lf 1062958370958917680) (lf 141304157438144) (lf 141304157438144))) (node (node (lf 84023517438318590189256710) (lf 92368640655376) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3825639449) (lf 7896107283534492270646) (lf 3825639449) (lf 3825639449)) (node (lf 794717) (lf 1108015261108060268) (lf 794717) (lf 794717)) (lf 3359035)) (node (node (lf 6510092319) (lf 8265105194513416765456) (lf 6510092319) (lf 6510092319)) (node (lf 1581121) (lf 85221546786828) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1152999579327774732) (lf 7047274567) (lf 7047274567)) (lf 3441021))))) (node (node (node (node (node (lf 90117) (lf 3383707) (lf 90117) (lf 90117)) (node (lf 794641) (lf 783709901133430808) (lf 794641) (lf 794641)) (node (lf 106115624304824) (lf 1130511268005314572) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798631) (lf 738667307924226060) (lf 7986798631) (lf 7986798631))) (node (node (lf 79791760533807327459983364) (lf 105564055535646) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11745468587) (lf 864790088797028382) (lf 11745468587) (lf 11745468587)) (node (lf 1044945627757707400) (lf 1130504671606538262) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104664576213) (lf 9002839851673342902292) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 96216999387275) (lf 1135014320159031342) (lf 96216999387275) (lf 96216999387275)) (node (lf 16308953267) (lf 1008918477992099916) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 138005084799024) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3260675) (lf 1071986461069115440) (lf 3260675) (lf 3260675))) (node (node (lf 100615582834823) (lf 864770297587548176) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 9298167919530025418806) (lf 106115288719513) (lf 106115288719513)) (node (lf 761933) (lf 1108016360619688046) (lf 761933) (lf 761933)) (lf 3522875))) (node (node (node (lf 1335443) (lf 878296495001272336) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 6641602569237720039448) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115943860034904130) (lf 698140415144149006) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15638257833) (lf 1098955282677366796) (lf 15638257833) (lf 15638257833))) (node (node (lf 110512261111941) (lf 95668787241006) (lf 110512261111941) (lf 110512261111941)) (node (lf 90673421238057828838834188) (lf 1135012667535654942) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758980293) (lf 828752501791981604) (lf 13758980293) (lf 13758980293)) (node (lf 135805995245751) (lf 882795691481890852) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 26939175837705) (lf 1135007172595253302) (lf 26939175837705) (lf 26939175837705)) (node (lf 101716973625493) (lf 8264952087519248678956) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116066455) (lf 1130538758749208632) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162383) (lf 9003083065844430651448) (lf 3162383) (lf 3162383))) (node (node (lf 204823) (lf 963862688898400272) (lf 204823) (lf 204823)) (node (lf 1564851) (lf 9298167936022699835476) (lf 1564851) (lf 1564851)) (node (lf 1843297) (lf 1152998479547695112) (lf 1843297) (lf 1843297)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 1008913528579162128) (lf 13221568645) (lf 13221568645)) (node (lf 10847144912193109418018) (lf 8265042148516679974936) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 47834058006599) (lf 1130534357884059662) (lf 47834058006599) (lf 47834058006599)) (node (lf 16980484301) (lf 1153056753933271052) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624270987) (lf 138549740724348) (lf 13624270987) (lf 13624270987)) (node (lf 34637904994319) (lf 1008923970718318622) (lf 34637904994319) (lf 34637904994319)) (node (lf 15101173961) (lf 91269867372582) (lf 15101173961) (lf 15101173961)) (node (lf 958521) (lf 9076861023945032040484) (lf 958521) (lf 958521))) (node (node (lf 1677893651) (lf 963882476215304259) (lf 1677893651) (lf 1677893651)) (node (lf 30239992635415) (lf 7084369475098456277038) (lf 30239992635415) (lf 30239992635415)) (node (lf 794709) (lf 140754334285892) (lf 794709) (lf 794709)) (node (lf 3195173) (lf 1153051260267364422) (lf 3195173) (lf 3195173))) (node (node (lf 101715094462601) (lf 7084360451406527102992) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074925) (lf 828747552714588168) (lf 4094074925) (lf 4094074925)) (node (lf 1892515) (lf 1062924286098276360) (lf 1892515) (lf 1892515)) (lf 3391835))) (node (node (node (lf 2617434119) (lf 954870333587488792) (lf 2617434119) (lf 2617434119)) (node (lf 128104447402149) (lf 819749693805658142) (lf 128104447402149) (lf 128104447402149)) (node (lf 4899528713) (lf 1130511268542185492) (lf 4899528713) (lf 4899528713)) (node (lf 1958121) (lf 8560172033800502018062) (lf 1958121) (lf 1958121))) (node (node (lf 774698310208405636) (lf 963864889196724268) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416622125) (lf 819754099502661684) (lf 35737416622125) (lf 35737416622125)) (node (lf 16309215443) (lf 1130538757541249062) (lf 16309215443) (lf 16309215443)) (node (lf 9445872513899808129212) (lf 891813885987192880) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 954862087049461892) (lf 6346364587667236257808) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653869361651925142) (lf 8265105211006091182126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056415) (lf 1130534363923857512) (lf 2056415) (lf 2056415)) (lf 3522863)) (node (node (lf 4228112399) (lf 8265006115321614434320) (lf 4228112399) (lf 4228112399)) (node (lf 532543) (lf 140747891343368) (lf 532543) (lf 532543)) (node (lf 16443580645) (lf 1153055654153191432) (lf 16443580645) (lf 16443580645)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 83568118448152) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 1130531059214909452) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638257863) (lf 8707601870102859120652) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740205143287027277828) (lf 109955995164702) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 15771984011) (lf 900819985864507422) (lf 15771984011) (lf 15771984011)) (node (lf 13758980235) (lf 1130512368188047382) (lf 13758980235) (lf 13758980235)) (node (lf 134705544077493) (lf 8560181044298291658772) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 783705509597364358) (lf 954862087988478004) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 31339638579237) (lf 1135023665605214292) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269653250196) (lf 882806692436803640) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3482023) (lf 140753461166128) (lf 3482023) (lf 3482023))) (node (node (lf 118209782145159) (lf 954842291477135376) (lf 118209782145159) (lf 118209782145159)) (node (lf 101716973658265) (lf 1008911876090347584) (lf 101716973658265) (lf 101716973658265)) (node (lf 16980386013) (lf 140753864188020) (lf 16980386013) (lf 16980386013)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 810737552788455440) (lf 1409359877) (lf 1409359877)) (node (lf 125906229469349) (lf 8264916047727113371672) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681115943859833552900) (lf 1130494775464869902) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449976939) (lf 8560172032700990390284) (lf 7449976939) (lf 7449976939))) (node (node (lf 110512261243017) (lf 107215269986368) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 963880277192015902) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906480269) (lf 1130512369127571492) (lf 15906480269) (lf 15906480269)) (node (lf 135805928128694) (lf 1071946878650023972) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 9731956877) (lf 107215269249088) (lf 9731956877) (lf 9731956877)) (node (lf 134702322458773) (lf 7527172396562072010796) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108003719927611542) (lf 1130512371275055172) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277079) (lf 8781541999571487998020) (lf 3277079) (lf 3277079))) (node (node (lf 1677893641) (lf 6641602564839673528336) (lf 1677893641) (lf 1677893641)) (node (lf 1466539) (lf 698136016694919176) (lf 1466539) (lf 1466539)) (node (lf 140752589668572) (lf 8559928836122088685576) (lf 140752589668572) (lf 140752589668572)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 83567380250648) (lf 11074183301) (lf 11074183301)) (node (lf 96218610196615) (lf 8265096191712208519192) (lf 96218610196615) (lf 96218610196615)) (node (lf 127008023060679) (lf 140747891392526) (lf 127008023060679) (lf 127008023060679)) (node (lf 9298226494919463764140) (lf 1153012773601722382) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 3020005387) (lf 810742501865848876) (lf 3020005387) (lf 3020005387)) (node (lf 34637770711055) (lf 810742502201393196) (lf 34637770711055) (lf 34637770711055)) (node (lf 15101173905) (lf 1130511269750145062) (lf 15101173905) (lf 15101173905)) (node (lf 2056435) (lf 140748628820006) (lf 2056435) (lf 2056435))) (node (node (lf 5704687637) (lf 117653516173379) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407855654) (lf 8264961095818015064110) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794649) (lf 1130533262130511942) (lf 794649) (lf 794649)) (node (lf 3326245) (lf 9076897090125446414440) (lf 3326245) (lf 3326245))) (node (node (lf 101165338640532) (lf 7896017190651223769104) (lf 101165338640532) (lf 101165338640532)) (node (lf 8389107757) (lf 891797947497889800) (lf 8389107757) (lf 8389107757)) (node (lf 8929278100447367282850) (lf 8560172030501967134728) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3318163))) (node (node (node (lf 10134560903) (lf 1008913529116033048) (lf 10134560903) (lf 10134560903)) (node (lf 101716168319113) (lf 954857684640038942) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729259970569) (lf 1130531059751780372) (lf 57729259970569) (lf 57729259970569)) (node (lf 2105581) (lf 9076870019049658892302) (lf 2105581) (lf 2105581))) (node (node (lf 918828891447050372) (lf 1135001675037114412) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132681342992) (lf 1135006073419169844) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5704933397) (lf 138001057775664) (lf 5704933397) (lf 5704933397)) (node (lf 210014640521278) (lf 1098979471933243440) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 30238650343447) (lf 7379382255796850196496) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 8265042163909842763828) (lf 1515577) (lf 1515577)) (node (lf 1728667) (lf 1130538761970434152) (lf 1728667) (lf 1728667)) (lf 3309873)) (node (node (lf 532511) (lf 7822320286348798918672) (lf 532511) (lf 532511)) (node (lf 4228243487) (lf 1130484879725854732) (lf 4228243487) (lf 4228243487)) (node (lf 15906676933) (lf 639588116121894924) (lf 15906676933) (lf 15906676933)) (lf 3424633)))) (node (node (node (node (lf 1597573) (lf 878285499884830736) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 1134990677302820888) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 1130534357749841932) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 7305658327697637818380) (lf 16040911015) (lf 16040911015))) (node (node (lf 92919001325703) (lf 117653516083230) (lf 92919001325703) (lf 92919001325703)) (node (lf 59926672416811) (lf 963870381587218462) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 1071941933532561430) (lf 42336231399437) (lf 42336231399437)) (node (lf 1103514964915290292) (lf 738672805482364950) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1187857) (lf 1135006073083625524) (lf 1187857) (lf 1187857)) (node (lf 64325255864357) (lf 7084333445201925619756) (lf 64325255864357) (lf 64325255864357)) (node (lf 7986667543) (lf 1044936279022436408) (lf 7986667543) (lf 7986667543)) (node (lf 3211529) (lf 8560172056890246201400) (lf 3211529) (lf 3211529))) (node (node (lf 7896026202252887867526) (lf 774711504548495376) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 516139) (lf 8265096218100487585864) (lf 516139) (lf 516139)) (node (lf 794719) (lf 5239505895649074839560) (lf 794719) (lf 794719)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 878307490117713936) (lf 2483134469) (lf 2483134469)) (node (lf 6641602578041397330052) (lf 8264925054926368129048) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907571875973) (lf 882790748645785614) (lf 125907571875973) (lf 125907571875973)) (node (lf 1941613) (lf 8707754992490189996044) (lf 1941613) (lf 1941613))) (node (node (lf 7379454317793297612932) (lf 112163273637964) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062952877763674252) (lf 1008918473160097822) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 43435743043599) (lf 1130533259848810532) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986913385) (lf 8707691955289546227748) (lf 7986913385) (lf 7986913385))) (node (node (lf 1204243) (lf 1008911880586788928) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 918828887218683948) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5839167561) (lf 1130533261996294212) (lf 5839167561) (lf 5839167561)) (node (lf 3473693) (lf 1153049061109858372) (lf 3473693) (lf 3473693))) (node (node (lf 1677893641) (lf 6715398548333900709904) (lf 1677893641) (lf 1677893641)) (node (lf 2056363) (lf 698140414741495816) (lf 2056363) (lf 2056363)) (node (lf 1892581) (lf 1152999579059339272) (lf 1892581) (lf 1892581)) (lf 3408207))) (node (node (node (lf 1105927) (lf 783715955561054232) (lf 1105927) (lf 1105927)) (node (lf 127005875364007) (lf 95668786282526) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035937878814244998) (lf 1130493676355878932) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449731119) (lf 1062927584633159694) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217707533) (lf 900814494413422636) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957943849737030778894) (lf 94569274916908) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1646737) (lf 1130531060959739942) (lf 1646737) (lf 1646737)) (node (lf 1711436585663037500) (lf 1153029267886997542) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 99516071190661) (lf 1008922877850550356) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107859607) (lf 900815588220796974) (lf 101717107859607) (lf 101717107859607)) (node (lf 778315) (lf 1130537660177088582) (lf 778315) (lf 778315)) (node (lf 3260711) (lf 9076897092324469669996) (lf 3260711) (lf 3260711))) (node (node (lf 1269907) (lf 7379517363785671557136) (lf 1269907) (lf 1269907)) (node (lf 16980123837) (lf 1062934733338279944) (lf 16980123837) (lf 16980123837)) (node (lf 7047258181) (lf 8707754990291166740488) (lf 7047258181) (lf 7047258181)) (lf 3178857))) (node (node (node (lf 11208351879) (lf 94568939094046) (lf 11208351879) (lf 11208351879)) (node (lf 828755251310133384) (lf 819750793317302302) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 1130534358286712852) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577896691) (lf 738671705970737172) (lf 16577896691) (lf 16577896691))) (node (node (lf 43432789811215) (lf 900827139535339566) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369129474381414416) (lf 1008906383364194358) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 64327135043605) (lf 138001997414448) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249050817) (lf 1098986069003108400) (lf 17249050817) (lf 17249050817))) (node (node (lf 47832446984211) (lf 7895891089861657165840) (lf 47832446984211) (lf 47832446984211)) (node (lf 4362543159) (lf 8265105214304626065460) (lf 4362543159) (lf 4362543159)) (node (lf 1810525) (lf 1130534364192292972) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 6509813785) (lf 1134986279256702992) (lf 6509813785) (lf 6509813785)) (node (lf 12953575599) (lf 1130493675819008012) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 8707502790911056789516) (lf 15369543845) (lf 15369543845)) (lf 3375485)))) (node (node (node (node (lf 1597575) (lf 92369916657680) (lf 1597575) (lf 1597575)) (node (lf 10773132750418740527108) (lf 900812294651969560) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1663171) (lf 1130538755796418572) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 882782497342357516) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92918464454789) (lf 138549404860446) (lf 92918464454789) (lf 92918464454789)) (node (lf 59926672416781) (lf 105558351282206) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124496039062568972) (lf 140754333909014) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 974935) (lf 9076861016248450646038) (lf 974935) (lf 974935))) (node (node (lf 1140973577) (lf 963870386754863158) (lf 1140973577) (lf 1140973577)) (node (lf 93091568025198314593337380) (lf 8264925065921484406828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804116164807) (lf 1071957876786708536) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178765) (lf 9003056044246666379320) (lf 3178765) (lf 3178765))) (node (node (lf 1677910037) (lf 864783497096069136) (lf 1677910037) (lf 1677910037)) (node (lf 1548467) (lf 9298167931624653324364) (lf 1548467) (lf 1548467)) (node (lf 778319) (lf 7305541231908302716936) (lf 778319) (lf 778319)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 918841536031588368) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113556504708) (lf 8264961083723387158552) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1044920335231418382) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980484331) (lf 9076861010750892507148) (lf 16980484331) (lf 16980484331))) (node (node (lf 1006739467) (lf 116561320149076) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 138546787237918) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920488879339946054) (lf 1130537657895387172) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7986815033) (lf 8560181053094384680996) (lf 7986815033) (lf 7986815033))) (node (node (lf 10134659219) (lf 918844288233209928) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796951) (lf 1008900880974069804) (lf 31339772796951) (lf 31339772796951)) (node (lf 712777) (lf 1130537660042870852) (lf 712777) (lf 712777)) (node (lf 3408159) (lf 8707908146763358076998) (lf 3408159) (lf 3408159))) (node (node (lf 466969) (lf 7822203192758487072784) (lf 466969) (lf 466969)) (node (lf 4362575925) (lf 747682759421771784) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 1153011673687425032) (lf 1876131) (lf 1876131)) (lf 3424599))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 4764803079) (lf 4764803079)) (node (lf 8486322021408760414342) (lf 116559507521566) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899528773) (lf 137998641790996) (lf 4899528773) (lf 4899528773)) (node (lf 16040960233) (lf 7231952417295469838350) (lf 16040960233) (lf 16040960233))) (node (node (lf 112711552835723) (lf 918841537910636588) (lf 112711552835723) (lf 112711552835723)) (node (lf 1071952929991475342) (lf 900815594260594734) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 1130534359494672422) (lf 5839167571) (lf 5839167571)) (node (lf 141304224719085) (lf 9076861025044543668262) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 810731505810817156) (lf 1135030262339436640) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322663) (lf 963865983540903982) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056413) (lf 140754334302278) (lf 2056413) (lf 2056413)) (node (lf 3391789) (lf 1153055660998295662) (lf 3391789) (lf 3391789))) (node (node (lf 499725) (lf 7527136352371890192400) (lf 499725) (lf 499725)) (node (lf 1564735) (lf 1098963530357309448) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 9003074032256896827400) (lf 7852564549) (lf 7852564549)) (lf 3342697))) (node (node (node (lf 13356032135) (lf 98966985670686) (lf 13356032135) (lf 13356032135)) (node (lf 1044936279962468488) (lf 954858784151683102) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638012101) (lf 747682760361295894) (lf 15638012101) (lf 15638012101)) (node (lf 8389566549) (lf 1062930883168043028) (lf 8389566549) (lf 8389566549))) (node (node (lf 81604190059559036492267526) (lf 954858789453594670) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12282405043) (lf 109962437705800) (lf 12282405043) (lf 12282405043)) (node (lf 134705007206597) (lf 138004547862576) (lf 134705007206597) (lf 134705007206597)) (node (lf 3162371) (lf 140750776483888) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546404981246148614) (lf 774698303697960976) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 106115288719541) (lf 8265042165009354391606) (lf 106115288719541) (lf 106115288719541)) (node (lf 6241820749) (lf 1130538762238869612) (lf 6241820749) (lf 6241820749)) (lf 3391803)) (node (node (lf 204817) (lf 9298122862643030704144) (lf 204817) (lf 204817)) (node (lf 4362543153) (lf 137998104920076) (lf 4362543153) (lf 4362543153)) (node (lf 7047274535) (lf 6051198665889813790732) (lf 7047274535) (lf 7047274535)) (lf 3473789))))) (node (node (node (node (node (lf 155655) (lf 3408255) (lf 155655) (lf 155655)) (node (lf 794689) (lf 864774695634059288) (lf 794689) (lf 794689)) (node (lf 1153027620231151800) (lf 891797947766325260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 6789140486433576091660) (lf 6912794663) (lf 6912794663))) (node (node (lf 9740205138888510980100) (lf 105557613084702) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 900818886352863262) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 882790749182656534) (lf 5302231115) (lf 5302231115)) (node (lf 139104664576181) (lf 9076626827968315326484) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 96216999387271) (lf 819754099167117364) (lf 96216999387271) (lf 96216999387271)) (node (lf 16308920467) (lf 123156577386574) (lf 16308920467) (lf 16308920467)) (node (lf 1098999269653364884) (lf 135250333057072) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293443) (lf 1099008059235991600) (lf 3293443) (lf 3293443))) (node (node (lf 118207768879239) (lf 900799095143383056) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107875993) (lf 7896107289032050409536) (lf 101717107875993) (lf 101717107875993)) (node (lf 1024093) (lf 1130538762373087342) (lf 1024093) (lf 1024093)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 783715955024183312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95119098552453) (lf 7084324427007554584600) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926090784102505085681668) (lf 1130485979371716622) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638241449) (lf 140746883989516) (lf 15638241449) (lf 15638241449))) (node (node (lf 92919001391241) (lf 107214062026798) (lf 92919001391241) (lf 92919001391241)) (node (lf 130303739125925) (lf 918844280247222302) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980237) (lf 1130504672546062372) (lf 13758980237) (lf 13758980237)) (node (lf 135805189939383) (lf 891802890870849572) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 3288473613) (lf 900825483422752832) (lf 3288473613) (lf 3288473613)) (node (lf 134702591025317) (lf 7527091331768779194412) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568553951430) (lf 140749837656120) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244303) (lf 9076897063737167347768) (lf 3244303) (lf 3244303))) (node (node (lf 31337759301641) (lf 1008898685172187152) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564843) (lf 9298167937122211463254) (lf 1564843) (lf 1564843)) (node (lf 794719) (lf 639585917098639368) (lf 794719) (lf 794719)) (lf 3342663))) (node (node (node (lf 10000375941) (lf 1134996725959720976) (lf 10000375941) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 7896125281440327368728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98531217785703672605851654) (lf 1098963530759962638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16980484269) (lf 675618012652552206) (lf 16980484269) (lf 16980484269))) (node (node (lf 13624500363) (lf 783720904101576748) (lf 13624500363) (lf 13624500363)) (node (lf 61026184060943) (lf 1135024762163740702) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679561) (lf 137999849750566) (lf 1679561) (lf 1679561)) (node (lf 860217) (lf 1153055656032239652) (lf 860217) (lf 860217))) (node (node (lf 3556974613) (lf 1008918477656555596) (lf 3556974613) (lf 3556974613)) (node (lf 65424633258023) (lf 7379517380278345973806) (lf 65424633258023) (lf 65424633258023)) (node (lf 696393) (lf 1044943975603830854) (lf 696393) (lf 696393)) (node (lf 3227941) (lf 1153052359779008582) (lf 3227941) (lf 3227941))) (node (node (lf 101715094446217) (lf 7379508356586416799760) (lf 101715094446217) (lf 101715094446217)) (node (lf 499765) (lf 1130504670667014152) (lf 499765) (lf 499765)) (node (lf 1990891) (lf 140746615554056) (lf 1990891) (lf 1990891)) (lf 3440987))) (node (node (node (lf 4764917767) (lf 963859940656201752) (lf 4764917767) (lf 4764917767)) (node (lf 101716168335497) (lf 864785690750451742) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729259986953) (lf 891797948303196180) (lf 57729259986953) (lf 57729259986953)) (node (lf 2105583) (lf 8560181040999756775438) (lf 2105583) (lf 2105583))) (node (node (lf 918813498284261508) (lf 963864884029186092) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941189365777) (lf 864790095776448564) (lf 26941189365777) (lf 26941189365777)) (node (lf 14430134419) (lf 140748629696550) (lf 14430134419) (lf 14430134419)) (node (lf 9335178535360133824700) (lf 1044936275599491120) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 954862087250813060) (lf 6420151563962208682000) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 9076626847213796245654) (lf 9298167915131978907694) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826971) (lf 1099005862830047336) (lf 1826971) (lf 1826971)) (lf 3178801)) (node (node (lf 10551960982613777367054) (lf 9298023783451228373008) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4228309039) (lf 140754333794312) (lf 4228309039) (lf 4228309039)) (node (lf 15638241477) (lf 5534662810227242549260) (lf 15638241477) (lf 15638241477)) (lf 3482023)))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 954846689523646488) (lf 319523) (lf 319523)) (node (lf 140750441906360) (lf 1062934733606715404) (lf 140750441906360) (lf 140750441906360)) (node (lf 15638257831) (lf 9002749775282748817420) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432583) (lf 112155286855710) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417261) (lf 918834384642424862) (lf 1417261) (lf 1417261)) (node (lf 15772246155) (lf 1044920335768289302) (lf 15772246155) (lf 15772246155)) (node (lf 1135041812513980628) (lf 9003074038853966594068) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 95667176464522) (lf 963869287243235380) (lf 95667176464522) (lf 95667176464522)) (node (lf 31339638579221) (lf 1008923975550238806) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 1130511270958104632) (lf 1761367) (lf 1761367)) (node (lf 3514795) (lf 1108019656671526960) (lf 3514795) (lf 3514795))) (node (node (lf 819738705199775878) (lf 963849490866094096) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115288604825) (lf 8265096213702441074752) (lf 106115288604825) (lf 106115288604825)) (node (lf 14832804045) (lf 140754334679156) (lf 14832804045) (lf 14832804045)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 819744752043212816) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 6715398552731947221016) (lf 99517413499013) (lf 99517413499013)) (node (lf 117111747322053) (lf 85221681004558) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040960235) (lf 8707745985290935238668) (lf 16040960235) (lf 16040960235))) (node (node (lf 6198790635083801870468) (lf 109962438402120) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 846771849111306380) (lf 1008916274136809502) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886822541) (lf 1044925283906158628) (lf 130305886822541) (lf 130305886822541)) (node (lf 1112522164304265398) (lf 1098968476816900132) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731956873) (lf 954870336271843392) (lf 9731956873) (lf 9731956873)) (node (lf 6936804533563976614036) (lf 900814488709169196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553853078) (lf 1044942876092203076) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3375389) (lf 1153030369411907652) (lf 3375389) (lf 3375389))) (node (node (lf 3825410069) (lf 7084324422609508073488) (lf 3825410069) (lf 3825410069)) (node (lf 1466523) (lf 1130481580922486792) (lf 1466523) (lf 1466523)) (node (lf 843877) (lf 8707502788712033533960) (lf 843877) (lf 843877)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 92369916723224) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 8265105198911463276568) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 140754333843470) (lf 118210990497927) (lf 118210990497927)) (node (lf 1957999) (lf 882783596853985294) (lf 1957999) (lf 1957999))) (node (node (lf 5167489035) (lf 810742495423397932) (lf 5167489035) (lf 5167489035)) (node (lf 61026049777679) (lf 864785697729937452) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679505) (lf 891803996086911014) (lf 1679505) (lf 1679505)) (node (lf 2056427) (lf 9002839861568947552294) (lf 2056427) (lf 2056427))) (node (node (lf 83418980840614172431630340) (lf 123151745400899) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 7379562416274619760686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 598041) (lf 1071965573368102982) (lf 598041) (lf 598041)) (node (lf 3162407) (lf 1153055660595642472) (lf 3162407) (lf 3162407))) (node (node (lf 828746454143238280) (lf 8264952072126085890064) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1024061) (lf 1130512367248523272) (lf 1024061) (lf 1024061)) (node (lf 1876069) (lf 8707745983091911983112) (lf 1876069) (lf 1876069)) (lf 3514795))) (node (node (node (lf 11208302727) (lf 1134996726496591896) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160357) (lf 1008900880973791262) (lf 128105521160357) (lf 128105521160357)) (node (lf 7047028745) (lf 1062934734143586324) (lf 7047028745) (lf 7047028745)) (node (lf 2105577) (lf 1153052356020912142) (lf 2105577) (lf 2105577))) (node (node (lf 918828891648401540) (lf 810743601377476654) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474381430828) (lf 864791195288076342) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 6241820741) (lf 107762541953072) (lf 6241820741) (lf 6241820741)) (node (lf 210014103650366) (lf 891820483057057840) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 47830836387863) (lf 7526956208386795044880) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 8265060178308352278580) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 140753058881640) (lf 2056395) (lf 2056395)) (lf 3375413)) (node (node (lf 794655) (lf 7896107262643771342864) (lf 794655) (lf 794655)) (node (lf 516143) (lf 698140415009931276) (lf 516143) (lf 516143)) (node (lf 15906676901) (lf 7231763265011608305676) (lf 15906676901) (lf 15906676901)) (lf 3449251)))) (node (node (node (node (lf 1138823) (lf 89619861585936) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 774711505085366296) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 1098963530625744908) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 8707610877302113878028) (lf 16577781959) (lf 16577781959))) (node (node (lf 110511187370119) (lf 123156241842206) (lf 110511187370119) (lf 110511187370119)) (node (lf 26941055082509) (lf 1008906378532012062) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 1130534358420930582) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135041811574325428) (lf 9076545764274534137878) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 9346855575561) (lf 900827140072210486) (lf 9346855575561) (lf 9346855575561)) (node (lf 64325255864341) (lf 7527055302971760164908) (lf 64325255864341) (lf 64325255864341)) (node (lf 47834326425623) (lf 1130531062167699512) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 1153029269094957112) (lf 3227913) (lf 3227913))) (node (node (lf 963870386017198214) (lf 783718703803252752) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 417835) (lf 8265105225299742343240) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 5534653800828964536328) (lf 6376054863) (lf 6376054863)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 900809545336029200) (lf 4630618117) (lf 4630618117)) (node (lf 8412526040113757855906) (lf 7084360455804573614104) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 125908377247941) (lf 1130511268139532302) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930162339885) (lf 1153030365653811212) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 7379454317793767399558) (lf 11275624526) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 8707709974640019669132) (lf 1135019264605519902) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 61029271330887) (lf 1071946881670430756) (lf 61029271330887) (lf 61029271330887)) (node (lf 974965) (lf 9002839860469435924516) (lf 974965) (lf 974965))) (node (node (lf 1543675923) (lf 1008911876090257472) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7822338316140471222316) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 712789) (lf 1071964473856475204) (lf 712789) (lf 712789)) (node (lf 3490077) (lf 9076861041537218084932) (lf 3490077) (lf 3490077))) (node (node (lf 3825410069) (lf 7084333429808762830864) (lf 3825410069) (lf 3825410069)) (node (lf 2056347) (lf 1130485978969063432) (lf 2056347) (lf 2056347)) (node (lf 1925349) (lf 8707529810309797806088) (lf 1925349) (lf 1925349)) (lf 3457359))) (node (node (node (lf 1006706695) (lf 878297595049787416) (lf 1006706695) (lf 1006706695)) (node (lf 6715398561535624495238) (lf 100066832859166) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 747682760227078164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 1098956382188994574) (lf 16040943791) (lf 16040943791))) (node (node (lf 5167751181) (lf 900814488306475052) (lf 5167751181) (lf 5167751181)) (node (lf 131403384938639) (lf 1008900885806055468) (lf 131403384938639) (lf 131403384938639)) (node (lf 1843345) (lf 1062940781927301158) (lf 1843345) (lf 1843345)) (node (lf 1711436585662906428) (lf 8560181054193896308774) (lf 1711436585662906428) (lf 1711436585662906428))) (node (node (lf 117108257235077) (lf 1135023665269669972) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 7822320302841473335342) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154291384394) (lf 1107994370387132486) (lf 1558297154291384394) (lf 1558297154291384394)) (node (lf 3309863) (lf 1153055660864077932) (lf 3309863) (lf 3309863))) (node (node (lf 1269899) (lf 7896026197850478526480) (lf 1269899) (lf 1269899)) (node (lf 12685058221) (lf 1130533257969762312) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 1153030365385375752) (lf 7047258149) (lf 7047258149)) (lf 3211625))) (node (node (node (lf 13355835527) (lf 107213926793246) (lf 13355835527) (lf 13355835527)) (node (lf 1044936279962468516) (lf 864786790262095902) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638012103) (lf 1130537656821645332) (lf 15638012103) (lf 15638012103)) (node (lf 16577880275) (lf 8707601874500905631764) (lf 16577880275) (lf 16577880275))) (node (node (lf 43433863553039) (lf 918829992434565166) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 900825489865244736) (lf 1466419) (lf 1466419)) (node (lf 102762974726246480931749908) (lf 127553751547952) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141304224555201) (lf 140750642249776) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 30238650327047) (lf 8264825971336519286800) (lf 30238650327047) (lf 30238650327047)) (node (lf 3825655833) (lf 9298167918430513791028) (lf 3825655833) (lf 3825655833)) (node (lf 6510321741) (lf 1099008061853302892) (lf 6510321741) (lf 6510321741)) (lf 3408183)) (node (node (lf 4362330129) (lf 7896161305839299887120) (lf 4362330129) (lf 4362330129)) (node (lf 12819292335) (lf 747682759690207244) (lf 12819292335) (lf 12819292335)) (node (lf 1892455) (lf 8781289767206029213708) (lf 1892455) (lf 1892455)) (lf 3391869)))) (node (node (node (node (lf 1204363) (lf 107213659176976) (lf 1204363) (lf 1204363)) (node (lf 10773348927599370608674) (lf 954855490180513816) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1728707) (lf 140747891376140) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 891789696731316236) (lf 1908841) (lf 1908841))) (node (node (lf 110510650499205) (lf 138546787147806) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 954868679756480542) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285601153036) (lf 747687708499165220) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 974903) (lf 1153056754604359702) (lf 974903) (lf 974903))) (node (node (lf 26939175854089) (lf 963877534855512118) (lf 26939175854089) (lf 26939175854089)) (node (lf 93091568025198314593337364) (lf 9297942734051098345516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 118211661586583) (lf 1130534360702631992) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 9076843020541638803512) (lf 3195149) (lf 3195149))) (node (node (lf 13745439023113) (lf 900812294115098640) (lf 13745439023113) (lf 13745439023113)) (node (lf 1548459) (lf 1008923970718318670) (lf 1548459) (lf 1548459)) (node (lf 6375989279) (lf 8707493781512778776584) (lf 6375989279) (lf 6375989279)) (lf 3211591))) (node (node (node (lf 9463472261) (lf 79170072240144) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 7379562404179991855128) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 1130531059349127182) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726061) (lf 1153051256375050252) (lf 15906726061) (lf 15906726061))) (node (node (lf 9597722763) (lf 117659019796566) (lf 9597722763) (lf 9597722763)) (node (lf 26941189349391) (lf 963886874261880862) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322848423038629232654) (lf 1107975678689460260) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 974905) (lf 8707755005684329529380) (lf 974905) (lf 974905))) (node (node (lf 14161191059) (lf 963880284506996808) (lf 14161191059) (lf 14161191059)) (node (lf 31339772698647) (lf 9298167914032467279916) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839069209) (lf 1107993270875504708) (lf 5839069209) (lf 5839069209)) (node (lf 3490079) (lf 8781695123058330501190) (lf 3490079) (lf 3490079))) (node (node (lf 3825410057) (lf 7895990169053459496976) (lf 3825410057) (lf 3825410057)) (node (lf 4362575917) (lf 1130494775062216712) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 8707610875103090622472) (lf 1925351) (lf 1925351)) (lf 3178841))) (node (node (node (lf 1543626759) (lf 900809545872900120) (lf 1543626759) (lf 1543626759)) (node (lf 8486322024707295297670) (lf 117659019165726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729259987013) (lf 828747553519894548) (lf 57729259987013) (lf 57729259987013)) (node (lf 17248936173) (lf 8560117990604973473806) (lf 17248936173) (lf 17248936173))) (node (node (lf 95117487743109) (lf 94568939372588) (lf 95117487743109) (lf 95117487743109)) (node (lf 1071961176664260750) (lf 95668786544686) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14430150867) (lf 1098969578946330662) (lf 14430150867) (lf 14430150867)) (node (lf 9445872513900345131228) (lf 1153052357631524902) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 954846693886673028) (lf 1135030259721961539) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135801968320663) (lf 1008901980485697582) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810587) (lf 1062977065811017832) (lf 1810587) (lf 1810587)) (node (lf 3457325) (lf 1153056760912593012) (lf 3457325) (lf 3457325))) (node (node (lf 761869) (lf 864770298527350800) (lf 761869) (lf 761869)) (node (lf 4362592311) (lf 1130537656016338952) (lf 4362592311) (lf 4362592311)) (node (lf 7852564517) (lf 9076861008551869251592) (lf 7852564517) (lf 7852564517)) (lf 3195245))) (node (node (node (lf 1122313) (lf 98960543219742) (lf 1122313) (lf 1122313)) (node (lf 1044936279962452104) (lf 963865983540641822) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13490495625) (lf 1130494776001740822) (lf 13490495625) (lf 13490495625)) (node (lf 8389566517) (lf 1098959680723877908) (lf 8389566517) (lf 8389566517))) (node (node (lf 81605370651179753903570950) (lf 963865983540813870) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170899) (lf 954873083440300104) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 130852286480432) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 1062977062656868400) (lf 3187075) (lf 3187075))) (node (node (lf 84023517546408279848181766) (lf 783705503086919696) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107974313) (lf 8265060179407863906358) (lf 101717107974313) (lf 101717107974313)) (node (lf 8389369941) (lf 140754334613612) (lf 8389369941) (lf 8389369941)) (lf 3440955)) (node (node (lf 532505) (lf 9298167898639304491024) (lf 532505) (lf 532505)) (node (lf 11806208975238779568176) (lf 828747552983023628) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7449927751) (lf 7305577262904345001996) (lf 7449927751) (lf 7449927751)) (lf 3506557))))) (node (node (node (node (node (lf 548871) (lf 3441023) (lf 548871) (lf 548871)) (node (lf 6510092305) (lf 900803493189894168) (lf 6510092305) (lf 6510092305)) (node (lf 1153027620231151800) (lf 1130512367516958732) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040927463) (lf 7231862344203410636812) (lf 16040927463) (lf 16040927463))) (node (node (lf 9740205143286557491204) (lf 107215269134366) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 954862082686615582) (lf 15772000427) (lf 15772000427)) (node (lf 5302214667) (lf 1130511268676403222) (lf 5302214667) (lf 5302214667)) (node (lf 139104664461525) (lf 7305793440084505690132) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 783705509597364358) (lf 918833290969448500) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 963886879764824148) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098995421161226388) (lf 138005219033136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3350935) (lf 1108015258624950320) (lf 3350935) (lf 3350935))) (node (node (lf 118209782161559) (lf 918813493921300496) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703145) (lf 8265042170506912530496) (lf 106115288703145) (lf 106115288703145)) (node (lf 15101305045) (lf 140753461534830) (lf 15101305045) (lf 15101305045)) (lf 3375425))) (node (node (node (lf 1089541) (lf 783705504496336912) (lf 1089541) (lf 1089541)) (node (lf 125905692598437) (lf 7379472332187444281368) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681079912863791333380) (lf 738675560569667598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638012073) (lf 8707691942095406694412) (lf 15638012073) (lf 15638012073))) (node (node (lf 110511187435657) (lf 98967322124340) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460010125) (lf 109956397858846) (lf 103915460010125) (lf 103915460010125)) (node (lf 15906480325) (lf 882795697320525860) (lf 15906480325) (lf 15906480325)) (node (lf 135805928259798) (lf 1044925280483147812) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 3288473609) (lf 900827140743299136) (lf 3288473609) (lf 3288473609)) (node (lf 134702591025301) (lf 8264961094718503436332) (lf 134702591025301) (lf 134702591025301)) (node (lf 999917328870719638) (lf 140754334187576) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195157) (lf 8560181070686570725444) (lf 3195157) (lf 3195157))) (node (node (lf 1677910025) (lf 1134999474738790416) (lf 1677910025) (lf 1677910025)) (node (lf 1564827) (lf 698134917183275016) (lf 1564827) (lf 1564827)) (node (lf 17248821471) (lf 7231763262812585050120) (lf 17248821471) (lf 17248821471)) (lf 3375437))) (node (node (node (lf 11074117765) (lf 1134986279256612880) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 8265060162915189489688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 1107970730014720014) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906480301) (lf 738668407435853838) (lf 15906480301) (lf 15906480301))) (node (node (lf 7453250302387237781643) (lf 783720897659125804) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 25841409253391) (lf 1135030259721961502) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758963857) (lf 1130504672680280102) (lf 13758963857) (lf 13758963857)) (node (lf 1693418338862825528) (lf 1062940778772693030) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5704458261) (lf 1008918473160097859) (lf 5704458261) (lf 5704458261)) (node (lf 65424633159703) (lf 819750794927980590) (lf 65424633159703) (lf 65424633159703)) (node (lf 696345) (lf 1130531063107223622) (lf 696345) (lf 696345)) (node (lf 3260709) (lf 9076861061328427384936) (lf 3260709) (lf 3260709))) (node (node (lf 828746454143238280) (lf 7527082309176361648144) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 8389107765) (lf 882790748243132424) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 1153022668803866632) (lf 1925283) (lf 1925283)) (lf 3473755))) (node (node (node (lf 4765048839) (lf 1008895936929988632) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160359) (lf 900814488306286622) (lf 128105521160359) (lf 128105521160359)) (node (lf 7047028805) (lf 1130512368053829652) (lf 7047028805) (lf 7047028805)) (node (lf 17248919785) (lf 9003056021156922195982) (lf 17248919785) (lf 17248919785))) (node (node (lf 7527046280383705464964) (lf 1008900885470511148) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622097) (lf 954862088324022324) (lf 35737416622097) (lf 35737416622097)) (node (lf 1744981) (lf 140754334040102) (lf 1744981) (lf 1744981)) (node (lf 210014640652382) (lf 1062950674377408560) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1237015) (lf 6715299469142098378768) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8264961099116549947444) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1728715) (lf 1130537662458789992) (lf 1728715) (lf 1728715)) (lf 3211569)) (node (node (lf 253977) (lf 7527172381168909221904) (lf 253977) (lf 253977)) (node (lf 4228309023) (lf 698136016963354636) (lf 4228309023) (lf 4228309023)) (node (lf 15638241445) (lf 6051171644292049518604) (lf 15638241445) (lf 15638241445)) (lf 3252619)))) (node (node (node (node (lf 1204357) (lf 109962102112323) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 963853888912605208) (lf 417827) (lf 417827)) (node (lf 565315) (lf 1130533258238197772) (lf 565315) (lf 565315)) (node (lf 16577847527) (lf 1153011673955860492) (lf 16577847527) (lf 16577847527))) (node (node (lf 92918464454791) (lf 5235040286) (lf 92918464454791) (lf 92918464454791)) (node (lf 26941055131685) (lf 100060793061406) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053954476615417994) (lf 1130531059885998102) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1135041812513980596) (lf 9076861015148939018260) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95667176464518) (lf 1008905283517022260) (lf 95667176464518) (lf 95667176464518)) (node (lf 29140480991253) (lf 1135030262674980960) (lf 29140480991253) (lf 29140480991253)) (node (lf 7986667591) (lf 891813891691561016) (lf 7986667591) (lf 7986667591)) (node (lf 3547567) (lf 140753863868464) (lf 3547567) (lf 3547567))) (node (node (lf 963853893275631750) (lf 1008885487810887696) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 864792845495992472) (lf 8265105220901695832128) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 16980353237) (lf 140753998405750) (lf 16980353237) (lf 16980353237)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 864780748316999696) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 7084333434206809341976) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713432342661) (lf 137998239137806) (lf 112713432342661) (lf 112713432342661)) (node (lf 16040943819) (lf 1153029266142167052) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379382255801213173892) (lf 109964250382408) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877763674276) (lf 1135017065582231582) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8707854107422429315212) (lf 1130531060825522212) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 135805122822326) (lf 1107975676205858852) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 9731940489) (lf 963875879145463872) (lf 9731940489) (lf 9731940489)) (node (lf 9002857885867424759972) (lf 7822320301741961707564) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 1130531062973005892) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3391773) (lf 8707908145663846449220) (lf 3391773) (lf 3391773))) (node (node (lf 204821) (lf 7379472327789397770256) (lf 204821) (lf 204821)) (node (lf 2056371) (lf 698139315229851656) (lf 2056371) (lf 2056371)) (node (lf 843843) (lf 8781289765007005958152) (lf 843843) (lf 843843)) (lf 3539277))) (node (node (node (lf 13221798021) (lf 774708756306296856) (lf 13221798021) (lf 13221798021)) (node (lf 127004935774343) (lf 9298167903037351002136) (lf 127004935774343) (lf 127004935774343)) (node (lf 1035945575462789314) (lf 698140415546802196) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7449960495) (lf 891790796242944014) (lf 7449960495) (lf 7449960495))) (node (node (lf 3020038157) (lf 819749701120606252) (lf 3020038157) (lf 3020038157)) (node (lf 91277957943850287122169894) (lf 900814494748966956) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1843401) (lf 1130512369261789222) (lf 1843401) (lf 1843401)) (node (lf 2072701) (lf 7305793449980110340134) (lf 2072701) (lf 2072701))) (node (node (lf 99516071190675) (lf 963886881576763476) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957927) (lf 7896071250339426730030) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691792315561036808216) (lf 1130534361642156102) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3211559) (lf 1153056760107286632) (lf 3211559) (lf 3211559))) (node (node (lf 101165338640520) (lf 9297969740255699828752) (lf 101165338640520) (lf 101165338640520)) (node (lf 12953559221) (lf 1044920334828765192) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 1153029265873731592) (lf 7315726437) (lf 7315726437)) (lf 3162467))) (node (node (node (lf 13355786375) (lf 11275624478) (lf 13355786375) (lf 13355786375)) (node (lf 128104447385737) (lf 1135001672419213342) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512069) (lf 1130533258775068692) (lf 13490512069) (lf 13490512069)) (node (lf 140753462198504) (lf 1153055654555844622) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 1171471) (lf 819750800632234030) (lf 1171471) (lf 1171471)) (node (lf 1369121227842879504) (lf 100066833055798) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7852433477) (lf 138001863180336) (lf 7852433477) (lf 7852433477)) (node (lf 1720439936224313406) (lf 1044942872669356080) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 47832447000599) (lf 684626313432203280) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 1008905279020580916) (lf 31339772813337) (lf 31339772813337)) (node (lf 1663131) (lf 140754334580840) (lf 1663131) (lf 1663131)) (lf 3391797)) (node (node (lf 2080579601) (lf 9298059812248247402512) (lf 2080579601) (lf 2080579601)) (node (lf 516127) (lf 1130485979237498892) (lf 516127) (lf 516127)) (node (lf 16443547845) (lf 7305550241306580729868) (lf 16443547845) (lf 16443547845)) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 79169333739536) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 783718704340123672) (lf 1466531) (lf 1466531)) (node (lf 1614019) (lf 1130537656284774412) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1153012773467504652) (lf 16577781927) (lf 16577781927))) (node (node (lf 110512261111943) (lf 123151745310750) (lf 110512261111943) (lf 110512261111943)) (node (lf 59926672416805) (lf 900825483422728222) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285601153092) (lf 1098963531296833558) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2023543) (lf 1107967979624464406) (lf 2023543) (lf 2023543))) (node (node (lf 1140973581) (lf 100066497511478) (lf 1140973581) (lf 1140973581)) (node (lf 64324987297813) (lf 783720898397323308) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426780905495) (lf 1062950677531951160) (lf 65426780905495) (lf 65426780905495)) (node (lf 3293449) (lf 8560181064089500958776) (lf 3293449) (lf 3293449))) (node (node (lf 963870385950048390) (lf 810740301567524880) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1414164371881738282) (lf 9298167929425630068808) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 778327) (lf 630578717843881992) (lf 778327) (lf 778327)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 900827137522073616) (lf 2483200005) (lf 2483200005)) (node (lf 8412490009117514285188) (lf 8264952076524132401176) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8412670172896167502018) (lf 891797947900542990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 68726792233005) (lf 1153049057351761932) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7379454317793767399556) (lf 13087604814) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1062952877763625100) (lf 117653516173342) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232104501263) (lf 1130534359360454692) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986913337) (lf 7305793448880598712356) (lf 7986913337) (lf 7986913337))) (node (node (lf 3422740499) (lf 1008913531800387648) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 8265060173910305767468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272585) (lf 1130534361507938372) (lf 6510272585) (lf 6510272585)) (node (lf 3522845) (lf 1153051260133146692) (lf 3522845) (lf 3522845))) (node (node (lf 3825410057) (lf 7379481334988652527632) (lf 3825410057) (lf 3825410057)) (node (lf 9224227824150015983770) (lf 738675560167014408) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990885) (lf 8707538817509052563464) (lf 1990885) (lf 1990885)) (lf 3539279))) (node (node (node (lf 1543577607) (lf 810737553325326360) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707362447522) (lf 105564391079966) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035945575395639430) (lf 1130494775867523092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911023) (lf 1107963581577953294) (lf 16040911023) (lf 16040911023))) (node (node (lf 81000834017446539126980612) (lf 900827139401121836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 855780147877691534) (lf 819750800967778350) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123158994157712) (lf 1130533259983028262) (lf 123158994157712) (lf 123158994157712)) (node (lf 1711436585126035516) (lf 1153030367398641702) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 117110136316053) (lf 1008923970718318659) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669463) (lf 8265042160611307880494) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827037) (lf 1130538759688732742) (lf 1827037) (lf 1827037)) (node (lf 3326247) (lf 1153056760375722092) (lf 3326247) (lf 3326247))) (node (node (lf 172045) (lf 8264961079325340647440) (lf 172045) (lf 172045)) (node (lf 16980091061) (lf 1071941932593037320) (lf 16980091061) (lf 16980091061)) (node (lf 7315693637) (lf 8707908112678497615880) (lf 7315693637) (lf 7315693637)) (lf 3228009))) (node (node (node (lf 11208417415) (lf 95668450738206) (lf 11208417415) (lf 11208417415)) (node (lf 1044928033423917192) (lf 900815587817930782) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490512009) (lf 1130538756333289492) (lf 13490512009) (lf 13490512009)) (node (lf 9224480056519836713138) (lf 9002749779680795328532) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 25840603750411) (lf 918841538044854318) (lf 25840603750411) (lf 25840603750411)) (node (lf 3691421747) (lf 954868685393788992) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 138004279394352) (lf 134704470319301) (lf 134704470319301)) (node (lf 17248821441) (lf 1044943972181000240) (lf 17248821441) (lf 17248821441))) (node (node (lf 47832447049751) (lf 9297843639466133225488) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362543157) (lf 8265006136212335362102) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1130537662727225452) (lf 8389402717) (lf 8389402717)) (lf 3424567)) (node (node (lf 6509813777) (lf 8265096187314162008080) (lf 6509813777) (lf 6509813777)) (node (lf 105565935550638) (lf 1130494775330652172) (lf 105565935550638) (lf 105565935550638)) (node (lf 7449944167) (lf 9076437672385918910476) (lf 7449944167) (lf 7449944167)) (lf 3416479)))) (node (node (node (node (lf 1335435) (lf 774708755769425936) (lf 1335435) (lf 1335435)) (node (lf 10773348923200854310916) (lf 1008898685709058072) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1613893) (lf 140754333827084) (lf 1613893) (lf 1613893)) (node (lf 1621353597059760200) (lf 1044912086343614476) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 92919001325701) (lf 94569275613228) (lf 92919001325701) (lf 92919001325701)) (node (lf 90671650296583557193433100) (lf 963875879145439262) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 100344827939107644646129676) (lf 90170355744804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7986667575) (lf 747687701318516772) (lf 7986667575) (lf 7986667575))) (node (node (lf 3288473615) (lf 1008906383028650038) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593222676) (lf 7379508371979579588652) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804116164759) (lf 1098979474550980664) (lf 135804116164759) (lf 135804116164759)) (node (lf 3244301) (lf 9003074058645175894072) (lf 3244301) (lf 3244301))) (node (node (lf 1677910037) (lf 918826692624613392) (lf 1677910037) (lf 1677910037)) (node (lf 1548443) (lf 1135030259721961550) (lf 1548443) (lf 1548443)) (node (lf 778271) (lf 9002641686692668473352) (lf 778271) (lf 778271)) (lf 3227975))) (node (node (node (lf 10000343173) (lf 1008895936393117712) (lf 10000343173) (lf 10000343173)) (node (lf 30239724199943) (lf 8265006119719660945432) (lf 30239724199943) (lf 30239724199943)) (node (lf 8412670172895966150788) (lf 1062934733740933134) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16980484325) (lf 1153052355886694412) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 123156577935456) (lf 13624254603) (lf 13624254603)) (node (lf 26941189316623) (lf 1008922871206674462) (lf 26941189316623) (lf 26941189316623)) (node (lf 12322920488879339945998) (lf 140748495478820) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 958569) (lf 1153030367264423972) (lf 958569) (lf 958569))) (node (node (lf 7748434236364146507923) (lf 1008916274136809539) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 810743595673223214) (lf 65424767508519) (lf 65424767508519)) (node (lf 712729) (lf 1130538759554515012) (lf 712729) (lf 712729)) (node (lf 3244321) (lf 1153049061244076102) (lf 3244321) (lf 3244321))) (node (node (lf 84122774184073) (lf 9297942718657935556624) (lf 84122774184073) (lf 84122774184073)) (node (lf 532541) (lf 85221278351368) (lf 532541) (lf 532541)) (node (lf 1990887) (lf 882780298319101960) (lf 1990887) (lf 1990887)) (lf 3211609))) (node (node (node (lf 2617368583) (lf 900827138058944536) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335525) (lf 123156577386526) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 1130504671472320532) (lf 40136939708425) (lf 40136939708425)) (node (lf 1958125) (lf 9002839848374808018958) (lf 1958125) (lf 1958125))) (node (node (lf 112709673787525) (lf 107213927071788) (lf 112709673787525) (lf 112709673787525)) (node (lf 1071961176664227982) (lf 954858789789138990) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309199059) (lf 1130537658029604902) (lf 16309199059) (lf 16309199059)) (node (lf 9445872513900345131196) (lf 9076897053841562697766) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 954862087250813074) (lf 684626310210977808) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7010591510958326464662) (lf 1135002771931119662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827027) (lf 1130533264412213352) (lf 1827027) (lf 1827027)) (lf 3359023)) (node (node (lf 1279072875734794252) (lf 7822284257551779889168) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362592303) (lf 1107970729612066824) (lf 4362592303) (lf 4362592303)) (node (lf 6778560549) (lf 1153051256106614792) (lf 6778560549) (lf 6778560549)) (lf 3244397))) (node (node (node (lf 40133852274697) (lf 100066497314846) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 1008901980485435422) (lf 1400875) (lf 1400875)) (node (lf 128106595131529) (lf 85222217875478) (lf 128106595131529) (lf 128106595131529)) (node (lf 7852433461) (lf 140747420860436) (lf 7852433461) (lf 7852433461))) (node (node (lf 81605370723237347941498886) (lf 1008901984982138926) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16308936883) (lf 963880282695057480) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 138004682096688) (lf 134704470204565) (lf 134704470204565)) (node (lf 3195139) (lf 1099005860212703280) (lf 3195139) (lf 3195139))) (node (node (lf 100615582834835) (lf 810727101253795856) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107974297) (lf 1008906378532208694) (lf 101717107974297) (lf 101717107974297)) (node (lf 761941) (lf 1099009161364930670) (lf 761941) (lf 761941)) (lf 3473723)) (node (node (lf 794649) (lf 92369177526296) (lf 794649) (lf 794649)) (node (lf 141300197744825) (lf 1130504670935449612) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927719) (lf 8707529812508821061644) (lf 7449927719) (lf 7449927719)) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p30235 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x141e28385590a1542de03390b6a17f0f44156479f8c123f6a21ec41708791c9607f87250f3d1d9612282f10e9b1d943a650bd830e1a9a85dc5b70d4d42e61f8835f0736100a850c60d04d211fc85050ab882e012485550b78c024214045c20d011518e63158638a16b0c9c0af50b3817a044c08550b18b82170c01250af8572042a856c411068e1c5c84a9085a10a1e8a855c4ad087542a628d8570a14f061c0e750a580b618021acc35906b60eda12dc21304b5428e305847121431794314509f8f22020a818c4ff064e1a4a045c603206102260448001011542761aa825aa137103c01784289fdb07047f650198ce61b6c3464791a0321e4284cc02f0a59425e33986a6a12b083430282469ff318347fc501f841a069419e901f0111424e15f8244a1230ae4088508f8f464214122508d808a03b2300c4110c02143c223508b8a1a1aaa844cfbb0f39421e1938160a10b1f2c3aa50838c1e1ac4840c5c50cb141fe16082448a5b103c2ed84ef085114ae295855f0a5941f603d8f6ea0f7137429450798ce617bc2e5507789e210a23e7c4170f9d1e861a3906e82f3104422381790e561e82520c1a70a22290238bc6010a2e111a1b3c7cb0e2d0d961b283a306cd41d601e8129209d41ce02e81e102f141c62f186289ffb082c7fe506f841a4192836c20d057e091407d906b8ea21c963f38724a0d3003c005818ca0cf0834122901d010d41962fd8063048d113e20c844e9f7305ec3f1c7530e571f8c395433780ea114a199c33707360cca0cac07b1f7106460ca80170321418e108804704651a5609d815a8d231a542db8690a0c3160406984a10c6e0a8482fc7fb0ebb1f943ae505d8be608ea27cc4f90ae1416e05e80e2a0b319cc34750578ce617bc347505587ea0d7a829c13b031d399e36286c31ccd1f6e3c287da843f082c019829d043d414605e8106a09f02f4073504d827602f401246af8ce61a4a355c6ab0b7e1aba12ec2130c2e0972825c3f31f91410e1019042a0930e741d28408901b20343c1c3970f1a1e0a823c34d208b201c3bbc7ed0eed410e0fd81e91421410635486a706ba149a81fc3570a4d16461018590a07b08040fd81e9140940ee05e80e4a07307540725037817a042281ac215050a0092809c05b202540ce7b1838d02b540c619f8246a05f0fcc201502d8032172a815c605088b104422250298d7e1b1479250278822019c223502585f60eda811c39f07620ab2810c2130c26172a80fc247203b043c388501b810a1d0e3a190198fe21c4a3b4c7e70ed1405e30f8245202b043c3e947658fde1d92809c411088a4046042879b8f361fbc388500f83da25e2806c017003a0422805c28305ad4026690831118e919d62e586cb0cea15c2803c1eb12f11fae1ef83fc8e131c243f54427881e109a802c7ef0f35400e105821ea003257c0f589689fff07844bc419b9ffe2ecc0cd8bae9fff06ac0d08c4e9ffb0c442ea803704411b8e34486e081db04ec0ae40e981d2003407646878d0e1a0c2e545518d361b9a250c3cb0c6e1b5a24dc49b0aa212822c8c1fb040228fa206c5910dc5059636486e10dc619cc2f485ca82bf057c00781648817084402085f1064a09ac11c40b7881a0e6420540b5816e002c05a4701809a10e237fc0090e021bfa317c62f091d115e03c84190a46185422b4ff58a463fd27fdc5e5086d3fe6109835304ce096a7fbc5d5043d13ee26e816289ef13dc27d85709feb0d747ed4ff38c2a3fc633983570d593fbe18183b69fdb04ec0c94feb882e084402780249fd313742b84fe788e23f5a7f2c28305591c9e3f887269fc7310c62085709fc33f743ea4fdf8be6013c21d47978f961e5a7eec7f10e853f6e33986ac9fb311d47ebc60b1fa91d2e09d804b06560582383c7070e95031e0ea80c688a310642284fd58832114a7e9c6111fa3186416c4f6f88323f423dacf6f0f693f4630c84529f9f185c12d4fcd842609727e5c13b031905560a8815500493f2614182dc9f8f16342814fc58832115a7e1c2130c3209723c9c7930e3f1f9c38f4fc187a610223d8c8030f611ca63f187288fbf1f9c3ef4fbf8ce61a327dec6c90dc53eee3f887909f73186412d4007800e00042eb8639084e1f7c3f387928e171c2c3da475b8fee1d6a7dbc7970f961d227dac3d11f211efe3c887f10f7d3ece3b887ed0e613ec63c887f10fa93ebe0ea81089f5b19f41e386d49f571dc43f687f890032004401876c9f530a0c16c4fa78b661aa27d2c70d0ff93e8e30786a89f431bac7cfcf650fe53e7640287f51f0d3e6e1e884029f0f0f147c34f9987a23e5e1c684029f2b0e247b04f93842a085c1db4f9185060aca7c7c18703913e361ce82d89f1701a4058800d02113e2603881089f0f161433e86d49f0b0f747bb472f8fee1cba7c1c22307aa0ab23b7c7f70edd3e061908f7c9eff0bec7bec28307aa0eda7bdc20103d626127bcc1fd040225aa7bbc2f706993dd61c281ce9ee7161436a4f7182ae07423e7c5ef08791d8e3a0810f8fde1d32086c10d002a043a387c70f0ec51bf637e87cf0b613dbe3f288089edb1bb416888090ec31f943b04f6b8b3e1bb23afc8030ebd3da626e85048feb1fdc3fa473990061ce27b3c80b0e7b1f3439e4f65900620027b1c3871ec30f3c201473587aa0aba386c70d0e693d7e31883b10ae1) (q (ReplayFast.packedGroup 6 0x45de30685e722eb096c12c82391efe08da8b9cfff1e0d45c61488f0702323a6c23b8f410a5614440d18972a2df17cc11c42919e0e04640648e9b052245bc295806f015e010401f8ec305623a3c14a819f12c545be74d916d0a9a14ec4b9516d93da25ac0b68984a2d709c4790516992ca25a4171896285233c1c08c80c91d36075c747803f038a3c841fd81e1130a260c148833b87a2100c14cc3a505650a4678381191d3607841fd898322d23b0c4bd829905220cec7ca823320ba09bc79a84671e8d0cee1ed83f307e225f44c082c50676203437451698232032410c8295056225ea8b3c04308fa02c28b2c5f3046d458e03581c3015945863f38e3aa2bf43fc7a8515d9fba08828add14f1e8d45468a88e8ea2b33f647a05157808611fc05851558d8a3d1a8a9c36b06ca0cf457851518d8a0714790514f8d8a3c828a6c6bf1ea5452e38987111fba043c1109003048a091c1e1830f05020f9438187750699452602c90ec81731814033820d0822043c8029147212a111c05c81730df544de01c9136a28f18140339145821e42be8578244a2870b543098fcca0db0b54836507f80ca41fa8a0c383080544fe1f884048ef71d743bd472580c243241628724a26b144489a513d827e009255bc1e10a2e2ada89dc4ff087d040602e81008f27175c05d80350536035c3c98426a27314040b0410183c20402839c13520e544de2788424a26b06a44b95133864e1402898c3f3080d44be3088fc4a25b161c2814a3983520d042898a38a25718b43e550f78ce643da894c5db0851449e2898eae9437286c57f816d14b144962e98f5ea247010c2f2843aa0d70afc83551218c1218a288fc1ed16d52c060f68b00a23b13c48834b5b96b605dc5a3511b84d201b405850978c12425a88cc5ad084d42268448446a22f10ec21c85ef0a09445627f87cea22701bc228511180de4102245c48b018d443e6548cab0ae1443612387058e0a1d52883d0c70ba600e43ea8fbb085143a602f90e8a20717ec12250c78ba6187a856d0852129423e37b80b6a0d703fc8358244a0f31e943ab8244a0db184c12c40098e520022833ca3f03d62842830c61908a941063058454a02f185c8204ff780d23f520bcc06502f13ee602f906c9f0b01648334f5f8bf6405a520c5cf0c3d200e2fe908e8fef019c7dc47f188c629023f7c3cb20c11fb63668f5e8fcf105c88347e580aa43a23e6c05921251f2e20b90788f93019c856471788221c5a3e3c067218d1f0e1058ff68dc71b2437145518b2e154210ec20b0439086e105821a8443082c1104423881e108a212c40f084910ae207842a8f5b0db47c24241841a0902223c411088d09161068244848708341214449882211223c6c46722051cde3c687368eff1f343bf47858f9a1eb238cc7850e311c163e587048f471f2c3d147218f961c823d5c7e50f551dc63f687708efb1fdc3be47038fee1c0a3d4c7f70f511f0640187c08ee7200c3b9473f8fce1cfa38ec7f10e391bee3f786fa8aab1f1c2aa47c18f8215523bfc7c90aa91df63e18554872f1df41cb477b8efe0e5a381c77b072d002638180088df71bec00447058e0a0022864c061219142560339094a14b118c852433788320cda82ec21120b9087e2ec821ea057019c815462f883618ba206c6c908191c0620b8700a2170fcc7cd4ffb882e3fea09fc1d3027d19de365867684b3084c12c42578426095a247c41b091d08ee108823a8473084411c4235842208d211bc211046d095610982548873105c21c443f882e10fa318c6cd0c611b8636486e08dbf1b2436f46dd8d921b7222ac41908a90c1e10b83068467084411946e58d921b92884c3cd1ee510ee20b843a886f105c21b4fcf80ee3f3a86dc61521b53fe603b8ff89f8701ec7e14fdf882e3f7a883c4a90875421e1d583a506c1419626e85249fe7099487547e38a463fca15bc13b210d0ac6158839d056d1e062aa83970f021f220bdc063041a05ec3f19064a0ef119c83b51058c2a3f527ffc11f1ffd440e01c9076a20301bc87fc6111fa943f60378f6ea15717ac8554f7f87ea3dfa3c0c7cd0f0143ee036826521391d5e3c28756a1f30ce42868192869f0d3c1db50f78c1e1a9a80bc20d0582405a80ad0150c3d43d6006810a9f9f084c1ae8fcea13b084c84e5077881e174c83b507f882241fa27ec61706aa3f6a09ec13d0ae113e627e84f8a1e7083416682448853103c2144247841a091a878c3570d55423e10690c9059a423a877c115010940662f49018a1d7084c87550ed805606cc043507f8a22111a3e2c20d20fd0656109835503291eee2aa87bb0fda1f12875c353032943a62fd9092a1cf174c2fb861ea1cb048c04250318ce617bc818509d8c2e4272871c6170d4d1f6e38c87db0c3d434e3ed871882f704d40cf817aa153071486947d1a03a0202290c521215116c63ab85b10f0a1f42870c60b21bf11647ea50dd8342020286dc41900f2148c22a50d98b1a1412229c41900de114a3eec7f10fb91c8e3f787228c730a6c2eb84950c71435e3a682eea1ab00740884fb9868e145c7dc90948ecb08343b250d3807e02ca868c3fb05e11de64018779072d433e09a819f219b13c401c814ca127083484950cb824e0222864c5fd09721112863c33d2129431633986a8a187124481d50c184260652285c1bf0165) (ReplayFast.packedGroup 6 0x6a602e8ec3008208dc2f385f1229a3d1a0bccf4100ba3b0c02080b908b202a40538179025e12047a381a9046e17c48a641a98bf23cd471d803500ba3b0c02081a9047217c47a9852d0f1e401483f8e9b03ae1a5474741a99c76017476183d505660e940d48209864645e20d4cf071e42100c0dd83fb143105e623f81399e8e017476186bf1ea61b142058f2080bb02e4096805c81fb3f745c2405d80ba02e40898f071cd203f474d806b025e38ec019829502f23d040d48f470f861d043a2810f0ed243a41798edb07f604e20d4c47d1fad05e673480b9025e38ec05d8f07052a00cc10c82b100ba11f407e8e9b00d6010c089806102f23d1c891849101ae1c6c390810f0e92400c10d85ad20e6424c14880b282f31f0c2fc84610e822b3c80280a5088e14fc51341399fe63c8207ece69043202e4783812f1c760ac414a81a303c228040528a5080bb3cd405c80fd011a456479a805d1d1e13c405c803b1e0e3edc14a872a80bb03f40e2805c81fb05e474d8f35043202e4783812f1c760ac414a81a3142a02a40479159144d01760bc8e9b1e6a00ec2ef840f041602e40898f071e4206a4096812f1cd238ec02e80bb03c20a541fd90030e821d1439186fb0e3e1cfc07e80fb027204dc06b8209090a0b0c15e81dd03b616943c041799e6a02e40bc872b825e38ea0bccf0702f201ac01d85df052a400c3a4879722b243f42148e8f09ce03b60df80ec82f3086405c8f07007e00f404d80991d1e38ec1588295035e285205ccf0702f23d043958ec30172009c021803f007a3cd47478e3b08b613c415bc2951f6d02e605c81791e821cac15b8f4700d6428422c845b015e3cd40df85e51d1e1f9c0eb8e3aa14302e40bc8f410e560adc7a38ec300d63c1c85085ad0b9a177c2ee8f351ea611fc857911522363a3c76d803700ce430c10d8741021e424c73481d7228e02f471d50c3852a4582850c2b71e8e3b0c03590a1229e430c79a813b00763a3c87e87990e0e0884839831122d602b2850c2b71e8e3b0c783830921f206fc747803704421d043a4810f0f2e3d5c87e8f352142198476d8f5100ce18143e250fd89e210a287cc06b090202ba861c06b21fa1d3c3ce914f1e6a00ec86187990e0e088483980ad04d23b6c0338605212a43e42235073837e070c839514f9e0e11fc2f290af138a04948b050fd80d63eec7ee90c31e6a11fc85780af044206fc01b8e8ea18700ec21484e709e23a3c0df8160a15f01ac23f9157015e09c40df90739e420c4474742b79d8641cc15b914ea0e73c1c0138043007e00f479a8e8f1c7613c414a8752856f070c23085f900d602bc35f8f53056e11f479a42b7a0e6139c27882b71d1d41ce01d85d5085241b67dd8b858faa187a395c0b900821cac7a386c51e4209ac8b1472b808202e4035826f090202c20bcc0b900d63c1c0bc80270086010401f803d1e6a3b0c7478e3b09e20a54395829506661d4e2338fb68e5711647db43339fae3d1a0bcc0b908ee01ac05781c31e4205e48aa417d80be0afc2fd876482f301ac7eb40b99e0e3a6c05c8e3b007a05e4734805d06663d040378b851e8e11e488d9041015e02c476d850d033209c415f8f21067a09043a9872b03c205f25c2c179170a17ec76d914f1cd23a6c78382651ffd2e161998f41170a143423b9112970b0ccc7a0806f1d3605e4734805d017238ec01e8f07170a3b6c15f82450e9e1d4c7dd872b08ee02bc0cc906d1e6a41cc0e29115205141b63c69150970b0ccc7a08477066643f47a043339d3605e473480b91c7600f45c2906d1db601b488d80b106663d1a836c51100ba00f478382bf0c0a41b47a390af0f4a1d5c8495073a0e63a3a857c511088e116c83ccf350bca1f9a836c60508c241e42234b859d361444734805d1e0e11642408f470bf2111c3d28757170a424c76d4b859d3639a42408f4722e60cce132914e82f302e471d803d1d3601a40bc80b108b20ccc76d806308ee3d042888605088e1e943ab905105720912199c069017238ec01e8179016245f4034817920da3d4405c8e3b007a02c422c8e9b1af635e403285110bfa111c3ce87a31f761f641998f4708fe45dc79a8ec30bbe00ec8618426866701a486391671e6905e605c8e3b1d3605e41998edb04ca09a48ad433388b245f403180bd00d2144430284470f4a1d5c85741799d3602e471d87471d8601a401e8f07015e06641998f2104ca09c41c681c51db63d1c74780630bf6175409a915f1e8214ac230851113da2e140fa8178a2bf45c47af915ea2e3456479a87e70b660cda199c6c51e8e19b47ab429184d23b6a05cce9b052239a405c917b06661d1e135826f22b50cce8b8806901923c1c76182b100660a544d791591e6a010c05783331e4207148bc43338332010c19991150d863d4a199c36b1d863a3c09a83111356086c19987470bde1ca421e84e702993ede2ef90031f6e10a28bdc06901923c1c058804300823cd476182b1052a456409289aea2b3119c22d91591e8d02e68be8e9b017245c422085110a56268a8b8c1251e0d02e61488e691e0e0494055845900d23a6c78391711db645ec790826b04e23b0c7a38033052a1f0c3a080b922fb11dc7a0517b86d606a419e836512cd45c60648f0704ca09847908ec3056206a414a896285230a4474d9171015645ca8bcc1d71d1d))) (q (q (ReplayFast.packedGroup 6 0x1d0c04447b98c0a091227ac7b909e945ee3a381232035435603890d5032d45e6016812320363b0a3c0c121011113b6302802d00b2404c04287130e223eec7ee810f200a109c2149003044242541228447090a136c27683c305ee0f9414085950f0145de03a90fe8f2300ac876879120ed44a62799128a2e7174430f44879f760164106802f0ba61bfc2148427090e15ec25f870b0aa945c62ea802d0bf6015438987111fba043c3e182210fca440c12382f707860b1c16587790eb20a828b0c02b08d243f28a6c2bf05d543be188821aa06b17cc8a64f578bba0c5c040874304413d4e02590349ea3002c11c4f47808a058a79ac07706a6096a790c04b0be20cac11c4f07809210e2761c5d50e8d10fe2f9804f087d3a3e1f88f9480bb01743328f569c7717e4232802d0f8b17547a040ff805e021a02ecf5101fe3d1c3e28e3b1d1e01747618f071db717542fb80fd0e8d3776014805521dd01768b08711021e3d4402e8ddd1e423b6c02c81011e0d3c868b083670fb23a3c7a880ff1e8e17dc863861f1e6a17342e886c5009e3d4c790832504be08e28b5c25f21d5458674787c51c7601746ee8121011201740dc8ddca2bf0484042514d809e10f27a0c7db01093a3e02e8ddd01fe11b47a347c581fe3d1c02e8ddd08da1f12734c491084d1f16747805d1bba453473480550f8a046c04247c58f8a3d047a880ff1e8e17dc1b387d9218e187c79a85cd1af545363e28f4100ea40ee09590369d370b348814e8f8f8a3d0402e8ddd005a00bc7618f350be635ee237915a8f8b3d4407f8f470bee01746ee8d7b02263a3c80980270f893a3e25c812b1cd135ee7a880ff1e8e17dc6bd8049008a3cd488e8e8e9af701746ee8f5101fe3d1c2fb8d7b1cd212e43e2811b202535ee02e8ddd1af600bc81d4d7b9ea201746ee805b01fe3d1c2fb8d7b088a12d4258844701923a6c74781ab010e1c4c7dd907920773cd4254903a9d3735ec05e8e9aa0f3174c8914e9b80ba377402d8f5101fe3d1c2fb81b920fe021c74d871106ce01c409d87d9228e3b6c1098025082e431c79a4d7b80ba377402d87a50e321f1404281271e0d1f1607f8f4700ba3774016802f00563b0c79a8e8f0be612a421f84ff229903fe02e8ddd1e0e049c07f471b8bca11ec8ad40ff80ba37743e28f4108c63d443e28f410bfa01746ee805b1e0e41e479a85e501fe3b6c16082450eaa11ec1b3915b010a00a471d40ffa0f23cd43e28f4100ba377402d80ff1af635e4039915f009e1c6a8afc5e508f6456c71d8f0700ba3774761802d010a1c4c7ee82b1052a1d1c10d8acf0bba099c7a98f2106223a3c88ac04d2229456e02487e6a0f33d443e28f410bfa01746ee805b01fe3c1c0179013010a12c425a87130e221c547dd8fdd021e40143b48101088e3b6c83c8ec30bbe1d1c891c429084e15ec26d849d21431eac2aa5079a0f241fc74d50798c1a01cc131825905723fe48688f208f8b42bc07f471b84c645da080c5ff0f8903fe7838f5100ba377473482c5023a03fc790871b021e1c8c8ac8edb1ff23a6c08084b91e8201ec7ec471b81fe3c84891805d1bba3c1c08e80550e221c6c042808120f238ec05d915b21423a3a8add0791c76116402e8ddd22b611a479a515ba2461794026903508763b0c248829501ad41e622c90a11d1e011483c805d08d23772891c05d1bba009c016802b1d863a3c81ac26d0bce3f9e191823881ff01746ee8f07023a3d4407f8e3b2246009c016802f1d863cd42f381bd1fce1c4404484590fcd3f9e02e8ddd021e40148ac90351db63d0403d8fe6a06b40d486451598bfe1f328a8c31322a1448e7838f51058a01746ee811d00aa456c38a876921a103fe02e8ddd1e0e04747a882c500aa00a405d915b0e221c8c07f84b9224645628adc05d1bba06f4040515980ba3774783811d00aa3d4425c91591e823a6c7eb81a500f6020476d87110bfe043c3e6515989723d048abc0791fad45562ef8426a15f182c85750f58bfe00a408a90f4a2a31774110514f8372021a8a2c4890c61448e23a8f40a23713c47db503580ba377481a845f00923cd287cc60b08e241c287ac2cd2187021480e8244a15f11d419b50a180ba06cc6ee50738c32096281ac05d1bba116422f90789fe704b487a80ae95eb41b4213433380be0cca50cc3fb05e51d1e019829520051cfe01c831104411cae8a287408d2b018c19e8246866702ec08c906a82f317c411c413985f60fd41b1405d827211dc02e40b98aae14a202ec179027201bc02e8ec3008202e411c82098b663f5205ccf07027201bc0bc805d1d86010410480b91faa18643088edb1ea20b040978adb066616cc11b433387aa3e42104c13900de116410483328587055c7b44209827201bc0bc805d1d86010422c80b3083202e42338f350be610f40978239046e055c1ea9113056613741d590350353060409f417980ba1d1c7614139827205e47a0805d1d8602e40d4845b1e6a13347ef41a980ba3b0c0d4826f0082179c11c83d502f202e478382c31cd201a409480b305660e947ca82091e4216961fd8af4841338ec02e82091d850b0e6bc8d7b00ba3b0c1618edb035209bc02085e704720f540bc80b91e0e0afc0978f9115b511fe03581c301650b0e137804100da45da15ec5e7046d06a602e8ec30e8e06a2148c3f31ec5) (ReplayFast.packedGroup 6 0x17a428051dd842a084c16b51c98b2615e43be50878656421a8cbc28905b918fe2ba849c8c7718fc31d85ca9edb0a0407a8f6ca23f16fc2d986929edb0b941f686531ed9281e0f6898293a716048cb921e8e1f0fbc503431f8e1e0c7c4e991c8972f0ef41718b96a10f17c411d424b849609ca16fc385049a09ca16dc2df074a0b6a5cbc281054116662cc920297271a5c1b04b018492421c16c49d38e1e0c7c26a91f892d70e24847470f93a60c7c4b58b0109aa274c18f896b0e1e07a44ce4aab8b162aaa5abc64d047a0fcc16c4b0196021c3e1c68b57211e1c3a5abc38d16ae2e5490a8b93079e447a5c9c38d2282100c1d183db223e0f248ee81ed0b3e1a745cb86eb100a1fd48dd8b92a38f0a0417287ee96af2d5c5cac6f723391a06340831c96af07b45ab4b7b89ca04fa5abc309071a48545cb83ef0b3e2d5c1cd839923c23e1c8ee87f31eca1bac34b869b06c6061c5ca4b5787863e5c8a08b5716f60a044064f9787e63e5a7e5c03f01613dee1e986f5080d3dae1e98fbc94cf167c1f786a114cd3d9e1f78f6a966317b411b470f83da2cc2168c2d10e1e12fa557c3f31f292aae37a8fbc954b0c9c347480d8d3a0bdc40686ea95170a3c18c4a8586a601dc7e5496b92d60c7a533c17714b31bbc503cf6703c9152e2f68234872f1ddc1cb431f9ef62a5c18f836b0a96489c503454b863e0dac7bd8a97244a0c7c5528aaf1ef62a5c2bb836b0b26152c54283cf241620143fa920c8a970dac7d683710fe62a2c52c8f6507e245041cd839d15561bac37391c70c9a486a18fc9d314ce2a9455783cb1ef62a5c2a58a0724222ab490792290b2648ac3f987f91eca1dc48d28a8b07e229647ca8a850cfa080c4c280a5245e0c7c0a081d0a45f0864336827ca45b0c3c0ef4aab8d2e1a6c1b18187155548ae7bd8a97154a2abc2a58a0724222ab490785771f5a2a141e7920ca4533dec54b854b140e483c05b522783fe48968478aac9f4b487c7d281de8a973dec54b854b0a7e151c5568aab15521bdc911c5872345486e12482d8954b274c53383c91549485637980b6954b3dec54b86f315492a9e1c480b6954b2a947bd8a9707a61036321840c954b3dec552921b100a488c5568a970dea0f4c90a8a8b07d21a7420483f314ee1ba43298aa6a447486c4028f7b152e07fc50383d322824814545521b9ef62a5c3798f7b152e02dc9078a072436162c0ff8aaca437274c5338f7b152e486c5568f7b152e02dc907922183fe281a90dc72f07a61bd406a858303be02dc9078a07028a051c54286e315513dee90d8f7aa43f18dc2c086d8894316042505213872a0a3c18d449d890a12724e9d2131ef6484c4e9921b89aa486a90ec25120a9486e1028aac8c7b190431e85caa3e3165c8f852198cf2442290bc3e30dd5484e4e98a9707a2484c55681ff140e450454583e90b2615e434e86eb100a1fd4907920d816e100c37983a3155e3eb488491b9241945061f89140a42b0fc4204521389aa484a8f4c67d23d1484e4e98a97130a07ec908ca07211e483e1c68a58a41b2aa433c91d11509482e7b091a5151548261c08402a40f088c17e832ca40b164c8d2520387de47c27d0cfa12371480606e80d9004947fe1118272a3fb3d948fdc59f234947de3c28496a39b0f648e651e985ee0f1c8f444fb8016005c2d0852709f607228e6c58b23991ec63d884be93a7274c8fb91f983d607a44ec51f793a613548e451f589c204fa8f9c12f0565473637891cca3e31a6c37551ef8fe63eb28f6c59d01f207928f5c2ad0bda08e28f4c31d0ee21fe436a51e7871a024c0e751e58446478c36d82aea3c7088c19751df87a246ba8edc4dd0a4d274e4e9896b23b602dc1c68b00a3b71bcc4e9896b23b60e0c1c491dd23c2477a8edd1df23b60f4420183f123ba47862cf91a5100a1fd40f68f8716d5476e1e8840307e247748ed91df83da2e5a8eec1ed16f5476e1e884030746167c8d288050fea46e40f68b93972644248ecc1570cf20cc24e9c96b0dee07a41e884070b3e476426a89d313de46948478585100a0e243fa8fad138947661e8858b2399475e0ab83a30661475624284bea3a70f3436b51d182ae0cc28e7c0730049290e15d834a92d7079c52181e912d5290e0f384d5148547363228fbc948707b452140e18c8e038415951cb8d3a0d328e4c1ed03d62e1a8d8c2f72361471e1f683ef14ed471630a844ea383166c24291c08ddb194c3764fab9f560c728e1c8050fea3eb28e0c6ed0f6b1ed425f51bf883e3f7c24c80c9056146f63758f9f221146ee2be867b0da9462e31b918aa37319ec88451b7883e050428151b59f3e1b528d9c77f101546c640686eea35f0fcc20451ad87e60b728d5c6a10dd546a67b291a4a34f166c8d2c3e90d3a1baa8d1c5a10b5546861e1857b01aa467e0a581dea33b0e3405b47b7a33a077a387c70f0f6d46763d58732a337185422947858f0a1ff28ccc5f10469463631b918ca32f1fec3d5849c9ec30fc41bd8f60a32b012c119519387de0794375816723231a5c1b1518f84920b5a8c6c4a10ff61eac8c5c0d5093946262f38234a30f01e4228440787e20e0c203518580b2118c30280870f371e6c22351838bbe1d1a829c1bf20a546064b7896501f2257a8bfc5e722fb010411b511188f244423a1c055023a020239fc1b10e7e)) (q (ReplayFast.packedGroup 6 0x240e14d84950bae18e458a8b210fc20b043cb84270856052c62a8baf04c611ac63448db809601040ea81d31fd630045d38be90bae23645fa8263181217dc27948d9858217fc02c82450e9e20ee7dd916089270e7c1d882b30ade074c1d3855d03aa124c46c821104323fac481883b004a12bc20c88db21220a6c9178c11180230145fa922b05b20b04604826f0c4e2e9c22f88f2a12310642ae856f095e0ec41d38c0d1ae234c46a4909105b2335416088f781aa23da848c5fd006a09841318bd31aba048c22f805b247d237e86990c691b70e7c1d882b311b207540e98211004a16e411d8903074e493c43a48d989260e7c1d882b303a60e9c0ea88db2122489c46c88df05b2084c0129233241a30243368c1ca46721d4068882309aa07b447448dfa44e074c0ea9225247a237c6b88cb105820b140198cd5187e084c0838025022648e49198d5c91bf48940ea811103a6075491b8213004a105c46f523da44a0754608923b858a04445f35227a476489c606509191b6124c1cf83b1056615bc0e983a70aba07542578417004a084c16c893b246e489491d9091181948ee14a829b196148de91b82c5057e336291bc56f0aca15742b58c2924630b047f1493b83aa044246dc493073e0ec4159856f03a60e9c2ae81d519f22fe467e8c9f11b60a742578417004a084c16c8cc3244a0b340888c2c89270e7c1d882b30ade074c2ae81d5092633e45fc883b193e0a7446d84af082e009410985c310e6330c44f923d043e33c43a0860500ce043c12282b90222237407c8c2c91b7327c14e81d303aa236424a8ced082e009410985bb247610ea41dcbf919f20e7c1d882b30ade074c2ae81d504223fac4818025095e33b420c84950bae00d467888db019e20ec918893b084e02a43cc8bbf0e3248da918c45d08be33d41378bbea1232fd45f38bf1057e0a5c912490383a60754921449389260e7c1d882b32462074c0ea9091052e0a6c5f88211004a0a6c20c8c0503aa074c14b8bf11fd630042ae856f095e2fd41d883a724a20b5c5f38903057e18dc47b525180ce18144648ba7005e117c926490397ea0ec41cf83a70aba0b5c5f382bf0cca3ef4481524d83aa04447d782b90226430a923d01d0109490e11b82110b720092848c39f07620acc9188493212215742b784af2486074c1d381d5248e493410880250b7221d4450823b249f3d8c0f588d0a49b074c0ea924d004a492c450524d913e492e331827691b3074c0ea88d911b60092923cfaf03a60754923802510ea2284052924983ce2142923c873113e0294922c1e7109d490e1d881d3074e075416b922511be009446e88732486236246fc8df11b621d4921c0f9186612545f3523b88f611f413b889ea1230e7c1d882b3246207540e98417004a227c43988dd1fd60e9c331827711924774912866501f2312a464c12d1f5d124e1cf83b1056648c40e981d5181a335424980250422170c6588295113e4244698923d1a9223243a78fdd1d8648ea91ecfd508e611c413b5091873e0ec41598cd5042232c46068295113e170c2b7855d083e460c257874111b2043c068881f119235247ea8fd9015209da464c1d50c0a019c4644493873e0ec4159923119aa303432681d5082e10646988d49006a1814033849319620a542ef900321221d02249ccd5083235240338605082e34c401a85b903aa08dc11d84931aba09bc5e9812308be02143889091821e232684984bf848a424461f449399aa10646a480670c0a105c698803507620e9c22e85d3247a490c3cb87a30852109c22284470af6124c26d85950efa1ecc25f80ef057e0b5c06a88c8a487019c30281d50eaa43a41228c3f057249060968106a47b105c69884191a92117430e8cd500ce00d45e9827b02460c8c192808518da35d43898fbb225148c62b781d30aba07541098025082e10642dc84af246230346988d49006a48f4658823704c2098c5e98d5d024611ac02d85f9247f174c7a0523d882e34c401a829511b6034491c923b8cc63572919c4171a62177c14a803508323524450826917a6117c9195239904610646a484171a6211743e188d711421d24054836717a648de02d8084a46315742b78417095e106491782970bb2236c9188c01180a00ec3318c090bf2117491ac0fd0f8548c624a9230a467016c8bd5231882e19946a0522f8b72106420b922f0536236c24a80d1194e34a4411823704c2098c5e38d2d08ca134c46b522f83a630046028bf10bae08dc12f826104c62ff45d38c09005e11ac02d85f90c3e1f543ec8fbb06ce10a404384e7033206c40ae8be8a41b0e7c1d882b3181a2fe4608920d2457304460685cf073e0ec41598bf903a60e9c0ea8bf505b20b04912829717e208447f5802518021064602922980ce11747af522583a6075446488c5004948362fb85cf03a607541098025082e10646008c0508ba187c3e99005244a4834913c29717e148960ea81d31fd630042fb821309e6009420c85b9180a08dc22e90c904c2187c5f38ba70fb200bc02d8367010a48460898fae89e707540e98feb1802009c020804b174e2fa423591070c3e13cc3ec8c1506ce17c490781b117fa097c901520f83aa02243a1811302122f9a906c419180a117486488d717ce482e2698fae8dc7163c1eb86e2a4070c9411a51f984920e1413d51e18bd6) (ReplayFast.packedGroup 6 0x30049138bf117d231e43e187490f2e41da38fc0070926009c38f8767180a18446518c090b9e3d049138bf10f261d247ea836708b211bc9078c010a8e3eda7a0c02703a607547f5804b18022fa4235907703661e6438c920e99471c7c3b38fd918091d9e38f80070926009c3b38be7023a2c9463cc66318111e4e913900317e11d9e908805b004e24ec15c82d517ea181412292510eaa30041b3804d010206ac5f4471f800e124c013839f07620acc09187930ece016c38f8b25187624ec15c82d519a21814122924d0e9e117c7ee8d2d043e013c6564b2580b6173c23285f91e811c7e02d84110246009c05d8b250e3e34b4027804d195a31a4105821f0e821d2437d83670286020238fc12308be1c7a592c5cf08ca17e43b5c7db1bb91d9e013876b02460a6c6a28b250e261d3c3b382ef057231e40268c65127630dc8748743199a06740d886131f9a32241a98d0e98f315bc2ae84af1a52125423589b109a62caa592c5cf0ade074c2b2855d0ad607547dd8fdd043e443c7f58d29162b125423584268ed7048c14d856f0aba07543088fd508b211bc257876b164a04447d782d509a22c5424a8b3994d22cce0f68b36962b34b45888cc88ed7048c14d8b1505720bbc6ee83670ed52c9614d8c33092a134c4d84b158246015438f8d2d162a0afc881901d1bb92c5602a8d2d1992173c12c917b194e097c3628d0a962301642fd924c94531d241b38780943319ec59c47e18aba15ac0a5850316691f760ea82d502211e4e33180068e3f12543c9467183ae31a207bc7e10f2e109a003c3b1074e03dc16e82b909260e7c15981d5000e1c7c01386710fba2e9c02180411802489c5f885d705de400c3f6cfdd0ecd1f7614d82ef0ece1f747ee8639043e1f7e3ef804f00862eda3efcbc70082329a338c56f0aba30445eb829b008612bc69a849515a2026c4d8400787620e9c07b82d905ba0ae42498027000e489c33885d920061d143b482ef07620e9c90882dc800f0ec41d380f705b20b74249839f056615bc0e9855d03aa3fac25780070e3f044c0844007809607540e98feb0572009c003871f0fbe1fb414d82ef0ece1dac3ee83670c7202046308199033a06c46428d0b119b0d4c83447ed9802117c3f647df83aa074c7f587df01091c7e6088d350536125456882290492097c5908b2506e2346a003c1d503a63fac38f800701121f7e38987151f761da4177829b18022fa42eb9160800f015c02d81d503a63fac0cc87df000e0634466835318ca06c468748cd80ae001c8b581bd1199001e3158bed000e3212466c62b17fa342c003c29b092a001a3efc05700b631c46a68c93036245ac68d471f80b611643f687df0e3e35323f6c4590e3e30123efc29b05de1d9c3ee86391a521c7e30c83368ce3009c2b785650aba15ac9138bf1196a048c46682ef0ece1dac3ee83670c72329c0268c5109e61e04040845900b628a2279c1d3033206c40ce8ca318f20d4c0c640f789260e7c1d882b309e6489c07b871f0ce21f7c5db81230fda434c64e47ed89e61c7c3ef8671176e048c1cf83b10566124c07b9227004e1fb44668fcd1622099c6518b150e2a1da450c4b158246009c2b785650aba15ac0de87430102309c02d90af221d2c460138bb70246233413e8cad06a631e402b8b11010a0204235819d194e01346284b118bee173c2b785650aba15ac38a83670ed21f6446d861f184e11642328a29866e443a466c5f50c3218346548cad00b6173c2328f408fdb075456482c50222309a3efc671073e0ec4159849309e603dc913821f0e8a1f7c3b488db0c7207543f6811118651fb6249804d03aa04440eb8c208ce31c7c1cf83b10566124c27980f7244e15742b2856f0ad61fb40138bf1174e17648018741021e28a43388bf500b20402338c62b17e2176401390031fba1f543a483670e82082c0088013162a3024306826717fa2334600840f16221bf433886250b952c462fe8c05215e2f9c0de8742919b2ff45f8820b0022004c1cf83ad009a17945f4832d0b960c4433888cd1622194437e4b158bee11b430f4a29873e0ec415981d524762b2238fc39f07620acc24984f301ee489c38f8bf10bb2009c80187450ed2240c5f382c514c207a4177490383aa490238fc55d0ade124c02184af073e0ec415984f301ee489c0ea871f043e1d143ef87690c72236c9208c3291b70b1408c82ee8e3f010c0ea8ca7092a2c5456882c50136041c61340f7a44e32d407b8c110ade157438f8c71009a12bc69a849515a11c7e0eb8c1081ef17646088027043e1d143a4871f06ce1e5c07b8043009a2f5c638856f0aca15742b581d503561d0c46cc1111fc503de60880270ade15742578d35092a2c545348427085603dc5eb803f013e31c40a38a2881ef15bc2b2855d0ad6048c22f846b01ae35346b080f7215e3f8a279c493009613cc60881d718e113ce2ae856f03aa074c7f584af0926012c020839f07620acc46d890318022e9c5f485d711b22fd412c85f50c1a13cc60449038536240c24a8b150ca62cca481c29b178e048c4818cc904b218643068d291a5a119456784d31325240e1608ac891b7012c02081d503a63fac013822911b60a6c4818bc718c2048c8488cc921a70b042ff805905de1d34122509183aa074c7f5825f04c6342c69681b10bee11b452090d30f01)))) (q (q (q (ReplayFast.packedGroup 6 0x361c80c8d7e8383016c2234051805e174c20f878d085214b4273805105aa2ff2028c1c102461e04042819900a2016466e90b518a901460e08123010a016c3c081a70332074c0ea82130f26097c3cd8c6500a21aba0e0cbe9182a0c9c0af81990382021c02b8bec8f27048c3c080850332069c02d87930f372a140af8327192d1e4e63290eb189d1d9e19581628d5f1064012442f8bd219cc80c8d8719ca05a63169020819735546ac90191aa1001e10d8cf5000e1b14674400797f2032c0b481c5000d05a6002821b19ea05a450c831f17f2032c2178d050d5e31fc0e981d5177e015c3c9876700491e4e20b841909051d9e10d8cf50426330c2fd8211193e2fe40198bbf04ee0484926813110351abe0cc81d303860d5c5df819700520484286852319e217e402d879b010510be35c8cf482d3032c10d8cf517f200140b48cc30fc21e4c013819921f62efc23687810d5e1c4c6768fdd0bd61d9c218831e82d31e4c013819906d62fe42fd879f18fe070c0e08bbf18b211b402c87810f2233b402786b92296327a065c21b19ea074c065818d06ae1f82065c1d303aa31fc2178169082e032c0128213198505a60e9855d0ad60754676816918b2140c278819f10c62184012416983a615742b5815d2266056a065cc7f043633d42fd823d000a10bc50c8bf90762074c1cf81d5082e3fac01282ad193e00cc35c8d05019605a40cf8c5920621afc6804169909e2134067827701522042065c063041a217440788d31112032c0b4816b2219286622c846719da26c62f58742885f31fc10d8cf517f200142178cc30f3f1e7c2368467177e010c676479f8bf61e4c5fc861f0faa1f647dd83670f3e2efc0d38780885f33d421790fb0fc31ae4682442f885e33c430c8cf50f26009c63f85650ad62efc23681a70fc233b435787f18a523f12357d09d04be1e0464f87131f763f7429684290442340427383090bd21aba3f0c05708da1e4c013804f009a327c62c90ed0e263f7411083171a021ae468286730fbf0d54354442f804e31fc67a85650ad611042fc84610a2241fc03285270f3a1e947dd87190f3e2efc0d387f10106120c21780d114891e7e021803f19da1e3462c47938ba61754676804f193d1d9e013804f009a327c62c822106120c5c3578d008e87129c21d472780b61c1e0de80868bb322540f589328927074c0ea90b0886716f432542d583721e0210dc6690009056619f8ae2800b124c0028cf917f205646768043177e086c22c846308da0b5210dc043177e013462c81b3009e327c514821e82b300145fc8cf90926056414e821b193d0b562198cf48437012c00341598aba15bc20f84af000a2fe467c849509260e7c1d882b302b2012c10d8b2104522b4210dcc59083e1f820acc55d0ade107c257800517f233e424a8493004e0e7c1d882b3193e086c5df80510bb20b540ac8327166a1b9450c8d008bb32efc64f84950bae087c568874904fa1e5c213845908be10ce7eb8cf085ab12542eb82d50332070463f846900ae048484f842685ab12542eb815f09ce10ac3cc8707043d086e01f800783ae3162002c493000e30340028bd3007e075c6364005800e0e7c1d882b30926086c6988c0d004e10cc658804b18da00146ae846b0bb20b5438f8d7085ab24ec16a8b1119a91c7e2fb911c8bb3001c1cf83b10566124c10d8d31004e30342198cb1009600146ae846b18da30fc11ac0550f210016698800508b2117c7eb8d48800b34c42198cb10bce31b409185d90e261c4438a8fbb0e4e043c3b491291aea001411a8d49097e3354131860d04b2480c15c90d11a2d12fe0ea86050f9a12fa11acc6d1a6215742b58503226e13c423a80d5165d00162f3800500b6016402b8d4919aa324430582631e6a08d468b830903624332219c12323061d241b3871f1aba10cc6a4805b08be021238fd1830e920d9c091846b1bba021476d8c3f00b235c449d82d519a910ce8c1874906ce43846ee90af187d086e6068027009e010c026922719622f4c636821b086617620cec057033a02022ecc1b30f021d0c231846d187e35248578d5c8867303409187130e221c547ee810f200a1da48018ec321de16b42ee8d5d1a2e35d42198d4921f2099c66a82ef00b2424c15c893b187d10ce02d8463036642945678447144e35e41c2850d0f3d086e0218bd30246013c658804d18da009c21984310bb21c4c3888fdd200a400c10d8ec30bba0c246ae8d7508e2352485286930ce635e22ecc459013b06cc044400789260e7c1d882b30ade1574003871f0ece2ccc021803f095e1e4c04e89b10fbe120423b8d2d0bb234a24d8c29b092a26c40eb8119119230823c9c03f0ece0a6c3c9849503ae41a487f8c648f27010c01f87928bb317642fc84611f6d2cce24980070e3e1d9c59990ff17963d0424a87df0bb2087c7ee87d50cc62f3c2fc84610c3d3d0638f800709260e7c1d882b30ece2ccc87f8bcb053641a47a040d78176046406b50698ade157420f845b095e2caa599c493000e1c7c3b3856f0aba41a420f8495095e2cca834c4590fbe2f1c2ec847b08de2f3c5e585f91f6f03f410f4b338926001c38f839f07620acc3b3829b16662eac08c813113612cce53481d5021213445994f41978e0134651c1d7175d31e63318bce8f27075c6304767804e2e9c0218041007e) (ReplayFast.packedGroup 6 0x20960e981d5105225f441281e7004a027c4b24671800a014410d80a1000e0ec41cf8671008200fc04d809f055a197c4578903116630445f382c5023e25940f3897c91670494628829512f6079c4b148af863e00141cf83b100a219c402082ad0cbe086c050809b000e0e9c16e82d911a609a4132874d080604944568b21052a311422e8cac915b26b43e8c1eb12f51e4e8b481e712f51d366008c0908ba30123a1c74d08ce1d0a3a6cd2908c234b23a1c45b1a8919c600286690e8607540e98671004a0014028821b0142001c1cf83a70e9a197c335879304ca098420287d1154a23423c9c3b1074e0b64481923711ee48923a6c74303aa074c338802508320014028821b0142001c1d8839f074e0a341568261115a1d346948cc90cbe0b6469a890305821e4c61948ad8cbe10646a28cd107620e9c16c8d6112060b0461d8793897223e23a6c41907620e9c32f82d9120648dc479845d199a30dc6a690e90e9a236a3a1c1d503a619c40128419000a0144602821b180219a449d8c088ce30014028800707620e7c1d3821104260ab432f866b05b2240c91b922511ea035460e421b8bd6010c23e87428143086c028800707620e7c0508211055a227c5908671052a23241098bf5074e47745f382bf114519c62e1821117e2035406788b11036131c7ea8793115902860288671008200fc45780510ce20e7c1d88041055a22cc01f800701420a545f440a180a219c401f821b03ae300446080a1116d2306600855d0ad6140c0d784f1143922de233831e916729440f381e9142a02644c948af98a22fc2338c1d303aa19c4012487183d2221a40ec1e703fa07fc550479388ba32a2338c5b900a20e9c438867104721e4c40e88af01663e540f588aa915f21c426888c08f27014408980b110e2131445988c9116e03440798be68ce321c420c821b000e0ec41cf82ad15be2c84622845d115e134c0f4881c843719c410d8c09000e0ec41cf821100220ab4656829515bd19c63c9821b181201440038671192e086c6b0800707620e9c16e8c3b058a2c5a64bc8c900a12c5e10d8d611812014400383b1073e240c83982591876351424984b900820ab46568295162d19c66b083b1074e334416c82c103a60754452867098a3075c6284671804a00fc3384c5d98120a546564b2196423002460c1ed118131560538628966b2cd49124c4783ce2132622c56f0aca15742b58c05052a443a5e1cc9d057e309a59ac9a901362b22599c99f01aa264a590c295194d21d60528b19004a492443a4b19a48a21ca56fc1d303aa227c45080249277117418f48d9852a26a23e8c295197d1c962b783b10aca0e9c2ae856b03aa0b6446c41b7836e0222218c1bd18b907360c381cc856f199c5f14143810a407408040cd80b21f44080405180a2001c3c9821b181235845e78029024603340a1843119a20164080874f0eaa3f741b3808508b2234c61d82b7092601340258d2d230632b2218c4190246074c0ea82130c320094026804b1a5a32b48c1874906ce0adc61d88d308b20cd60dc8088856f437c6ee4143819a014410d8bcf000e302409187931ac20ec40e9839f074e07540a188d305ba30ec16282b71fd60ab46568295026226a215bc05104362f3c06687930286234c6048c3b1ac234b415b8f6f19a10ade02a846921e9082e0988994828731a42ae856b08de140c0038c0908b211bc69684f1028632b40d9812301121c4c38a8fbb0ed244dc06a81d503a6106410880251ac2001c105893b18760b1458c822515bd082e00382b905dd050e01482b6819b014410d8bcf000e302409180290f2600141d881d3073e0e9c0ea8d4502860b6416e82130416105c7f584a7004a0ab402680cd08c6237c18f8d69086240646b6420b9a8a2f3c696845f0e49050e028821b179e1e4c6b08007181207542318119022230ea066cc69195a0a54105805b0822048c014839f075a359419a85dd062e3d5c3a38b2102861d0406686fa965f2fd466c8ccd023230a2588c029005e3002567cb2903da2992552c3fb1a492a162638fae948b1d8c1224a29805a00a45f84a278096421a50cc10f0f9a30ea46fc05b202242923c9c65f00090146028846d0f260012469c3b1074e07540888fd1066d218e0f580fa90bb34a43cf8ca6901f00bc91f47e197e230143cfc05b1c751e6e269831e8f2719ac5f14725a4160c7a357c0671ebd046605d811905ab12e43924051800e00140e981d500a20b545d38bc71fd62edc76d842f97ae19745f142d5800e00140e981d50d8a1afc35c82d51fd61abc2178c151a3e32e48bc8edb00b201546bf8cdd188a0d548a146af983232f48bc8edb00b201546c18ce10fba311a217c1d503a63fac20b86af2032307465f91791db6016421746af83aa074c7f584ff0cd6349460e8cbf0d5e28a476146af83a606640d381b3189e0d5c0c642d58aba15ac6858d391a820b5469e4051800a107c36286bf0d7201442ae856b17862f6c5f18bdf05ab17a480c86730db62a9428140cb8196184c3078ce08197360c30b8cd880a3001c00286c5019601447dd87d521ce1ae435f841f0aba15ac16a850123c2140c32f8d831b0e346c33986db15490b56002865f05a9032e01786b90d7e174c38983671f761f6421490e709ce0b5446f85f90bf6032c20c865d1b1e10bc6c542d59b06)) (q (ReplayFast.packedGroup 6 0x11640ee82c7823a33e20eec05b005e021480987130e2212dc2598fbb200a448c0e0413781f611641d881d3073e075423d846f08fa35746a48bd30bf204dc60684a9154a01240758113025630fc67c82af03723fac0448711021e4014874907f19aa01dc648413781f611f45e981dd18da06cc09b8cb103aa074c7f5802908de352402d847b1aba17e422c80870e22043c802907f192201c403b8c3f19aa43a467c41dd826e32c402780fb08f635740e986bf1aea13fc3b3413781f611f45e98029026e31b402680fb08fa2f4c014847b1aba077415ec6bf1ae9077609b8c6d01f611ec6ae81d309fe058c19381db8d8a345a09bc0fb08fa2f4c23d8d5d0baa11bc6a4805b0bf2116487687110d7e1b1435c90051aea345c6bc81c120fe14348a584fd19a903ee249831f01f630fc03a806915a503ee18f849301f63244035807915a503ee15e8d310926002c07d813717a600b40148cb1181a17cc3f3413781f60af4698849300160ec41cf8137011e04bc60682b30066236a09bc49300de352407d8bb302ce0af469885650ad62a941d68c0d012600cc658826b1a2e149c89a40fb857a34c45d38b3515be335410682bd1a62124c029839f0aba2f6c5528c0d0176078440b81db03ae077463691150dca26445f1809317a62f7c38987110dfe03ec09b82cb058e1e0c3ff86d697c7068c4af4bdf8926014c86e4bdb966a2b7c15e8d310926002c0478bdb0e361f9c2f9827697b7124c59a808f01de04c21d6c16715be335415e8d31074e0eb455280b5181a07840eb8c6d038a345c1af833d13012ece15e8d31174f044c552811718192cd60778adf19aa0ec41d38cf905ae2c5e15f81e114a52b7e18f849300f601b4569cd4908c62f4a493c10f048923de0298605013632440388c3f023a491c3e642bd863e0af42348bd2857b124c00583b1073e01a4036806f00d630fc66a8d491922181422e8d5d11ee09bc15e82b304de04bc7ff8cf891ef324466a83b1073e075447b8c0d025e0abc07148f783c202ec08b8fb919f1124e00289271aba0ec40e9839f03aa124c0978bd3063e11ac6988feb009212a447b4493924e35745528d31092600f45e986fb88d60c7a249c9271aba2b4c6a490ff1ae217dc20c8aa51a62174c0e981d50926038c4818025066e0a3466a8211187e32c402f82cd00761bea569c9271aba2b4c18f4aa580922a92569c46508ba2f4c698803d154b12a481c4a5187620e7c0ea80e501d2011c1574a458e3634c42ef81d501c601148b08c6c924f249c5e98fd91a92001c38d8d31142b117c18f4927924e001449dc12f007a02c2493c3b1073e07541378007055e04bc01e80e29207074c0ea821300f6009247bc2af01d523d62ef803b2036400a37dca45200516be005800482e30c8c28240fb841a1c8c0878245048203ec2d781710df5236e8b28cb091af489c14e8c9e919307b454c48c180e60442459caf903d6297a456c1e7131d21d66a68c9301363362412c58523a5208e67a846519e11f8603d90728ea307ac4cd44fb8fc2302215bca5101f22b4a050c051000e014c5df8ba701422eac03984fb056e2f4c14d87510cc22f8a3a8cbbb177e18045eb42b7856e13ea338c65b17ad180616090d7020113ee00380a1175601cc5dd8bbf00a22e9c27d82c117ae19945f144fb975601cc5df8bcf00ea180413d84fb0f3611845e544fb975618040398bbb00a601d45e58605048a1d443b4882517a61d3c7ee8ec3176e17b400584fb051a08ec1918ca289f72eac0398bbb00a601d45e58605048a1d443b4807117660bac1fc88ad044607ac10281fd131e257c27d86708c0301cc5dd805300ea2f2c30282450ea21da44128bd3001618041758823020a401a411c1eb14a505361af833d15ad0026004814c8143001c0508bcb00f22ecc5df807b17760afc1d380ef07620b5c411482585360bba300c28d0c01208e07780510262204e0f0897c814303bc02880070262204c03b80a11775204e22085650ad62ecc3a6c52703c219c6288898c8c030a545988bb68143001c5df8605174e02ec0288053212641ac3aa84b90f462f5c05084470c0214345ef8663179e1afc87b8bda8143118463c409b834e14448c24051800e01445fc8121022e2efc0348c2c80a3049c092811f174e01a45f3400781360144003800504360284055903d000a0e7c1d380a38cd6102204dc00500a2086c0508007015602a405181d303aa026c012881503ce204204dc051000e001410d80a1015602a440981e71031001e00286710c8e19c400280510436028400381d3074e075404d82110bda0104137823b004a10644118f63104a04943a64825924e0ba446b4823874e3d8c2668721903207ac419409b8ce20014028821b0142001c41281250e42026c14a8823007e3142411c31f000e0a5400284931faa311422e86691959026e0e981d51046026c43a482383a6075440f897b104600940f3809f12c51c86003812509220014028821b0142329c59088c900660ec41d38c3301ae1c843a48ec31a5a09a416b8cc9057e2cd2412c051000e0c7c459890317ce230408f88249183133433848b3800a014410d80a107620e9c46082dd05b2234c45948c1800a014410d80a107620e9c46490ff05ae22ce134874c904b0014028821b0142001c4818be7104a0b14457c65f1821) (ReplayFast.packedGroup 6 0x33c467e8803096e30b238ac02f005a33b464f8515895a0aac07544b782560432259c0590016009c92642b78416016404d80c9056e12cc0058027008e021465a91710e4912ce15b8059019200140ea84ab057a03ac09582ab188232d4016917101090ade02c800503aa04043008755051a0d9c04280270231082e04d800503aa33343cf8c9d02870aac0238119895603aa04dc00700a2014c28a811900e601c427682b70286026c5fa8ccd18f600a42fc87db0109026e003811900e613b428a82b7028601c402980510bf6026c588802900562fe46028bed041630445f486af203e17445fe90311829026e003807100a601440428711021e440c25982c119e2026c63f44b3800e01cc03888748287001c029805119ea30246688d610052050a105cc0917da2fd460c84650f91046628a820b023235146788005000e014c00580510cbe301461b80051a9a12dc87a84b3165d12de22c846b09fe34a2259c2c5000a17b46ee87150ed20bbc146823704be1b1468741198a2a001c0298051023211942fc84b700ee12cc014808520261c44802882320fe308a411c00700ee001425c88230cbe324a411c5f920fd1f9e2fc90c6896717e42328be717da12cc3edc711200a41fa25bc465000e014c00284b700522f9c5fa8803115d12de003846500a60144002856f0aca15742b580850e22043c25b8c2d185204047f1865d189512de232800700a601440428711200a043c00290c9096e119400290e90cbe2cba25fc491049f174c213411999ea30ec604800508c6046425f420b8a2a001c029805107620e9c51482b7010a1c4c7ee824f041613b416e424f9a8a33c462287c31951082e003820b00a2014c5148515056e02143889005049e13b43cf87da849f001c03e8277049e01dc02880531452001428a82b7010a1c4480287131fba006467a8cad181230ec646918322f6046438b8d2d0bba35846b484fba256359215bc46308da3512105ca292046145402884ed0dfe082c2318c45186e0adc564420b80a2145451484ed0ade159403e800700a615742b580850e22401410584fb0fb6443a27dc05114521bfc811800700a6014427d9179052a0adc61d47db984e432465a46ff904633c46168cf519fa17dc25c90128a2b01f4003807b0dfe09dc1d3807507620b5c029800b000a197c3f2851519a232746618bf50fb633223f2c46f1361145600380530a2a33f46b08cb5182234d43edc46b22f114565149023000e014c028876b0eaa0d9c0428515059a2b243ed8b2108d631723edccf508d633b23b5c5ff020209141668c2c8dff001c03a807b00f2014c02880050cbe1c8437f8cfd19da330c6168cf517f211ac87a46ff8dfe1dac6208c3b18524494619476b89661c441b3810f0fb21d9c3f291591ac11d9e6688cd921ce3322390c46f09fd1bfe002845909fe11b42d7c4691a59145661d846b186512ce0448ddd096513fe2538fde89db197c00244bf8cbe358225bc65f19f90eb602383ac896706845f64493830e072a243c2bd00a10eb62f682ab046d0b2e0f48898858f1c840f48201110d0af6255903883bb04a400341db84361d0a0d9c4b9156d057616684b916b629e209bc00b007a001a07dd03d2001020e22d831e800b03ec0028bd308ee35242408d5d0bf211640e980830f1e401483f86b9192235e4362806b1a2e0d5c0e1818c810703ec0028bd30902357409b8d31010632c42ef803b08b2074c21490fd09ce31b401f815d038a076a002c0fb09a600120b9c4590fb500160028d4900b604dc6988083196200ec07d84590aca15ac0b98c910a4e069c04380fb00fa001409b84831a9234c422c87130e223eec8029099214a35d484b8d7882e703ec03e8005026e120c6a4805b1a62020c65885df007611640b984ed010a23d466a8713051a01dc7dd8a45000d05ce1638c3f00e23eba002c1371a62020c658803b01f61164002914f02e631b40418cb101f604dc69885df007611640e987131f763f74214822109ce0c240b18f470b5d00160b98c6d0832014c02c8cd5120601140024173810632c407d84751aba04dc69885df007611640d990fd0f221e6402980550e3230fc90880888107020c00580470009020e09b8d3101f611640b98d5d090211d45e98d49005e016c04181dd1ea63c8468b8263037a0af404341dd81f605cc6ae848117a611d46a4805b026e34c4017845918da077413190ed057b33e466a871111ee043c25f41dd82e6357404181370ad6157428185e7073e08e41928d170d7a35e4339868d0cda3ef2041c0fb02e635742408bd308ea352402d81371a6200bc22c81d51aea42643cc871903ba31b40d9808302261314072805083bb35d47a986c31a2d05ce15e817317a6102c0ed4173826e34c42e9821101f611640e981d5005e05cc6a48419004a014c03c8791192231b40d380870e263eec214909909ce1d9c6ba41738bf204dc69885d301f611640ee876b019203ec09b805b0bf234c4017840f08b230fc1658113010a404c00387130e220d9c0388073021e40143ec8c9119aa0704873906f0a2a16540b984868597016c09b8d31005e03ec22c82cb0e22457a165c05b021e3ebc08680730572091466a41dd80b604dc698802f01f611640ea8c0d03ba30fc09580e5150a12440398427021a33543c782b9124d077609b8d3101f6))) (q (q (ReplayFast.packedGroup 6 0x196c04d9237142e079c52940cb874e0ec40028095012e01b416b808d011e01ac10d8ced1866332464282bf0346285a04bc137012d024604a8137000a025c1d88565074e15ac037809100da01ac047808d05ae149c56d8a1b03b5025609b8005012a025e15b8006812b067409b80050aca15ac037806d012e0254034806b0a4e032c1d383b105ae26544b08979134605b40edc4b318fd067600285650ad612c4003805100de01ac293819d05aa33c463f81db0a2227b216ac4b1000e01441d3806d076201a416b82d5033a01bc2b2856b00d6149c00281db09662674049916c896731ec15f8c2285ab01bc2b2856b00d6149c4db8995137a024c29e8964833b12c4003806f0aca15ac0358527074e01b41d8806905ae0144002865b013648dc16a826f1329026e1d3806d076201a416b806f19e2330c04d819c85ab001c0378069074e01b41d882d700a248dc16a89b7137a26e42218c44896304dc15b8004890f19a45e7444580ce200a16ac05107620e7c4d4899504de0ab215bc12f057908d601d85df20050676678806719fa01a40358c2d0ed631fc25c82cd0eaa29e456e87a3012611240b68a30828719a400241198c8e0392001c0050cd2000a065c113090d027600d902c813717f43028cd881131e6438c80888007000c23680030136001422c90ab0b5d000e04d800319ea0274696802f028633440ce8d450196049c3028059010a12cc50c87108197000c0a18cd100b2026c67a809d1a5a00bc03e80050232032c0428cad0e2617b41d682ab04763eec13d8323064a31a48948d64833b000c0a18cd100b2026c67a809d1a5a00bc00281d5033a002c03a8119019630ec0428cad0e261c441558fbb021e03ac84984912231067620c80030136074c0ea819d195a082e10880470049067604d81430006334467a8059013a34b4017820b010a1c4c7ee8fbb0bbe032c2148221008a052c63441438006026c67a809d1a5a050c20c890300f601140238c69195a177c105873f033a344c02b8c8d119a0664044883b0e25082e089811d1f5e30ea0cec003013633d404e8d2d028610644818047195a177c022819d18d1050e00281d51a8a082c0a18cac8417016c04e8d2d0196011463481270bbe016c0cec02f010a1c4c7dd90fc8197027469685df005e00140ea8119010a23d4389828d1f7639a4075409d800a074c0ea8417009212b40759039051a0aac0898cad005a02746688213120600946a2805300e601dc0428c3b191a1c4c3888fdd200a400c86487170bba35846b480cb09f50276016811300b2021438987111fba043c80185ad0f9a04ac61d4003813601f4002800308320274013802f005a00ac481843104150276002865f0136000c04e823508320adc4818049008a011c676819d022604747d78c32856f026c001809d046a00142188cc9056e01646768c33023a0b5404244318bd635ea16acced246e0b5211ac005095603240ea800b00a601ec03a80eb20720aac08987e5194e0214664917118650276001809b000a075420f809d046a002c02980750956197c15e80eb02260a34155808511ea327c5e182d4846b001432f809d0ba6107c0018419013608d46618059086201143c88c588863001425581d303aa0af401280eb0226084414688f5193d08d615b9237046a015416a811d01090b563888367021e1f648818766846b30a421880591ebd02760018419013601ec4818045013a044c16a811d046a3ebc61042d5822601ec7d7811b185908d611a807b023a1c7c21842358832240c023804500f61f7416a8113000a12ac074828d046a446c61342d598b20474610409d8136000c20c8903008e01142e9800505aa0274873865f18e1027604e87131f761e32218c56f0aca15742b582b71fc50b5600587d50fb23eec7ee836708520214044805703320b5462788cd08610b5616a84f2833b329c63085d51a6a17dc30f87d50fb23f741b38ffd011206746858199119a321216ac1490441082e6538c610bda0eb4155823b064609ea001c4ed0005046608982bc8007026c0028003022604646788cfd00b60af401385f901920014024804719da327c25580e9051a1f0c3a08749200a1e5c1054119822600142b785650aba15ac08e811905aa3f8c15e800b1f5d0b562fc800505aa12ac81c80e9004e0124023828d194e175491a42d58bf2016c064802f21ce1f543e98fbb200a082e2228447096a12c483c4119800a353425582bd154a03a401380471a520a3465490e71fc21f0a001c09b03a6082c10984b7000604646a685f705aa439c2e987d50fb23eec1b38429010a0224273805300ae0664644818d06a6343c0d8908d18c90b5600281d303aa34a420b8049004a145402987c48233032400281d500b617e480980850e261c441b38fbb1fba40143ec844702321bfc16a8d350e2a12b43e1828d01d50b562ca85d305aa109a37fc595019201240238d35196a174c8aa82d5890a448a08cc0050972439c3cf81190092011c42e41198956075437f812b01c9000e109800503a607540138003005e00b438a851505aa1bfc0398025082e217415581188a2b15bc2b2855d0ad6075488785151a511c560ea8d350a2a32d237fc1d51866145461344b78416026c00281d5096e1bfc0138714896f01cc15bc12b1f5d082e04d83b1074e0b641058059056e) (ReplayFast.packedGroup 6 0x32d665a899499730ba41738ac893a718dc1e589d2996b0b8c4c94cb1802e002c0b14cad94da079c5154ca9924e0bdc63d87748daf3e7c36b4ca785ee31ea62cc5f10d1d2dc65b88c5916e92dc633e8b70994700340058108993f0e2c114809f04e532761e2857f233d01de12a87db00ee071a642cc8523dd30460bf8c10992f08040f48aa0992707a453f4c91870602da186c17718190c2e185830d03bd14268cc854b20c612d48ca850896e319ec5b84c8d859a3b2a644c3bb063916c610685b1048532161e38c3698e33eac63846758c2a19d263fc38d242931ee14083c30e0531e62c08fac924f0bdc1b7892698e30f1c36c4c6d8b6617b43af4c698b7e4202632c3d9076d318611382b0942f189450b4c5d80fa0722356c4df0d59316633f8ba298a3166c55c477b98a21dec5b44c5186ee0dc45bb4c4f86060d82625c2f70635311612483f51f510c163658305076d310600e800f01c92e762cb859b173930fe1f8920898772dfc61bc2f7059130ce108821304e92f4e0a58bd2985b00f40724c298bf6091a613c3d108110b2634e82c88e0b10443824c2387e20e042024c21829619fc18e4c1d8c16172a5f8c67917e11dee1b98b66861b0c44186877b053d0c2e1e1830a983319cc88f86a8982b0c3c14f470580ce1c142ee448785b20e141d5848698230c042434733870202da185c72d0e661de43ae830a872b0b641ce840286170e54185829e981b0fa435090470861301612882d698030c041db45518c9a15425fec2af008e2fd62f3823897e3086418d4bed9f0e2fa67cf91f08d03052c3404b2f965e3e1a5f3c5b30d1d2f8e2c28bdfa38647ea5edc04f22dd2f5e2f1868e97a73ecc18e40ad801e005c0564bcb85660abc0bcc04702f12f0e0238045065929e634e8a78977f0fcc1e04bbb8042004c07148db8452236a2b3c3d70d12163c37245098b1a12bc2b38508976f2b4c020832c97670f3c8174baf89ba10b47e34ba79716034c5c44b81842a084c16c4b5b9dce3a8414e8e1895a70cb45698236966b417c1514b2f8fe6166c8d442ff8d960bfa309c2dd05ae184c12d4b218b1a3fa2588c167047a0d7a56fcf610df12b4e19685f106610b461f680f50ca6166c24282d0956f0f2c150905f0db11d7e13a827d00da3f32167c3ed0ebe0b3a164c3e51eca1dcc1648778937b26f414f4aab8c2a1aa2552c5570a0528662b4855b0a0526a650c803d135126f610c89bc8abb060c90e43218d920f5419082af0aba0c9437243498ee60d22542c6f30c8a19ba53cc69b1701291640286ea94530bec1af4a1b8ffe1b6208cc1190559286601e80ac942f188c2e549ed807a02ba4dec141065926e630486a89363202c25849a9802a03924b0c27d04ea01b412e492782d60d32164c2c90dd1240e11182b091ef0dfc24948f58c0e172a46fc3d723c9236e0a9832c8ddb166c376434580d201c40e442cf868a0b3a457c0690161221e0e881cb00d602c2164c39505920d2a43ac1d305fa3df2069c4a10f0a034a42ec21906591276313849c81a7160431b80d2907700840844823829e0092401c48517150f8616c880305b90f761f083dd1529200e039825a8fcb088c13b42ff85fe0eda190c3d506411f76038810a8fb701b412a47c585060f540018f8105590c861578321076d127612480ab04f5034e069849c8f871d745cb47b984460af4196479982ae141a3c8c28905a91dae14182ae8ecf195432b85ca833b11740ce409b8c0a026a3a9c5fb14811c1e02c87068e4f118c393473f88c6237a392c3c324251c7e01d875285bf024c16f47178b363db238ac3d523c51bfe23691488ce3016474d4039807243f2323c05f212512c62cf84b088630fa4218414380de050a2eec0670f7116be2f892028b5b11a484c456f807244a22b5c06b20a515961e5921e8a7b019438b45158d7240a20edc5ed03b504de2f7813689f7013c8b244f387a62aaa276c26f22fd12de03d9060896b013c82e44b39fbe42ac15644b187de1baa243c24920a910c62cb91aa868b3d9437483450ef110be1d28399055d002605d803100110f063798fc085ab0fd48c742bd87560e6c11182ae856f0b6416e80bd239d0aae1e091ba8417191c15941dd844609f20edc047055608ea0cec02f0ba617e40ce80870e261c447dd9005085214d40e0419d8bf200bc2e985470a7e4224214416d80b2440a0a1c477127504de026913a814301ac09d81bf0325026e83f90850d2902560e981d50415023e80a824480a701c4088404983d62e22001c095000a0ec41d380030cbe0b72001c0050cd2026c10980530006023c04a8bab177e02840028bcf09da2f5c16285f700922f2c20c8903086201145e38baf0197119c88e404983a607542208461097223e45a980250092120a04dc003011e02545d580051776017c04d8bcb02862f3c2308803085d026e5dd80a1177e10c432f8bc717ae121c04bc5d308ce3d7a029c003011e028400284ab177e075400d800b00a603ac14682ab176e025c22c90ab178e116c233823517962f3c3a08903021e2eec0808670812f023c00180a1000a002c3cd82bc812b000c04780a1000a0254005812b05790256001808f014240dc001808f02560282048c38d04e5023e04a808f00d20772047c095000a0ec41d38091012e01bc036808f011a0b5c065841f0e86)) (q (ReplayFast.packedGroup 6 0x33aa0dac7d30f1e09ac130826f0e56345466981b51a8e42dc137826104d61f4c3958cd30f1e06d46a3860500ce35ac4f482450eaa1e8c31c850d144e27be30789ee944f334c1d983a905b2358c2228c3d00d204b408580bd136b302c68a83a10752100c09283fb136927be36586a693d309bc6b5826119a61b3415c82c11ac61736307865888e71b343658211082e17cc2e541b584de0984669826b0d9a0ecc2b683b50ac60ea42ad8569042210642398d2f036a35ac33a85cd0be2089c2808d6709de14b421180350922302c83a847705ae30f415f8b54836b09bc130826b0832345436686cb07520ebc108869706c206d42e585f10d6e359a225c2b90cb106d6669833f07660ea430882d91ac60b045a2844b01562d245168513036a323c0508c6a88e710646698d150d9a0ecc2b686cb076a158c1d4855b075e08442f984730cea172c6b583610c220cfc16c8d6305822d12395c6cd0ada0ed42b1855b04221cac20c88350be619d43d74835906a331c68685fb218d20d620c86cd0ada1b2c1da85630ab6084441a86750b9618444f489eb8d7634fa4f4d0e70d7636124f3cd7321ce34ca41ac5ed0be220d42fd88378d82337a41aca410d8235da395c72b106a20da4e2cd4b0cd6356a41bc837135f17e42fd8cce906f29048638d330cba350a41ac6cd0d96084420b85f30b96183c3d7480f998e1ede35d8ce28f5f1b143cfc6b91a451cae39587378d8a3442395c5f90e5629046b9866b1b111cae2fc90e70c3e173c3958d330cd6350a395c6c50436346232ad005021e43a466d90c9199d17462e985d11a7518be1e98d3c81fb132426a86650cc603a407e8e36843b1cac11a40fd8c5e135426480e90cca368c26a84c901d2198c32f8665099e44043cf80fd1c7a03a410e85cf1c6a385c033808f0572043210ec069043a1cda2afc7ed05d908767ef8043087610e48b380af0bde161c13a81c50abe141207ec79f099e440426a84c901d2195432f8665043a03f239bce3508ba38ba10ed1010e6d03f626a84c901d2133c3db85d501fa17ec3d7861f1be61f5414b8fdd043903f62ea8e151c260a5c2fc80fd04391ede26484cf0f6e38546f98e0b0f5e3f7c2e98e2c8f6f173c3db8e131bde1ebe02f87ae8f6f37e42e780611c2e1ebe15f808e8f3f133c88084d5099203a432a865f0cca1b7439b8e351c1e17e407485d50c3e1f547ee821d052e38f210ecb2b165a08748018235090a160c1e280370f6e126239bc4611c691b76036804104c202c2343c7ed05e519563328e248c5f135426480e90cca38943cf84d5099203a4331865f0cca133c31786550d0e049c2fc805b00fa03a44d789e913ce267424283c904ee3f7c4078583093238b43d78b250e6e00ac0ef468789921354332866301d238da32ac4651c6d18be26a84c901d2198c33284cf0caa38d430890ff089e005400585a10c5e11b46058c0908d238ac21c843b09f2195e2f78d388cab1e7c03e84d5099203a4331865f0cca133c0938835106e26bc4f38e3d0c6e27bc2c58fbd09e61b741cc839d07ae27644e282e3133a26dc13b86550cae0b5c513868722ee37f40a589ea8f3f135426480e90cca133c83e8e350992135433280e91c4a133c26484d50cca197c33180e91c6e049c232879f133a26bc4f38d8304be382c5928637005e00ac4f78e071bf6162c88a86dc9b0701f413e8fdf1c7a2c940178e2e811f17ec0474d79805e175c2144179864a05e2285c06b007e142a6bacd751af237526bfcefb08b63bd26bcc4691e5935d622d84631b9d35c619c810f212935b603480ae9ad300a48724d6580b2021231cc605204d03de24a803501ee18e26b0cf1908b63c526aecf3708b63d0a6acc8050fea20926aac06d06bd354676b845b1da535362d091da9a9332c47e54d458b1a14022afc55f0b55350675f845b1d7134f637a86e09a73161c7b44d3585f60dfc8e84d3187a24502206c3d30de6103212bc60b089d07961f781e484ab095c12a85b31ea112761c2849c833b016c0ce48d3a2ee234a393c02d0e4d30461c28c10973b164c5ce46ed87da1bb21d8c3b1000618cc1cf82b29703167c8c942b797020ada406c3e9101934960b391529a3f0fa45a1430583a60c124ffc1ed03fe27fa68dc32f222a0cb2672c39906c5253e1028ce48a6f14dc2a0894e8353053c0d44d178282071a22ac07908a9344e30c85ca8c630a2c3184d0f8b661152685c3a307320cba682c2111a091d9616087649a0b085415744e58bda192a0d4c4e503513406101900e9987330c4bd4cfd8bc6179c19747658bfe1d9221ec5e5087933e60f685a3208607fc4af4cf58a72150c55e4cdd84223372678c43b0022172a676c5bb0b8e192a17ec5ed22f906a617e81a8886716cc2194ce9808610ea670c20519c133960f6888299c307b452b4cdd842609ca464c205119128160f6820503fe28122f5c5eb086d208e01f8823016533664ef867b13c9335603780410161334606780d5130d32f602088ae92d3168c102859103fe25a2174c2e9197932d62f3912080e701c40398a28940f080c1028a0695b332d456c4cbd94ca29d4172898295b32b6465e8acc996b32e465a4ccd8b7e16cc3464cc98a862b02173c97914ae0b9c52942e985d22984173897a85d30b8c174897c998712844c84cbfa38e299265ec2e51335) (ReplayFast.packedGroup 6 0x11146978c1d805e2c52222ccd300b233dc6b181010eaa0d9c6b48c0b008e1e8c2ff8211082e17cc6bd8d47205612e483f8c3d191e2d3c2224c09864612d25a7c071005200ac605904d18d52cae224826d00c22f4459584691a5d2d163358d5e96871b341d983a90c2245dc16b865896571124136806117a22cac596c4631a8d2cae239844904da334c0308bd119ee27a430884b51ac60c8c0938c6b005606ac0664b15824e3592222ccd300b233dc1d983a905b2358c08084450eaa30f41b380711ad202148598c0a93d317cc4f48d7b181527a61d983a101921c8415948f38d961a9c354850d06722caa224c44900c209ea224c6230891217e34d8d90889308442f38a2f13d223cc22486cd0d9611cc2e5885f122b19b46ad470f8962167c387485f87520ebc58a802f08be217c1b08b2d075e0ea41b086270d3a2452596cd0719c61814313891506ea3e146c882c10cc2361242fcb1508be1b2c35386a9030e06f4313885e965742b431c4b158cda350a4f4c9e900c22f4451cc66d17c928be36686cb08323072516c6cd0ada0ed42b1855b1a7e34ac20c8674940b1b045ee49ef8d762f82479c8f31a1a11cc4f486231a2923ce030827b00c22f144f78d1108be08442f3862319d6331c36683b30d960ea42e58a0505b23474160862711e528163308d2693df1b343658211083227a468a85e7183927a6030861d04f524f601485cf162903fe23580fe923b3eec2d6444980c209ec31184488e970d1c28b874a8d43350c22f8be4889308441d783a906be018413d85e701521b3436584730b9609ec2b18569083214bc1d783a906be189c224891d0d422f846ab845f1a7d1a86350833f068e320a48ecbbd199e117c66546a18d362472224c5630ad2106429783af07520d7c48a893d0d42348c671833d193102a636589b880c30984135806108b21124054919b075e0ea41af85630ad226d629386aa906f118468840a9965a02a23dbc52922251d2e1608b488e57281c64b898f03d6278a34aca0520ce19560f381fd1541148e69386bb1b211126224806108b209ac86d87af015111261358061089202a2225c46108ce34aa224c4610e6d06d68ad82b281530184135826104de0ecc1d48d1519a633dc0548d4700ce18140da8339067e35ac22585b30c1e0b646b182c102021d543d186ab19ee116428684490972116c61e8d2f025a456c4da41b58a4635bc3328cf719a60ecc1d482d91ac60b040da452399a6351c1d983a9075e0d8422586a50c1e0b646b18cf7058234541d083a908060fec29d8b4e889711cc178c45b1a5d02a61378cf704c2334c030845904d602a417882c1057e358c8bb8c3c85e3334c68a8c8f067a0ebc1d4835f08b20ecc178917705b206d2178ccd31a2a323c19e83af07520d7c1d9844a815309bc1308cd304d63454030845907660ea41d790db1ad60d8419f80a905e2112e16b81b599ee34541d083a903690bc6054826f04c2334c1358d1500c2116486d8d6b067e0ebc1d4836119ee0ecc1d08a2d05b206d620183fb168502a61378cf704c2334c16082bf1ac628b461e406184de018405482f11a8d02a6030826f036a043c1358d1504c2334c67b80a9191e401403386050bba425431c81010c8e0ae419c87b70a1a420c6b142f180c209bc0da810f04d634541308cd319ee02a464786cb05e230f415f805f0c8e090404585f50672148c6b542f184c20ecc1d48a2d05b22caa054c6cd00c61a5419e81010bea09042258d6280c306d4087826b04c21b341d483af13d201841af80a90bf643a417886cb0ac615a46418c2500d2195464c872b1916149c03386b10202183c64a472b8c2a11dc19b46558ac615a434b833f216e14a41218c8b058244bc64a42f180c61a543d082450202347469182b90b9902a613083af075209ac030835f036a27a480283b30d9631f405489af199e019429e844719c61434358860f0ca902a6030826118fa09ac66383af07520d7c2b185690152185467185290a260d0451c80ab16f102a620c86cd0d9608442e585f1106d0186130826b0e561f547dd80610bea17ec17889ae80c309ac0da89e9021e1b2c03080a921d2091412382b906721edc3a586150a47148c358474ba00a043c08082470672091415c86ab0d9a1434223874a8f6f0ce40da810f0202401413587b71a4630c468e8a2d1a22203e35086388f6f06d40878101200a022c6248d85145a355c31c850d21a902a6030826104d606d44f490050152333c223850d101e27bc3db480f87660ea432ac2d90caa2cac61547b784c209ac40740a984c209ac66380a90f6d0bc6130841900821b34365855b0ad2084423985cb199617c41158cdf0ade315c0df813b227102a623b90da80c32cb422b8b2d0002098413589e90e561f547dd86cd00c2019c05482f105821d2e2e68d4e85e32d141d083a908060fec0dd8a2e81530ecc1d482d90c1e11cc69585d30852139c3c6852d18ce354c0df874a80c309841358b45165a00044f4872b0fae1da43ea8fbb07660ea46678061185602a415c82d90c1e11cc665824f09220fec17882ed024a0a3483a8bf68153333c18f8061185602a40864a2f969a02ac5174b558d76355a5a2cd1100ce331a596c26b0f5d1b4633c86330da12cae096810c945b11dc8bb4a278c2219620dac26b04de06d467b89e98d8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc622d8c03186a332c6778c63006202ec10682bf0e0906de22c81b70452013c020806f0166335420c83b30ada08440a1812d018e009411981a9222508ce02783b3074208cc11c85ed056506de0db808908da34bc044804f13d213ea131c6bb0d66343419a8d3a84bf1acc6c04229836e2f2422c804f09f617cc1d983a10e4206d2104c12d018d06de23381b683b7106402783b30ada0e8410881430166031c1598025035208ca0dbc08908b211a45e8806f0412013c044846917a21164037804119aa106410882450472334c08ec20d061202cc0cc840f076615b4096812f187a302c063805f004a208c0998c6b001313c400440898422179c517406185b20b0456b404f809e022422c907d01120474027826300c22f342368d46811312a4114804f04c604740448d4704be34440ed84ad1a9e06dc87344ad8cca356a254c089023a33cc09381da8113076c027825f04c6084412285f1095202220d2c057034a03fa254c4a9024e33da254c12719d61b046814089809e098c12f81db042209142f88229089200bc68a8d67037a022429644498d8a109635f8d208453109408e804f04be098c1088d2b1a1a34bc12285f10451109608e804f04be098c10885f308e6091430b8d1116aa351a0dbc7d906ce06da122c6cd0d96106468942298d8234ea0edc11d009e097c13180610d9a1b2c1088bd1178a2f3420c8619048a172a08ec11d00c208a45e481db009e098c5e885f904be2f1436586c9084a1b045ee8c590d1a0cac273910717611096027826300c204745e8825f178a09162f88a048453013c1318061023a2f4412f8bc508e6185c4f741db809e098c030811d08c22f4208ec463023906c63328d6e823b013c131825f023a34540d885f103831b0c6b341b1809e098c12f811d1a2a016c22086cb0ac615a40e08d2f0362359c35b90171ad506c6017804f04c6097c68a86cd0d961b2462c868d04460cac2738c6b0362021c3898fbb1af210946af84910c950706027826304be345423986170d7a35aa08ec6c5009e0474239861704be1e7a08ec4650bf2016c027825f048a07046758d0d1a42076c1148223218e00bc3ea87d91f760d9c12780850922044c091811d17fe413c61841c1833a07020edc6cb0d9231620e0c1bd048a34ec23285f900b6076c22481c083b71e943d187190fb2021c3c08a410056300c6998c630656076a224c50d009e11942248c8713d61b2c30b835d0d61112628686cb0a7a438c69f4245809e097c12286c11a190916027825f08ca016c01787e70fb20d9c04286c1024e33aa0d0c6cb21c5013e0d0804f00c22ef41228ccb08660674667443388321b342b683b50ac6156c10886b919c619d42f88432848b0684224804f048a333c2b18417042217cc2ad86cd0ada0ed433a8ce3066a1acc66f42458342013c0308bbd048a00a40158bf718ae12a409b84338d7e337a122c1a1198a01845de8127034211240278061177a11cc13686cb0d922c9466b84a70d7e10cc66f87e518b109063658aaa834301840d0804f04821afc5ee4241866a11220d0c449066a013c120810f0fa6091423281a1009e09142328241021e1f4c2fd8449066a12b48b98d02895b112402782410eaa0d9c08787d3048a119419a80591ad21d4c35f8c17095a076c6bb42458482043c3e9804f0892091419a85fb0f9211ac86347c98d7e34ea2e8c5d308d6426a122c6cb0d9209142e887210f431afc6a945d18ba2116423787531a9517462f983b30742156c2b4903522b614141598c088483013c23684490d961b241228449009e090409d81a10fb20d9c60e80590892013c120813b0fb20d9c6b487d3200a040487485fb048e0ce40b682b91a6e30d460180bd0ba21e8464380710ce234ac31c91470a1a044c7f680850056318a338c6cd144d174669b86cd0b9a34fa0d0c5d10bf6187a09dc5fb00b233bc19a8d0322e6174c3ea87d91f760d9c84d856f01fe139c62d819900960c8c0b0813b0342320219ac6cb0d920912120c04f0892090419a85fb0d961b248b982451a050cd623987d3200a0cd467f86110c1e33cc8528d06866b19c461787d906ce1f4c2fd833502261f240908bfa8f9340142f98d7b017a33cc83f914700e2320230dc711200a422c31c44ad8be61b343648325044635dc60b84ad0c9509161928c5884830164080804f21d211cc0b682b90bf609043e987d906ce35a412286110c1e186c61c8d57180e1e8409580bd0fba322a30dc473009e17ec8748059020209043e987d906ce35a4122860f200a091c19c84490c7214342fd907f0dfe429464c8c77189201c47f64245a00a17cc6218c131af604ac05e8d4f228e41fc0388c948483016408084730be6013c224826d00c21b3436586c90ea609043078d73094e192c35f87e518b23602120c75300b2040423982450c220902122c4730c361c846b9424188e6186c332865f0ea635f2027c44904da01841088cf717a2334c5958d23048a105c02784730bea18443078d471ad61f24647880f0eaa1f3461e8b4f0481203e3d190a4848b1124136806117a234bc0178d231656334c67b82410eaa0d9c58a424180b21b341208d6b0c06091412382b90cb218446a3880f0f4a1c6458a42418d9a1b2c3078fa30cb20ce415c82409a472cac224826d00c22f44669805919ee358c080875506ce) (ReplayFast.packedGroup 6 0x21409380ac823b091462b40ad934e18dc4d0865305dd02161d983a9022604ac6b2808505ba01543f08c2a806b009c2e78039001234ac07b8c0721ce1f543ec8fbb06ce00d45e6802f023a02b4089812b010a015461c411d809e05e43d040ad809e0e841d48d1108060fec093899a806b00e4695804f006a02b43c68f2118cd02b66888d2b07420ea42ad85691aa6140420184ef07f62bda01ac0391a5600242ad85690816354c2b78c670a0202b2013c039138a002402786cd0d96084420c8089004e34bc6af83ad0bda302c12285cb19ee00d466985f50c22358c160812317a20104037847719aa047411c412382460164861402788321b343658211004e18442e585ed0cca35f20a3d07d168503b623b831e804f06740a680ed19f605c47d8802681db002402781471ae60eb417e80ed18262f6426284cd024626720a3c009009e439c3ea87d91f760d9c0138147005e00d45ea8143181d051e01385d30012013c2148147046e17c42968d76828f0024020804b008e2f546378c0f028e1e02013c009009e2cc40768027097d067601c82111a6617b41318a2c829b106400486cd0ada0ed42b1855b042205344f390e70bda091433a88351b0a0cd412f41718012439c67f414d829a33ec3358d08829b1f547dd8009009e05346b983ad182600d43c6852d045d053620c86cd0ada1b2c1da85630ab608440a686150cea18f42f886bf1aed05363e9810f029a106402783b30d960e842b183a90ad208443f08619218201ec122863d04623f1415982b7031214a20a6c04f07660e841d482d9029a19ac1598cd702860b040b68bd4829b00240278ce7058205b456d847717c903b636686c909c900e60b880390f9215a42ad8501007205342208009009e0674076823315fa120c05686bf0bf2441c63a423389de13c45ee80ad18e903b62248039829a1104004804f0ac6156c2b48d2f02e214046b384ef15fa120c01c823301da149c6478511160d08ce68a8d6707420ebc6358331062a2b9a076c04101d900e627785db088200242b186c90ad202b463580390f1e1e5480287290466149c6478511219e19f45d042338082002402783b3075201ac17881c322c6334c059812f0c721344119850d03220dec34a40ad809e0b9c19180ad0bda06dc8ca42f180da458c1a9812d0c261f6a0b0c6cb0c2e1f7a056c04106460714056816082e317c40b842e780963f9a0a6c2f10d6a053417886970bce05c435e90a50f3a3eec0048d3b1a420b9c7a984f118e90b9e6bc866905cd0bc600482f108821b2c2b185691a7e182480b88f319950bc62b4855b0bce05c428084410012013c36686cb0ac608441788609202e172c1a088f319bd0d0627788ba85e319b46c842e79aee1ad402e4171809e1b2c3648f2102e108be6c08f2118e508a669f805d092a306a105c009063d08261608ada829b19a451c85e70882013c36683b30d96158c1d48569008212042768bf50cc606dc65e80b5016201ac36e82e1013a19b4304852f029a082468441b787660e848f9417194321a32004c459001205c41058fdf045206dc48a8170841705c4117871b041508be0b881b7122a00240b882298cda1a82105c04f0ada156c10584fb0cd212ba105c3b30742082a0b8c171001206dc106cb2d17a106ce0eb8c6a82e306dc004846d02bb11845e6413fa08633e44568974826716444b4897503fa278a004c1b7009e01040998bf517b600242258d468013013c0998bdb001201a4035806d08b605746434133801201a4035806d036e04fc230813282bb0ea41d982d7199630d458b8cee826706dc004806900da01ac099804f08b202d409783b300360e840ae8c8f09da19a4159415d827e158c36686cb0ad208440ae8cd31856179c2e586090c0e14bc67181b319b5057609f83a907660b5c36686cb0ac60ebc2b4821102ba30f461785e70b96182430383690a5e31243a58c4282bb1b34365821103c2057415f82cd19ee33fc2f388f482bb0ea41d982d7009e294a09fc3a907660b5c0278c39199e322c58b8cf282670ea4004806900d601b400d81b70d9a0ecc36583af042202340998c39199e322c09f8d470bce172c16b8cf30c120afc1b48d57068e2d1c4d980f314e504fe004806b036e322c0368ccf00d230e4046804f07520ebc09f836b067a0d7c4cc8a5501e62bba099c461026504fe0db84590ab615a42258837206a102c0b84133801202341d480690ac601ac03681b7009e0ecc1d7856905ae04cc09f86090c0e0da4297814d041233fc6178cc502ba3202104c3a9075e0da41048c7d192a309415f84b915b908261068c2b18620824624420d841a331c6718cdb0a2e0d041628b48841b057468e8d850413145c692414d8ac6156c1c4866d0b561caa09fc3a907660b5c61e8cf719a6323c15f813f07120784173413f991e334c1d483af029a3452099c3a907660024034806d05ae023400d804f0d9a1b2c10885cb0bce08bc67b8f9515b1002602081b708b2013c1d983a10012105c2dc823712760acc225866905e2351a004c459009e010405883b30ada00c40044077867a0fec576403192760822004c04f008211640598199016206dc1d983a107520ebc2b48211004a04cc49d812d04660c24411813f038605fc5db8613056601dc10d8031199e301c61c8d2b18ce083402f840f0011)) (q (ReplayFast.packedGroup 6 0x10aa163c5c10036442c6988fcc84bf106477b80bb1c620a543a387450ed20bcc20c81251ded093e2e08419003604bc0528ef71c6222ac12c829522162282117c467032a116420c801b0026071474584f1049e08bc058424f832a071405d838d125a08c4119c549126d08be09780a504bd06f611e821908ce02ec0ca84590832006c009836b037a1d143b48ef704ea02c449d8113025a38c47328295229906f61b5823d0832119c0ca84591dee086420c801b230609d449d8e30817706f4230824f0466106420b80bb05c21d0c6978171045e0b1c11442e18cda08ca05dc1bd08c2093c1198417017619b4163c3fb1ddd02ee00d8195025e001c0968113037a11841278233082e0b1c05282e1036209946978eef1cc638ac7688171017618147dc81f103f221aa163c233058e0b863368228858f006c0ca8459025e06f4230824f082e06c48548e2b04c7075c74441bd849e065422c84190036105c0de893b05c238a478890a903ae3a1a0dec417049e10641318f27046634a46958171032a0b1c788826b04ca3bb475b8ecf0bf608bc096812f1cc206f4714422f832a116400d8013015e070c0e2853b0a92151411742c7882e093c20c82c685c3106420b82c787f63bb2131c24f0832105c0d88eed07f63c42127c3f9058e08cc22d84670832093c1fd866d1ded093e127846708b6106477181b11ded093e0ca812f025a044c233845b0466116420c824f036238c473280bb04be09ac1328ebb1daa460c02f82bf0e821c8c431425f883238c400d90a903ae3a2a0d8c19504e206c2127c46708b610643368f168467093c11b8233036311640ca801b2152004c23f80b10b8216e420c841720e2448426a85070a5606c2127c195046609c411bc417046d08ce20c841704660fec6bf4237846e116c2308f32846f106420b8f2d08ce3cfa119c419082e3582118c417083a44b2117c419082e254c05689588453105c114845b08c23c4a114c419082e3c5c2338f1084170a5c11a41db852a1a1c76141bd837a191a0e0c7ed05d506f63b18ec2832b105c20c8195034a19b46ba41a588c611b42348f26832b06543368419082e06940dbc45b08c2372a0dac443125506c629b89590a66254a0d2cdc9033b119c6e841958832105c6ba4171883610742d385a90ae105b67b286ec829b16148fb882482770f3c20441238cd20ac208ec351069d03de19f82c1048503b603690a88103045404040ad89ba2a948ed40898d1234d2042c5e90db6416203dc4ab1e75013e14d8600806b338445940098b1618ba000c04f000217cc27d83b3074201ec0008085009e2f6c1928f2108e6002423e847b08de00d4000847b08fa11cc00480890d7a1b143328d6b17a2185c222403598be34545e28d110f5e185c66380350dfd023e69380898d8a35ba042c04f000217cc2ad8569010a0b9c2829035098a10fa042c001041611ec04284251a290216000820b08f611240e0407b89fe06d201cc6c51a3100d63888d710c35009e15c8670800300e40138633000201ec0428d47006a2f42042c089179a12042768663036e02b46a7407b800200e403d8d470072245203dc0890002023c6b18d2f005e009c2eb8009009e0ecc1d48cf701ee302c04280ed0fc201ec81d82dc81db345467b8d6319a617fc16081bd1f090216000808919ee023c6b18d2f066a02146b38cd300b2040448e874e811f000404481b0800300040478d370cca350a047c001011e00e4076811d0e6d03b6076811d806a2f643328be481db0cd401c87a0811f00040478039095a353a047c001004e173c0768335011e1afc6c0408f8d9a184432c82b9010a00242198059011d03b620c80010d9a1b2c10880ed0bea172c2f8844881db009c2e7800920da009c2e7800901da187c3ec8367001216b40b681bd219503b620c86cd0d96084467f86110b5a172c2f88d028003009c2e780090bee00040768123027633bc5e08ceb005e053430f8fbb0fb20d9c35f878d0e0e340c02782110be23c8408e416d809e3434690878d1e42317a0a6c5f70b9e00245c2413b824603b40048bc1010a04ec6624123807233ca076c039006a33ca056c0410c9a002402783b307521b744578ccf18720b841668b53136e03cc53b4035801203b2000c0270c66013c01a8001008201bc23b8cd5025a06dc0ed8d0f046d000601a85f7004e173c004821100022f2430f87d3021e02b466582450be21f22056c2c102d9021602785630ad21864860807b22d60d543f84001806a009c2e78009009e03dc0568085175205e45ee80011f761f5487340018012013c29686b300022f847af81951779021600485cf01ee1934319804f0d9200bc87387d50fae1f647dd876906ce093c0428009009e0ecc1d082b30b5e305c2b78beb06464652056c0270012173c07b8035009e439c3ea87d30fb23eec0878367024602b45d48bff005e06941278bef029a0ae416087e117ed05360138633009e08440b68bf7048a3f3c2f882290d6a305a091c0090c3a439c3eb87690faa3eec01a85f7004e19342e7804f0ab61b242b484231af2441c0918bb11e4214043198b0b15fa18dc33784cf05da0fe437c40ad8012439c3ea8fbb009e02b43c684ef17623c845ee412385720b043f08bbc815b1b240278009004e439c3eb87690faa3eec017824f0c9a00d43ec8367010b) (ReplayFast.packedGroup 6 0x22e009864d047a03dc6b786cd07661b2c1d48d0905b20b044788a1680cb03dc6b7808f1ab6009c0d3808b1b1217f403287a50eae090c673806702023422122c65315f5090e2b185690485019631c844719ce01947fc8c9a811703dc04542439ff2058429741a781ee35bc0478d5b004e2bfc1338ce71a12019c31c87a50eae04043318d8881ef069c013816119ce023c6ad82431b1211840008cc10baa03da121c08f1ab61b2c2b185690486339c80b81a68487069c230834e81ef1abc684409d825e27b2047c08f1b22158c1d483af0ad202746a180f7193614a428984b719ce0da41a38b7908ce11a46b7911117c903de0478d910d72455c6b7409d811e027430580f6834f1ae46c840f781ee364204ec08f1b22027407bc6b91add027636686cb0bca02747ea408f863e023c6b78615220a1b34365806f013a2f942f284691a85023e30a808f08a62f92047d0db1936009c0008cc1005a015c0d3846d010e1c4408781610482339c19c8c28804f009c693808f0152090a013c08f01ee084c1a98d5b048a349c0008cc1004e2f9401685e30bca36346a191510e921e5c2d64353802603dc10980271a4e000466086cd07661b2c1d083af06a635bc30685cb0bc617942f08cfd1b1a1a846be8d09055e0c4c14b8b1e86a7110407b86cb0ac60ea41d7856906a6405c1b1435381ee0d7429140f78672349c0008cc1004e2f941d483af19ce0d841af90db1ab642543aa83670e4d009e69383b30ac60ea41d785691a12009c034806d00de01ac62682d719ce356c64d835f057e0cf41aa8d910a5e145c5a44027804e339c83e8d5b063e026e00982130d9a1b2c230845b1ade350c30685e50b95009e6938027193603dc6ad87c701361d3c7ee83ac81ef0ea41d7823d06be090464d823d0002349c2b185691b2214a4289904104ea3492013cd27004e436c12140279a4e3424013874f1fba08f41d083a9080a0ecc6ad835301ee362416c82c1075a0fec5a643ad80023304230845b1ade350c38d821b183e087c6be435580021b2c56b89b912c10d4e69382438d7a364207bc60f11e61184045c6631add009e36680271ab6019c2ee810101160ae46c485cd1b21009e86d8d910c060cfc07b8243004e36221a8c03f00d606fc057434f8c1e23ca1a0c4dd0a0101ce00983f505060bec7bf887503aa0ec45e1802500e6301219ac3cd01aa3e9217ec2fd159e0c8e0f58a6c861b004c2f68168812b004c04a8006809323240248ab285fb07b41028a6485e707b40ff8a0082730dfc09c42ef9cb2323478542ed87e63ea20dac1b51cad0b367ac8edf05823c320dacec9059a3c2205dc3d11f2d004e00980bb0369004e269801285d7117457a426f876609ba173c383211d0b867cf84a084670f3c11942cb9e9a1ae47ae42bd9b9e0af46ea42c78dae3d9a15ec45d1bb109be00082ae84d30f6432286de84c7163c130c6f30c8a3daa12fc29503bd093e7cf8f66846f19143b54235870e02da119c37b227d08c634d822f9f3a12c2114c0a703a1082e2c7850283b70af438a41c187e20d7a0dec6371e6d06ee353885e836b06d410182ca836b210c0f68818836306c409081271c4106c66e181251b39065608b811b1b3905c66d681211be502ee267801280430bdc186401b8b42149a009c31f0036004c01081b1211d0086010845b082e118400d8d2f08321d0c0b882368037006c2a4854d10d5006e010846108b6065422c85c10b72105c00d812d025e02943148e631c56152444c81e11d3206fc131401b8a9222640f48842802702ec1198021017606d405d80210376065422c84190036004c20e852709aa02bc0df82310a8a24b20ddc5a1036b06d4498407b9df23a9414e8e1c8043065401084590b721704314826904de198c334866d00f602ec20c84171a8235fc6ae8f451aa20a5c10582c10abd01ee0108419082e19b479640218176105c20c8743004234ac03d8549126e05c4796407b8042106420b801308b2006c0ca80bb0e8606ec05780b11e4e0e3403d41bb882e10647938d2b08b217042dc801b002604b40978eed1cc238a40dd80b3037a3adc11c91751d9e0afc4558aaf114906f620b84191dda170400d8ec3052a22ac3a088a1021e0f44874914104b63b3a0ddc419082e04bc7148eed02263c9c0dd81db1d6d06ee20b84191e4e09ac03dc6c50451008605d819508b216e420c801b0026119c01080af0166044c096812f1dee3994718807b1daa0afc0de8ebb04d63c5c0dd885b10aa442c5d9823a837b0a540e0918280f710647188ef704ca098478b8ebb03760a5442d885107a2100c1d282ac804310642338d47082e1d0c05d81950b8216e400d801300f63aec010812d014a3bdc73288ab047245d45578ed5057e2292010c4670176065422c85b90832004c36e81bd0476008441988d11776033c718402188323bdc76a8013003602c41e78f970832006c01081071cca0afc414887901e623e20dec41908ce3bdc76a81bd045e399415f8235023e20a211ac3f3201508be00d883a837b02ec11a407b8832119c1178f17017606540de8ed5049e01ec11ac871106501ee20c8467032a08bc78b81bd1daa004c05d824f1dee177c20b87430042097c11a828d052e01ec0734235802600ec2ef841908ce351c01082350e921e5c05b8171058e23a407385410922))) (q (q (ReplayFast.packedGroup 6 0x2ef2036c001075e0e8433c832f0c3a09e41d4846d17720c4c2308077179a436c1af8bb5067a2b8a01cc0330062000403086c9004e0e841d787af089200e488a832d20ad00e63628001194a33ac5e28cc71a1a17ec02c8097011e347432e803880c300c400080330c3a09d4013831f0152142c03583a90742100c04d80610d8a01b2030c001075e0e8419683a90ab61b242b48aed15ca0d84045806081370e8400083af00620cb41d48403006602cc04d8ae481670dcc036cceb08ce01b40219167099a069a054c3a90742100c000861d04ea0ecc1d7835f0166035c6758cc7190620dc233806300de343449d86650cd603b4054804f05b2347465c860081af035c1fd80ed80020ecc1d083a90cca19ac16c82af15b22b34097804e81af331419e8c8081672bb452a81f903ea2bcc26a89988137026c030409d8ac615a412089b481371b2c2ad86c90ad21a3c34885ef0a05022e34890570a0501de5f08bc507520ebc04d8bbc80cb004c66e8a1680670194019406d87f63432030c00100c2329465d831518a501868048313062e317a027c001011632845fd829d19f500ce0188027009e00cc03b806118d600041d783a1065a33dc68a83a908060fec0d68a35014a270c0f48a8280c3013c000803304ea32bc68a8cf707420ea401f840300da029418f8061052e2d12030ccf707f6027405980a900c234ba059c9ad023e416c61e409d99ee000465783b30742302c1568295024a26b2036ccf71a2a0fec1d483a1080601b40008caf0766027460582ad052a28940f38a6480ef000468a803304ea01dc697831f00c3116c83e8d46806701846978033063d01860008d1507420ebc03b8d1b00c101de0008caf06260c446b3911518d500ce019845b1a8d00ce0278001195e345467b83a107520ebc0598033062231ac2858c8f20fa100c669835f00ed02ce03780011a2a33dc1d083a9075e0cb401f850b0166323c7ca907d19a628a403b40338d960ea41d7907d0066334c68a83a9075e35ac04dc36102b1018667b8001195e02a45658297052a0402027c04f000209f468a8cf707420ea410684030b49013e1d483af00c241f4027836080c3000413e8d152182013c6698d6b067e000413e8cf707660ea411e866500c2358a027c6cb07520ebc019d0db0c2a0d7c3544031804e019407680331a8e03dc5e885630ad233dc0278069025a026c0cc81c3038a323c2938c6b063e04d422d8d2f0062459c66983850fee1aac6b5409b825a01a40008caf016a02740578265181600340218cd3052a34bc30280670439013e67b80f717a2000465783b30742013c0978c0b055a0a5404d84d50341026e0e281b2809f33dc0278c3d1a8e03dc5e885630ad2026c0e1874d191d026e67b804f187a03dc5e88001195e0ecc1d083a9016a099466982d7057e026c035809d18160ab446c409b987a204c647404f823e30f2019c0ed00ca009c07b8bd1013630f4019811f19ed00ce0768065004e03dc5e8809b187a051c6b183b3075233dc83e82d90412334c019812f028626cc120869d1ad500ce67b85ff0c8e1d3c7ee871d00be000465783b307421b2460582ad00660ccc14a80d7009e460c242814d1639026e2b18569066e185488985290386026c0dd40f799ee03dc0b08d6b20fa351c0008caf005a049c39f4101981642ac6af40f799a601f40008277195e00b41d983a9024e199416c8d63058203342a68ada81db01940138001048603b407b807d04ee11b433283b307520b6456d8101048a336a080c00100b204041608cb722f2049c609812b133903de0ae802700ca090c076814704de0ecc1d482d900020e845de827717b20b0433582af01ee2b22137c02701da090c2b18569233609bc0e187b684df0ecc1d4814705b201bc00083b307420274156826f0dee40f433584d501161e4a137c3b30742000415681a10cd6022a0ddc06f1fe506861798cac828701bc0a18385013905760138243063e0684076815d08c22f346ab866504de333c1d98563075215a416c8d4f05822b240dd86ab0a9a28840e1852683770e041c281bb162505760138243063e068407689af00020ecc1d4815d08c232ac2ea826f0cca19ac16c8d4f1a9618ac16088c70d3a1a642d8426f800232ac14b866b1a9506861d0866b04dd05762308cce81db03b483e834f02ba0c7a076c03101da0684225831e81db09940e188cd08fd00c6009826501da01b410983b30ada0ea41d785690086459c17880312279090e1218bc1069f11b418f4243863e118435c8cf32336341a104c2c5020230aa0ddca6103e228820d3c55b0ad2445a0d0c5630ad243ec29484b6820315b42b1855b0ad20afc91840f780022ee414b8bd48117000407b808b196503de14b8295181d02a600083b307420ab4855826e81370ecc1d4917705b218647fb408f8bae00ec14b923481170a6c5f940658cda009e07b8d6f011e009c2b1856900ca02a481f808a80cb023c2b185690a4a3644080806501ee35bc0478d5b004e068464d8d9107520ebc231809b17ca339c1b48271068e2bc20d0c06501ee35bc0478d5b004e3fe4673869d212a1d3c7ee8463075a2f92080c0f71ade143442f808b8d961824353406580ca14340458ce70342217a045c0f71ade01940458d890c0e143436581ba8117022c326823d07660ea468482d90411) (ReplayFast.packedGroup 6 0xa041f687f3101a3d9442c8b930dd504a6461908f12b6080c0ff8845014a21b208bc117053a0a6c75641179c1a0a5c71140cd805a033409480b7079e045c10485bb0b920844347889f029b3c3c14b8ec4822f16ec00880230b92084402a90330d1e045c120821d029a39e414b8e7e829b053414b81ab1b7505360d58dc4822f08447878ec5022e3a42094c0cd0811045e14b820c819b085410b80cd076e045c43781ed0dee22fa08bc0cd0806004400c80231ec601541c09033031a066c436885910ae2f8c424410b836619f40bb40cd88023374048d08f007722fc0f6886e805b000c7c983cf00760244016840119ba05a466e88a70b86084c2e48217022d00b61e783b9005a01544538055037602dc1c18055118622a42c286d90fe63d948d388b4805b0f3c01680230022056c05b836b0772084c10880cd04ee0e04085816d03b204a4436821d10b2161436c82f70fe61fe43b987710d0221849118865029a2122094c669028a16ec2e4868f0022007c7468e7b04de06c414a81c08217008c008815b0b8e16ec108801f0252042c41588cb0996192c075890701aa382a094c2110b761724347821d1d89042e2dd85c90d1e08440a28e771cea09bc0d88cec819b0f3c45388c3113e206c15b884c805b084c108802d04ee22fc109821104ee0ad2016c0b706d60f3c1dc85bb0b921a3c094838104be042c0ff82130422378c7878f551d8a3b8401680cd0cb63d6a12fc90f10ce09e44ad891f028a161417b8c7082530ad445f410b83fe0872048c0031f260f3c01d83b901221004085812904be227c1b585c70b8616ec2e4868f0586029c0e28c91118622a42c282f70cfa1b643f987f90ee61dc434088b90a0e004c86c84dd117a053443742c3856a213446188bf056f05142c2867d066a132c45842b583fe2132154c1ff10ad097e1e788a68253000c7c983cf00760ee4048840102160dac0088023014a0e04819816d0b76172434780031f260ee42e3821103b204a412f821d036205143258e7484bf084476241d991d60834467858505ee19f463841298b8e16ec008801f0252087418b8e7f052a06c432581c181d637fa0d8c1ff099609e2094c5bb0b921a3c0018f93077204a478284cd19d904a62dd85c90d1e084c10a828f052a390409482d71d220c3c0a2886d10b2214c0ec83e50f06286a085c5bb0022008c2e48211003e038c415881f10360e3481988110d1e09bc0a28e011cee0a5473e40918022007c05b809101c6206c42288250ffa1c342c2881f105617241088c330cce2f5c0d6826f021506b67598ee7052a389a048c0b70022008c2e48211012205a461980a50cce2f5c0ad8f1f1d663a0418b816d90ae079c43d4169816e16ec10982150b92229c461868f0cfa3b347758f1f0cba0b6479182c1114502462e182130b92085c0488c33114e045e1bc8371109a22a40e090bd06c1042e7828ec10622097a048c0b70b8616ec2e4866717ae02440528c5481230044011821102b6042c048885703fe423c487410b842206b442b8311062a3b02048ce811d1a0c4c73a405584260844048403b8022007c08980e3042600640118211055200ec0d88e211d523b1c08b8e5302163bc42ef82b51dfa17ec0b68c33071a40cc05781691cf6116402a42b58022120445782710cda02da085c011003211f48b380af071a02dc3368c328077004400f811301c633b415a81170922170c10982150032084400f86690cbe129c26282d91faa042c7278e4d1c8e3924728860508ba177c01d8af4856b12442e18213003208447018e110cd2129c2628e1f1c363f542ea85fb00760bac70e42a980063e4c1e782a90022007c08980e3024a047c15a8ced0b86084c10a80190422007c334865f094e131416c8fd5021637a46f88def1bce37b46fa85d524510ad609282b50426049470a821505b238e4160820311fd0ad63328e3c8553004400f811301c6084c10a8019056a0aa4092811f1be603f416c810a856b132467642a98b7617243478011003e044c0718e211e0a033c12042a58022006400f80e3000d09e6487867d12b509be422867d105506564a785d882330f4400882150422007c08c8d0482e306540b84245814a33720e0c213042e0702121c1eb03d220ba120c8cb0cfa23aa10ec8570cfa21b2106c8cb028a213a104c8a7037719f446141b3922619fc4aa41a787320d7a0bbc67b121505b6067889e82d3033c427409f813e089413941658d120b0a0b0c0030c66235a059c2dd01660b5a0aec1b71b91056613a889e82ab005400580e4829b05dc1b8869f07ce3dda0a4c57d0ef9051e2ca84430981050e17187ea826b178c7df410185063f2416b8f91061a0ab207bc6532381020615282a9076d01de3078fbd0c5a01da02ac0370c3e441c3ea814922b900a602a8029010103b62d090648027004c67840d780260ada059c01302d102a6009863c8137004c3b3409780260552047c0130c75022e009920080ef004c0b2406d8026172a012c013004901861368cb480733f542de848e80673de451e81fb13b100c60b687f2804f009c019803100721b2c2b18569202e1eba01cd07d004f00cc30e8031004e00041d983a1075e018413c803900ee022c036846d17722f742338bc90bde4454335915b065a2ec45ea8ba9056a0c4414e8aca811711b45e2407788da)) (q (ReplayFast.packedGroup 6 0x42fc0044177a36a16620bac2270ed5010613d804104e905b630580791f8905ae1808b7a82d30e0c355416183a6022c1d8415b8282077a080c3f505060b5c12886c907b2040404581d3180104061ec86c907ea0a0c1d88fef02010206000808082b3118c0db414d81920582094c587068102261eb8088822f167c0f2410b80ea234a083c3c9061503ae2f08c6c81c7080c64b40cd87ce249a057c38b11b502461f883c080ab0c0c33b401389c2140a008c01304860044441404f80623e1a016c04f1cda0afc76e40238d92319200fc36d05ee322200cc3d9046d004e0098883102a081c44a4013802607e40fb882e802724cc0fa883e802313540f58201102900262e4801107e2170c354801300120fcc1ed82130032008c00f838707120634016886f0b3e228c426869d02d63a5415f82c114b100b6437884d0d3a05ac74b401f842200441cc8009042e0cb4197801f10de48542dd85c90d1a055c623401f842200441cc8009042e0cb4197867900260f6c2dd85c90122187490a868d02ae189c00f88490a9a222200fc59f0d3a1bac40288070fea1c24363837510da213c1e58f728027002400883f10732085c108887f11520e1c197832d242a16ec2e4868d02ae038a004c01107e2007c45480090022007c1f988a310de227c453859f0796004a00fc01107e20fcc05788ef120a233c00f80090d9e00b42dd85c90d1e03341ff8c33019a084437b891f0cce03ac1bc81f710b2015441640eb9d6a3bac14b8f1e819b0f2c10982111e1e3b840a682c1049e1b4a057c0090d9e00b400883f307e2170c2dd85c90d521a3c05788ed06e21a7479283ff1eb902be2dd85c900121b3c347802d002217241f885c30d52084c34e8f5d059a0ffc3308c32803f0024367802d00220fcc1f883db10e621ec43f8877003e21fc2e185bb0b921aa4347869d1e19007e17b828107960b9440a805510920dbc3bc83cb003d0026016801107e60fc41ed800910e6226c43d887f10ee0a0417b83c310de31fc42480a386de1de400fc76d01450026016801107e6033400480af118900260668009004600441f88019031a0fcc00f810707b6170c2e486a901d620b40f7885881d7084c07580f102160b940f7884e8217392472b83471c8903ae415881f10221a7465440cd801200441f880cd03d220b2066c5c900220fc42e186a90b3e002406683f30032007c08383db07f2084c075882b103e1a741b882f718f620143ba86ef069a0d2c32681750eca06d2075c5c900220fc42e186a9001203341f98019003e041c01680f101d6042c1728c7f113d042e34e8e5681d716ec2e488eb0d1e1a741728f0c819b00441f9890107e631fc4514009805a00441f98009118a02bc02a88a2815f0fc41f988ef11da0bdc1ed885302d60dbc0578775239502be1f883f311de0dbc17b83c30ede028e0a2831c80ab029402a4009815e00441f983f107b6028c07580cd0b92170c35485c70b76006400f80090dea1a4c91186590222042c48b891b0ca603e434d8e6a82170bdc63d88dd01ce238a075c5bb0b92244c48280090dea1a4c9118909121a039e32980f914cd028e05181ed121d028e00883f107b6028c075919d01ce22a2075c01107e20f6c1ff824501ce1bcc49140e785ee31ec44f40cd91d6329c49140a38146329c06640af8b3e00441f883db100a02bc482869d0dde194c48440af80220fc426a80ae81c7079c42c40af8b3e07b447380af123d033647381f3109d028e48f81f310b1013e32682ef058a0b04725402d8cf200441cc804f005a232c33f88e10b1e1bcc370402d809e004433c800907e60fc41cc802d0de61b842c78593014607b443d40a3878619fc47d8013123100b644a891f11fe00b4487404f80220fcc1f88241009e028c31983f1019a038c2cf8d592349028e1f883f30146013c06684c903da09e2071c67d1209033633e887a815f0f0c00940a38b92170c354804f014618dc02e867d0d3a2412051c67d120d013e489889b12462404016c3c30b3e004e140880c8023004400f8013005a009c051804f098a134c07340a380260e84051402d805a16ec2e480130d921a3c1208d8d0dee00b400986c9113e23ac01388cb11ce15dc2c986271f5a30cc3f983811eca4694467402d9ec6004c1d0840300260dec0164091870e30ca016c8a90b92170c354869d071221346c886f703fe22fa009c0130022007c00c8215042e0f4c1db8007081a03aa009c5bb0b9200b4066809102b2056c1e780130d1e0044108801f01c604a40088019043a042c08b863702d202bc26684d503fe25120b4c47d0a0d045e0f3889a80270334048815b079e04a40ac802d0b8e170c2dd85c90d1e045c085850702d211f400941178b76172434780110422007c071c117025e038a0b4c091071a033400c84cd22cd056e06682150032085c1db8007025e0a920acc091113e0e3458c41298022008c0e2815a8123100c04883cf119623ac094821304220562094c213042a085c05b908f0cc2239c7c382d90fe6164c4628f6507da48143758b93119d024620180cd005a0ee41e780b7025202442e48c3317ae084c10a908f0cc20b640b4890f040620ac05282a882d30044108801f02d20914071811704de080c13c41698022008c0ad816904f2219c1bc81451d0505a60ff85930426085c10e88532212) (ReplayFast.packedGroup 6 0x2560008094816721d419086330c92000c3e282ff01160414059411d85063f941d88333000204721f2c4850cfa274a136c1ff03da280a0bcc6f307a609a4322826305660abc0bc85f1064a0f94136440b8b4604fc0f684d30815104e101899088230fb4653440f874a0f02205c5492441096e005825a85830fa416043d587aa481a179c3d905e5102614182d486c3044c1b04405870e1a42039c3d500e510061ec86450dc90f966348692876b3d943768a9a82870ef40a143b381163e0a1d7c48d0c610eb625a8482812b0a0c04a43a18156189c0d8437b999a199c3af43758d46313a177cfdf09660aba016c02d05dd09b61e88645150a09b415743698c4a00ea1b3c26b20920ab208ace511b82045470f41b1871a09ea04ac251036202541db425b801e089412d4361800601443198a5083630c0c12981b08417137410543558b6e3e9a021c68f0b7e1d7a01fc043007e140a02ac4e300a9062683e919b06c905ae0c4816a80ab1a8c02a43538cc209ea19ec0f106790d1e5fe82b28683455c292433f8ac2476a19ec0f316bd0cd607880f514150cce15985ed055905962c78164865f055c5d743178c12431218ac3d50f710c36345830c80f31374292807920f50c4e81a82b08187030c247418b83160624012425b860e16fc12d40b98ab202e2155c98b13060aac4c843118a86262a187c3e307da347a15ecf151b8e117c78c41ab83560af2186c4351a890c2e83e91771f5104e60c3813884970e2c1118093049506060c2818085e719147c840238602008a178c48f0b8a16f435442eb8a862a720cac1ed03290b660c291e6832b080c2d1872b027e0f440ca82cd132106568a08981240a20143fa91b9032a44244c5838905a33e5433c91d6859b0f0432286f304d20e94157919d016e0c945e5419592fe06544c0418183020092161c3eb01ef03e407b42c18d3a411c902411d823a0a7404d82d8857f012c11d42b78eb60eec1ef8281182a31ea152c3f52435093e127826f054a07e437b919d03d2297215ac69d15e10aa63488e40854b07e410081f903d22a7a127c1f9049e07a4561429d8d963fba13cc2230e69066e0cd86fc84df09bc0fc81e9141d09be0fd81f884bf0e1c0ee424f840607e2122c0d51c85090e40084b084831c941fe41f983f227840f5898c83f307e412086f5016e26340f38973071a268a120c9fb0b0a0f34120824313960f3c7b08f95071227541d1898d23f620143fa91b90daa47644fa4243931a07e45f182e713a909064b981e7131908de3c2863e836302a40d841f983f227e210bd1bb1f3e48120fcc1ed1319079633c90d8838b17bc21b41bb8c1611c4227419b833607fc10281ed0af2105420988851096164c8e4877f100a1ff49028881037622741e68f87221246ec43e867911220f3c69a41bb833607b40ff884b040a221420a84132392201490281f31101066e0cd81bb126a07ac44b41bb833608dc0cd81bb1242104c20a81f9112d06ee0cd824110d207140dd87f303ca25441c1849302ae24447c3895d03e70f4c3798406838b085c121819b12ae090443481c50a76059c49f80a7039e0e0c0f94243833608da120c19b03ce225a10bc19b042e210211bc58512ba160c206894683e707cc4904217833607a444b41e5833607942a388688377066c20a8413037507962bf81e50336105420983f1112e24840fcc59f0d3a1dfc4d841e5833607947ca891083cb15fc0cd867f0296225c207841503ca13d20ddc7c10b3625320cdc1f9033614ec267819b042e06ec49c840d1281085e2cb84150826161411b419b833606ec2648942837707e40dd82170482066c2c184150822104c449859f0efa252c3d984bd097603bc07c864d209623f2120c4cf03e908de3be853b100a166444542178336133c472853b11a907e60cd81f9099e249429d892e838b105420985970f7607120ddc0d5099e06ec0fac53b063d06ee2c1819b081e105420988930b3e06ea0f2c415082607d20bdc34702f506d60da81de8337066c2d084c9042e07a444680d1081e105420981e50375066e0fc819b09aa20c20cdc5a10992085c20784150822104c26a8839107a081c2cd8847033615543d987ab0976125c24c86530c6618dc06488271f6a208210ec58b0dea16aa10bc5730b5607e410b86f50b0624a210bc5850b06252210ac5a120f5084e01385708423113c22885b3001610ea106c43b025107962cf81e48413185419b42078b16081a0fcc4d503f1081e37885aa83f307ac100881683ef16d424741f58b3e1f020f9c4150826165c8d9843083df003421d41b78efa06da0f2c59b111d076637b8c26838b1054208869b0a3107062bd81bba14212620dbc80523e106d60a081c88367089c312827c83630a0c1cd8301055e3e440238024835706ac799845f1e7d06ae23584651e59066e20984150ef906562bb91c3240906361fa83811601040614082e505a1031e14480c68013002408041618012058203bc00900ed01ce00480728233002451740a9801202a204dc0090135025e0048096811f0024047408b8012022a036c0090f9500ee004806c804b0024012401193b607ac4c340098076004408c80088077065401d800907a2084410a82af042606343348276831b04bc0c6419589aa065201dc86f007607a440d403b89aa00ea0c6c2150422)))) (q (q (q (ReplayFast.packedGroup 6 0x46741b583db15d20b7c5ac8b4b16c2035417cc2f706690b7e14083c315e60bdc3bc876d06be2c22066c2df078603343bd82e3171a2a845bb867f02960bdc121c69d04860c72171c0a30332133408340cd819a0b7e5b482bf83d62a22066c2bf0146133406642cf8a8a2e1a066c199019a041c5c6854515f212745c342bf814613340cc8107171a2e248d0828f8e5a3d943768b8a820f00dc02440cd820e2d42051c1a1057e1a5420683d30de603342c786e10cf20a1c03b83c305ee0fa48d7828f0502028a066c40d07a61bcc14383e900ee0f0c1b782f7235e1a7414782810ef203343b6835f157d0afe34a840d00ee0afc14f42c987861dbc5458702857f024434a42bd81ae160c0ef40cd85ee0e5c06642b784e6287a14fc1e7152909061b78240850f0a1c51b428f83ce29fa143c1e7151109ce0f38a5e84df02947ba424186f22d9a107c6451512297c1bf827904460c5416f8285049501960ee82870d0a0192053c0a7039d007e107803703d6090400f42218ede088438142418b1e100433c84e706121dec322858307760a3454a8a7f05ee1a7461b876d0f4e1fa418d8c8904de1b1c0eb827f0e3e20342a98498803f0c243bd83bb152a29fc55f8c370eda007a110c27f04dd083e0f58a5f00ee02941c28077041e061c0e78076841f2b0c29d84d3155900de01b8322829f19ac2b3403780ee00dc0a781eb151201dc52f80d5077a2a541c580a50b061a740e8814103be1cb47b281b598a2485a0a7c32306121dec0f58a5f014a07ac1f180d50b060eec54a82f70d3a0aa455f858f029e2b0c26e81b50282077c39687310e5e1de43b8878906320a3c1fe41b585ee0eec0e4850502ce19e43d687750eee1dbc381878b0481053e17b83bb0862303440281670e5e06d201bc077006e053c0f58a8901122afc01a849d0337151418f414f86ee0c2401a80a5093a0e1412491f9029e0c7c1398623030e115425a866d0579053e0528385049247e40e382730c4a0afa01bc037020f07ac53f403785fa041c0a782b706e60b8c06a8281077e160c0a187870f120b24167872f0eb6083c17c86510c9e077c5cb829f0c6a00dc0cd874104410ade5b383d701aa0a0417183bf0b060f7c1b6836b16fe1bb4402872f0eb60adc381436d82861e1c7b286ed16fd0ade17a843e829f041c0a78b2706da0bdc1dd83df05921e1c3f5841d1675053e08383bb06ee050c3c38f650dda30ea083c077020e0c8c0f580d5077e0f7c544808914be0dfc2c180a5157e2ae4242859b0dda0b144028ac30e5e061c68b81de820f0c8c2c183df05c60a0406a8107029e1e240a1414f85c60efc39782b703bd04061c58101029e0f521afc3c518410cd61e28c9d0cfe2f4a199c2b302620eac14288c106bd027e1248c1108120e1404f4325811a009204fc1050206027c01242a9803e3ecc64e426f87b20cca080c2830201007e0a5801e8497053c0a98024803f19fc00f410184960eca06bc0d5165101de06b84250686111413783c7089201dc37b9223088619ec08091af23be0f3c154410184de0f1c22480770dee488c221867b021a040419a83d103b239bc8478e59074a1a441928405024e0ab44d48db2878f2efc8e6810084df01dc37b922312de09bc224895f088619ec8dc87f31eca1bb48fd896512ce477c7b082a981d21064154426f92de2efc8e684f3021a46044b280e90832197c3298df481cf0dc46424077888a09bc37b80e700ee07648ef83f1021a113a03bc0e700ee09bc37b8101235e0f3c1e383ef082a2802073c26f0dee257c4b7844b03b2477c1f8896501ce259a225c95f07de01dc137842f12c501de37b844b0b0e11245df83d3239a04340748419020207e44b7918112ca1a6c3298df700ee37d2227c3350d561a6c7384335866a28c40798a02889709bc29a8442820307a45018a0b02022802224c97703d2284a222c96d03d22822221ca0d03d225c21e3cbe9078d10be17091f0884b0d0c07d43c78b0212847d68a228687135406b403180621282163c63709421f0c3fd42c58af606da06bc0d7027d05de7b183a504f105ae1a1811681af284434a8445058a291c2c080d7147647ec40287f51f5a28dc50f811d84460e1c7b1842f0da2342a06bc3d114220fc47b08403146e0f1c33e8fad02ee1fcc3fe8a4d1eca1c347b3864d1492194c5198283023a032406e80d702d6077a162ca470d2a28ac1e586370b02109451b867d088615943f987f90ffe1ce47b28771143e0b1451d83e706e20bdc3928782858b0f2c1f88c3f07020e6c1ce8b81058e03bc162864d05ba28ca221c67d0aca1fcc7b284430cfa15943f98f65079618dc2c08449050228cc16384b10c9a1a5c0c68a1e889318dc2c080d5156d111634a8a4f177e1bcc1e080b7074a05e4527869514561bcc05b8445146e0e1c50f44458d2a0f041f88a3b0d3a2efc5198a110b3e0f6c20888050dde194c5244443a3f628ea20ec59b0dda411420e443f937a077a20ec69d06e2107417b8a4288670e04847442b994635b2214c08f1f7906de26d81b6884b3d8451d842385c247ea20ec3c51019008e14183f5004505760d2815c8837184483e82da8833034406a896286fb0df45144333855e2fc4372428985120cca0b5c14102d5105e04582f2882b034c505433387ea4092190c0d512f50bfe08181050049) (ReplayFast.packedGroup 6 0x7b41848413028a1bcc206803f080e03a428686ab0406261c34d824482bf080c4c5415d83da0334537415b85c24692007c309007e14340ab81b5001e2b4c0528f7082b30e2c17d82491822157464f802502061e420a2c3d7071205120a7c0d1019e29a20a4c54314b50516379913082730bec2ae824b03aa0a2208ec15d034a05640ce40b18a7200fe0a283cf007e3d840588389019a3e541d181ed158a2a4c1e68217240a050c55e40b183da053a01fc145007e07b42058389020e04e4058815704520582058c40b019a3a3c1c483cf08060e8c1ed80b10b2633242ba81491522481440287f5023a296a0a4c3cd0292085c54740b188160e241e780b102b605e4537415b88160e242ba83cf050203541e48cc902b6128209cc40b071215d41e78107032a04e420983ed04060f344bd8cc3050203540adc7fd0e1a056c25083cb0c6e057a0bcc3cd14c6085c5354139819a102a01fc1ed028a0f3c2058389007e04e40668ab51ec2100c54683a3240a20143fa9109237219e48e88ab08273131c0b040b182ae04e201fc03f0406261a01fc389021a05e426e858d02ae0cbc7b8830d1f8e072c01f8185030202c47b183a522b6122a0bcc2030621059604c832482bf1fcc3fd87790eba0bd442e82a2828b08140af81448293121437688050fea0524274910882bf07b4102815f1532041c0b28aa302f215242698a9682f3065465f898282cb102c0b282ea81131bb4402880910161d8439e808882bf07b40af416b81f203c44f9415f820e057c1028a9e82bf08142d1869502be0cbc0b0c549063d057e0af8aa3153a46e41da87f282bf0814321856705d5053e0ff8a0e828b07b454f4107820e07b45384131814a47fa083c26d020e04c40f68389079e45045398f9507460f3410b920514f6050e40281570fea4864198413982863dc2083c26d03da041a098c1ed040a29d2083ca810a72150c53e816514f502ce1e88c22814716fc5f34081860e020201bc5850786035401b84a10fe61ff43bc870d245901961f591ec806f18dc06a8b350941007e2a591890cdd003e007800b032d0066026843a8013002401b83d90d92006400f828317660fcc059401f8032053c01b400980322efc00c80090332007c14386f3006e09a41318009033230640af8241001200dc0a2829f0d3a04e4742401f806e00641f886f3184d006640e8009899a00dc1ec8343059a00dc1a1800900322be41a1800903d6007a011c1cf064e072200fc03714be00663228279014a0e2c03281da801300dc322801f00320864004877b0046163c0518b6916ee2a8434e83c507d20bdc09884b0814700dc200867903d62a5455c8a890b36014e1dd869d1896200490b4023806e007c00482f30192041c0f58a89152a0aa455f40098012041420b81610045007e00f81eb15f2007c05180c900a61dec18780370c8a167c0f58b8b16a22da45bb81070ca60bdc1e2869d0b1e1bbc098c2211009028e00f80370c8a0f64159827f00a60c3c2cf81eb17162d445b48b770d3a194c1e291b0803f2a8400f8ab280a70d0c0528037070a028c2cf8053019204c402481c703d605045c58b5116d2121407c8653078a160c0ef87b10e5904c60c1816a80a70d0c1c28037014a19141ec82b3074a0a140988053066505ae0bf808a803f007c54440a381462a820a7c6f3016e04e62078178820f2ddc5c6877b05f22da2051c34307f200dc559801f041d00de266803681130fbc140865301f21c0c0b582d2806f022401b8199034100de0448b3701460d0c0668037165103363798aa68113022405186f3154e01dc11a82728113033409c808915420f245bb80a30dc62e345c480d70af61a742cf83e70dd62014397810703bd04e6066808916ee2a8434e83e70b3e1bac402872f1712028c06b83c90b06077c083814f1719041e5c4858317161214275877c81130334550865517120f2405183d7068602245c6810716a22e2c242837f0b060fbc2cf82fb036e2e3c09c81870d2e06d42588141100a1cbc15e41078686028c0448b8d07920f5c1bf83ef0b3e0bec5c48107171e061c0da8141051e0af20dac1c7028702945db41079712200c16240cd820e1a52051c0a3019a050c379919d15a9050e06680a3033213345948037166d033605180cd02861bcc8ce8ae8828703342668b690146066401b8b6c819b03342c780a302860fe437983d3016e10341e091af1ed645048ce836b07b62bcc319811315c21a7417b83c3050210443bc88050eea297c58187590696167c06a82a1047e1d943774143899a050c0da8aa1019a2e2406a8b7707ce0f0c2cf869d09a62e2c24281e5148a160c39787a9057a12640a0841f041507965c3853b171d06d605180cd0286041c3bd864307ba0f0c0da81eb152a0bdc34e8ab90b3620343758293100a01743b782c90d561c940a084dd03c906d61ee83fd0f0e3d940f58a950d3a06d20a1c2e302862d44066858f014609bc57c42df8206465a137c3f5014a09248fc866d0cc619a47c68fbc820f0664083414382860ddc55084cd06ee2e241618b8a8287028c1f681431542133413741a78736069a0a8c30102a247d2137c59f17122be45c5865305be1bbc34d8b8f030e09ba16fc4850ca603e42cf87b48287050c3c38f650dda07ac55c40cd8146033437983d3016e10341e091af2282)) (q (ReplayFast.packedGroup 6 0x9bc28481ad01be062a1b7c665016d06b60d68b5a859b079c14e420d819e03541664129825208321b6c5ff21e504a6094804d1a710da63118368801f13c400741f1828607c417941cd86fe07321a1c15709250cf60f38076867707ec03b421d8b42087219ac47708a50cce199846508be3cc2199cf3d08d63caa178c51f05e215c2189c5eb06250cbe26a89ac865b07a414f432583d20a72191c1e904a50c760f481b6863707a4150431183d202f2183c7ef072610ba003c007060e0e7c18c813e860f0c441c6831b07e60e0c1c483c1060d0c6e1cf83198dee46ba188c3f3073e100a003c1050256001a187c09b053a03e401f430d899a01da184c04703d60a3a183c1b7044e08fc5f1822c84b302340528258860b19e433e867b053a1e64159400f88ce1e343df82c88013003c0044077801e01da06bc00f01ad0c0e0078b708603003c3bd42fd801e275a17cc00f16350bce0078a7e85d7003c51942e3801e2d92170c00f17350b6600789e2859f003c5cc42cd801e27c2164c00f0a9d0b160078b4a8583003c5b342bf801e2df215ec00f17050ade00789f68567003c55f42ab801e292a154c00f17450a9e0078ac28547003c5d242a1801e2aca14fc00f15290a760078a888533003c4c74293801e28fa147c00f17210a260078b88850f003c5914279801e2db2139c00f139909be0078b7284db003c5b44269801e2dd2131c00f149d09760078b2684b7003c59e4253801e29b2122c00f167509060078b0c847f003c5744237801e2b8211ac00f15a908b60078af28453003c57c4227801e2c3a112c00f1611088e0078b028443003c4d24217801e2e7a107c00f16fd082e0078b0483db003c4ba41ab801e27f20c7c00f16b105d60078b62828f003c5ae4143801e2d4205ec00f1571026e0078b6e808f003c5634033801e2daa001cc450cbe0fd400183b105063114023809b053a0f442048033020602f408ec4cf0e5502f62048c45000602f4158826b0cc645dc7ef80e5823a0c7a05ec033003a005420483f5188a000c023809b04920dd41819055031e12741418f8307620a741e881030cc609ec2b58c4f0286059c12786970c9a03bc2cb86e7100a202440587f50e161cf408b82ab0402051a019cc450cc6000c622804701360c0c20482490066415413d812d1f1100ce00182b107ea0ec41418c45008e026c14e83d108120e1413586650066025626a86948067042403a872b099e3f7c0d58032808f19046304003988a000c1538409017a09240238c2d2495011e09584088007102405e8c4505060fd400182af02ea011c04d80e5060a0bfa001c6330c82000c04a41e582aa24ea0e5caa3033b06740f489e4833b003c26a8b9081d7033c0688ad081770e6414c404381c60f441c68f991a62467405d83a3074a010c11188df1a160cb439a815706f5010e8ce838d039634c47cc80bb07b60e3490a80eb04160b64021811320a2083c055831f03ca0d540f6819d023e399c8ad8e5d08ce396a0f6c217023e456c0f642179cce397a107c38d036209740f2420b8cda4672021d19d071a010c0e5c66b0675010e7cc83db233a0e3490a80eb0cda010a075c113049e003c0f48a8917da2b1a06dc00f1925010e1c692150d220f44698919d01763e641d2804318b2137c2df822720b2089408982d91f9a09ec1d080eb0396060406d843b0a0615cc0f481c7801e29fc54a8a8901ce2b1a075c351038d010e15780eb0cce010a0d6c1ad052e0a6c7024205801e07fc5508b5107d62e3c0048b69001e2fb45c841df8b0a03542508637090a1fec3fe87ab0e1a127c8db81de83ff07fc26a8203001e08140f58ac2840b003c1f18bed03d62b1a101c00f057d07fe00784d5001107b677f84671de507960f285151e361af47a541e58cf21ad428a86c31e39076e0078b29174e2e420e9c00f059e2e320e3c4530a5506de0078a5e836b06d4585867d15cd06d633d867f15d506968f5833a833b1afc3618ee4832b003c5b48b9117122a845bb858117bd060e0078a6d1566034c55c417f8492121a0bcc371186d021e22c808682d7003c07980f116b903360078a7881532e2c007c0cd19f203340ca800e812b0a0c1fa829d01360a0c1fa829d1f52094c04a80a9055d05764c8815d1501052619e814882bb03d40788aba829305ac4df41479536051c54b41458736339209cc1cb039e023404b407386fe01ca098c37f0271041e4ff82b6814f0e2c098408f845a096a01fc1071681003e0f6800f019a00fa007c1ed0292033400784c5082633441018989028a261a007c0a70292057400783d30de6163c3708f6b0d06023c3108179071a0e840558619075a09f20a4c0cd0a9205220bcc0cd040625e20a4c2031309029e0f68203014e0c42058c383039d029e0f6817f02f205742a18549155202c4053838d029102c60b3818701622a420bfc1ed19e905e6007854303da2a1a0b0c1871ee905460bf815082bf02948fc415d819a281a0a2c637046e128209ec16303a604f20a1d05919d2141a01bc281006d02c61b882f70581003e0668a070612003c058829113fd003e00780cd8a921e6a007cd0103da003c2c9803f07960e241e78c3f1f2a0e8c1018981042e46940a1815e807f080c4bd400f87120f3c0f68309028a2abc01f80cd1f2a45041d1800f0a622b020a2c15d079e) (ReplayFast.packedGroup 6 0x9be7dd820c84d319b4758426384022a7452d826313160acc0fd8b951419080613182011315098e26a82b281ab07ac06a82c705e508b633285aa831708b4267818b045a070c37b823b09aa096e0fa824e817302e48d1423f85622b6211dd1a30037156405c919b003506762cf83ef03d63e840ce418b847e092a0bac1750316262a0bac1e904750046008820102e9092e12581e90ea1092e4bc820114ad09060f481eb19b108fe26a822c818f0bfc063406d8b4201b48ed423d84022a6a11dc201153908e677780831ded08de0d88eec845b08b41c1803484631be4016422f80023e1c143422d806a08b418e8020845b00241138585071208fc1168bdf036d08a622c861e84431164164420d88b2109a0f6c459088d076e234831e838f118c18f41b188c20c7a029c37100a506ae1978ace800f001c07141a59e0e0c4a02fc05f06d905762f2801880db161c2d0821509ba34e430a85031faa002c0364149829205720c6d07b09ba0d020c5c1eb13bd05fe0f589d082f307ac4ee417583d22a6207bc29d053e03dc0008253078605e40ba40f781ee1be20bac7f3053a3e1c09c4137879a16140f3829f053a3eb40bc87f28257120c261813680ff01fc18f40d78236365a056c113025602b410081da815b044c095838906460c6c06b91c7015905ae81e81fd0223079c4c1401d803a005c0884159801204aa0a7c18d0b1604aa0a3c3f5072900ce01982e282671a6c0fc407b80f604cc70482971c6504ce14a829b1d7904ae367813901cf039c7b0813281ef1b3c09c40e780421cac003838901ae1c5c18840e188420c7a06bcbb301b503362a6831e813f0b2c35f86b51e9d023e0a78321130d02366f785111bc9022e81a8d1a80e710ec32b843880db1f3c2f7806d09ee122421d404f87ea05fa021c0090df101062698041004e010c04f807303fe08a2021c4cd009e01040ac8042809f010426680090452089c11a822304820f8c2174043801207fc14780a905122b3c13680d707c900ce01982eb03ce0bca019c0331f0e1fcc7b28043058a0fc41c1914107360bcc11884b102d605d2021d1a7028d00ce0a181eb05e5001e0898323027e0006000802100860c72000c3d11a6200041c48f9507460f6c003808d0272023c05d80d90116092c0d48331019a19e45ce91bc800f0004003825f1f2a0e941e880e107b62abc11b820b036e03dc11140078cda062a000c18b0cda0f440c58d31000240bc7cd83a5000e133409c85850012071c07381b11f861994269866b05de02ec0958033007e2f8c1624033809e2f8c04d830f0066194c1998dae81cf039c09c408f8cd6062a003c0011f360e941e88099014a04bc0d2400183160f440d58283000219ac157400183560e340c583ff1a6207b4332800105060f448d683e1000e16cc1db808f047107b60d5818b0cca0bb20d5cd31027216141c680e7845a039c11b418b831600841e88407001246bc05b8389035600fc17982c517c60b8a0d5c0b7071200241e884070356013c15e41ab816e0e24004919d044e46742c280e781ce08fa027c2c1009e083a0c5d19d063905e634e83e906e20bdc7b2877302f21de4374834b05e609fc5ab4021831600841e6858503160bf409f872b05322f7c8fd8273100a0f3c1c487f523721b5416882b6831704fc395829907060fc47b0840304e60e6c1e981ab07e20e0c7c387f304623d940fc84b102d7061c8c8416783d602f206bc0d7051104e60c580210272059c03b840d04020a4a0b3c02102ce0c7207ac16b05e603d405e4167804204e463f80e281a3044c0684139808e07a401040ad83d2011a010c1ed061207b40c58263057a06ac010838d044d008602383e7015a09a41b882f70042096c1e1859f0d3a1bac4068805100e09fc140876f0eee0b8c1a5834d07e608f40b382d706be040c09c82a8815b008412d8aaf05c6011c10b83c9011100861e882170b361a740108aaf1f2a0b8c1d280470ca612c407080f910120b8438591d4804309a41b882f7099a1a741f483d1041a0b8c1f98283008e008425882a3100a201c3b7877706be0d2c1a682a9047a059c26982d706160bbc0818105012e02b2106c3c506e20bdc34e83e9042e166c32986ef100a201c38187770696089c11e82bb071a02948ce83531dd107b60c5820d001207b40048c7f0441083600482d903d60a620d6c0090e55031606283b681a303441068b388317079c02381e7001207ec14c41178836114a077cfd31fa9037e26a804181de037c34b8f6100820a7425888050fea13340c58d31022e01da020c4cd01de037c34b8041045e0a82020c0ef18f2010406f86970fe63d9425881b683170a1c250827880831ccc1c0824901be3d841f98403221642e41ce82d52436040c307866104ea010411d818b217503be00482270702092406f8697187e42e41ce816705aa03bc387804681bf135406f418d8b16002208bcf870599037e06f83810706041a06fc36f205e0e748d680ef07ea0e6c1b1816707a602dc06f86f7008e045c39e880b0b320a8c0c381e704c5037e26a836f205e0e741fa839b06c646b407780df031a059c7c387f30e72045c0db40df816e1bdc1b7902f073a46b407783f507360d8c0b383d32216063416f8f6104d20a7414381170e761cf43fa880b2212209425084b10b321adc181863304f2))) (q (q (ReplayFast.packedGroup 6 0x1492032c3eb01f2194c376880910161d8439e82d31622019203ec581015212148c5407b9dea3bec50a8dc480e301dc264830d027d01ae0e3807a80bf08e445b823680b701c402d84d3099e131402f806b02720fc41e0822680d7008403580d3044501ae003802080bf0c44010405b899e134c395805b070201f4313805f09a6133c01084c501d20344034ce1f0d8a386202dc06b00fa189c02f84d3099e008426280e901a2387c034807701560e341d080ad1b2e09f47e184b51c3a386c02d817301fd01a626984cf00d101ae26784d3098a01ac03e84c5099e134c1f981391f2a16140108183064a2f7c196407d89a6133c03884c50042000419d407189a60472037c3810492051a035c07700d307ec0104063826e04e202fc4c509a6133c010804506750166857866305b500fe0ed834f1c5500f66ec88b71b9d00a66ec81b11ba9005e0228113024e047c0928059002e00a40358063007a07441c4803f0cda017a01fc11300d200fa01ec18b007a221a031cd930316423a014c06b008a005c1a281130212030408683f3206e328c8068059024a049c7c580ef0392366c2648197010601cc6cc401780b2049409380450226005c031903700d63f2c84786f707124034651816324461aac12780291b4101ae267804480c7005c02c8045099e049408f8127008a044c7e58d93007e423c336838900bf1324334803301d100fe6d581b1116e36a46d386f721fe42ac3374017808a005c005805f007e25ac0b1403f824a047c0938045022600fc0378bab1b262eb40aa84c3094a021c12d403f808a049408f812700c61aac01f807100d636a42878db080e3044c046806989920552031c1851a99017e02c8125024e0114089806900e201d40e783891962017c6ca8d9b0a2235340b482b51b41017e005905b07a20c640864059972a011202bcded116e37c2022c0e30002011402c80570282038c18e83f31f2a04e41c68f97016e0ee4192832d05ee0dc433e824301ed016602b80e300020e0c022831d1f2e02dc124839d21720a940df835280af015c071811303d20bcc0db8bbf071a3e5c1488047016e0e741928f8701ee1fcc24982a51eca1544127405781c600041728322808b0c8c17280da807f044c1274033984e0f441d28346802702fc009402f83d208f2015c033007d00a628784cf08a2366a009c4a5091d003e007802904e2004a014c0cd0026062c18680b48027004c0e3866d1df5003e305800f2146114c00981db0cda3bd2007c00f04e2004e3368dc4801f099c33681db019a003c77a8ecb0e3642bc33186691c4a396401487130e223f74087821f00be3c0a007c0631b72003c1a7812a801f004c0318db90372003a009c0631b72015c02c805b1d263a7c75280131d423fe475386b900f9004e0318db900b23a7c02d8ea50c32015c74986c30d7a3ab47fa8eae801f3ac4007866d1d4d003e35f8ead0d723abc3628ea100561f8c7498eb10026018c6dc846f1d4600bc2e9800f01fe39cc38983271f7602142e8820d1d52139c248893d0d22380c02280090042093c08d844d206e391a022c04509a231040b1402b8d723abc35f8ead0c3a004c0318db91d4a120c015827302b101f622b8eae801f067c007406782f22622031c07d09023a9c14a807d00c605b403b819304ca3a7c03e84771d4a019c2408ea708fa3a8c2e985f90452032c3e98e73021e401484a81ed067205bc28680a11d25064e03e806302da01dc2408ea703261ae4757835703463a4a0c9c07d00c605b403b84811d4e1afc1c88ead064e06bc739416d898a01f603e8ea5036204ae1348ea6810f1684590407d88a6182c30a8ea70d723aba009c1f50a7e01f4753812b0d8a3a84009827300c702ac0c540138a1a01f475386b91d5e1b14750812b0a7e07d429a8063055601dc216858d00263a4c28884771d49004e035835703263fb4009407d83ea01f4240819880fb07d428681bb02da01f474985111d4a11e40438db880fb01f42408db8837707d429f8272833304ac29f81f50a6a14340cc82ab00ee10b42c6816d0c12088474981bb1d421b0c84b8eac844304ac0fa851108ea3a920ddcff106ae1ab4280416d8a1a3abc893850f1d2605b47524199825636e42868086825736e429f81f50a6a143475386b90d7e1b147578ead1d4213f474f827700b2018c03b8a1d04de10b4751406382563a4c2888ea50c2a3a9c28686bf1d621b1475690f71d423f6c27e8eab06720dfc74f85f7010a018c75482470b9e043c3e9822882573a9c0cc812b0c2a3a940158db90156062c14a4199a1b606c4752412b8a1a3a9c35f86c51d5a3fc4750408780563a9404381bb1d45021e0158ea508ea076a03ec02b08ae3a92015c1c7050e3a8c11082871d46021c015829300fa40c40e7408798ba00ae14982871d46016c220807d033211ec753828f0bf20a5c0958e730056021c388810f200a09fc84581ec852f0a1c1108ea284ff0ce41ae827e851f3a9c14782958d8a3a82147c28f0a223a4c28690f105250a3e0cc805b050e3a8c149815904433ab435f828e82b317bc0ac84e704421ef480281ed0bf20a3a0acc67302b23efa149c2871d463abc35c828f88f63a9a143c44100fa107c134848282b3056434941738ba617e40b9426f805e174c07f80770e261244137427fa12a3a7a139c4c300ed) (ReplayFast.packedGroup 6 0xf448ef8033074a0bbc08680310082005c08a8da50df63932018c02b172a423c1c186f723be0e2400f80c907a207641d282ad04aa02ec32f8003021a00d40168994803f00ac8478b9507060e240018031003e473402040338cd200ca00fc0310056423c5ca838300061324074801f0086012401b89988093423c1c18bbf043a043435581331bed010e074908f07060e244e489c1138e26ac2ce869d02b6273c5df821d021a1aac6fb401f80561bdc8478b9500061324074818b1b4600ac8478b9500060e240188383003e19a427980419332265c01bcbe3134d007e0f081e300b600ac8478b950316000c37b84c901d20e2407e801f006e00c41c1836b07f219bc3198e370df605f44cf8999132e126c17b83490f4d00de6cb800f069e387a018c02b211e2e540c583830006132400b8031006a03a406b403581e603c4847838307121bdc8e691df02922d1c5f18b3e806300ac8478383002e2e540c580030dee132402d803103b20f448ef83a505de043472680ef1b4a37ac37d81551fb23942018c02b211e0e0c00b80030dee13240748e248057000c0f480208053162c214401d82d601da001c4d50012133400e80350056135400184cd003a00a2015c4d500560074266803701520a240188142806f007426a80d5005613542668048803b135401584cd0092135400e813900061334004802b006e010425081eb0ff61eac03e4041801200dc08981eb035500de02182a0805700dc26a800304a613540158041067204e425087fb0f561fcc7b285812316154c8d240378082135401584cd00060ce409c8037005247f43f981a1155e08ba01bc339084604e2015c04109aa00242668003009e037c02183ef005200ac10b82c305c500ae25087f31ec23d9401580370135010e2c1804704a6010c05e404f8b0604e4107825d008712148c6404189aa1334020801d05420afc0218279155e0cf2021c00917c60b82020c4d5099a0b3c001818f16720a0400482e107960fb437688050e060bd402082bf07e20a8403281e7070601da020c00905c22ce41e58089054100d610b82e105c60b0c02340299672091412982c305f10076021801d01be000c26a8009099a016c37c8041030e00d433486631ff6013c01440358086007400184d50012133402d815f044e044411a820b044a046c1118565090a15f431b91f68053088c113811b037a08d200ec0df09aa1a5402d8029003a045c09784d502a202640208165030e0cfc063401d81be1354021801d23f200d200ec66300860fd416f802905b6094404b801c8087037c04a402981be135408281030052025c34a401d89aa0072014c12d01be135434a801d9f1e0102001c4d5003a13540008003020d007601a8003803a199432f84d5099a000c00081770166049a001c4d50d2a1354052801d0cc6000c13d83850272016c26682771fbe08640538009032a059c0f58305053a0a7c2cd80528007016c83e80a5003a198c32f84cd000603940b08fdf0562037406c915b03020d542954003814a007433184cd00b6043c26a8009099a018c0ff82050006065200ec029021202dc02184d500121be400e84cd00b60dac040807b015203e432981430006040418040818366016c7ef915b024609f2014c0b70086135400486f9003a133402d810b01023f7c014871b0245042e26a805b003a010c00486f9016e042c146811302563c6477d90d31dae0d3c133811c8257016c0e3410b9e8a071c6f0410989aa010c34a40b789aa010c05286948103016c0414063814a0e2c0ab81dd0cd20c52021c4d5099a000403b804307020e1c0314043808602dc335866d120604bc12f4043899a1354000807707a230fc031401d89aa002402d907d008604ac00e91ff04f642bc16d802d0055007609b805b20fa135400e80a70d29007609b84d5003a0e1434a401d826e016c26a8009099a0e3c040801d0055020609c907d00120a0c7d482db020604140848399066e025c17780a30a0d007626a805b0256010c83e8009057208c48578337021619bc13b85bf07ee0074040413789aa13340008381070e049a095c043099a016c26a812d025e04ac1e88367016d04ae0528077022e41f4004823103e1010e26a80090cd6010c09782b1017609ac7cd86f88087016c83e866d0fca09ec02184d5099a00041c0812780c601da08ec11d1bb1010e26a8042823b044c7a48f011e7e434c83e8ed882370894070822281371bb404d407b87f601ea088c67b0449043e0d280e481eb0084086804501ea3952084c3010b0a0424087872b09a6074a087c10f03d60802087c14b23d207ac14f4109840609b207fc67b13210136251804d09f210f207ccf391e8a28546f040ef9b4a393450a8e4e8107020c0e381db1e59020e6ea80831b9d034e29091c481a316a410940bf83d6072a00cc01909f216cc05f80151fa9033606681b1069e374a066cdd7038e3cea065c0cb1b9a22dc6eb40cb83b60d3c79740c5818a15c2060c0c11ba6020c6e640c183b6071c79440bf8b6a10d4247408d811a162400d807703fa02fc0468589003601dc7b0903d022102fe26a808c803702340c3837f0036073a034c0e905d2023c03440a1833a05d2046c08d030e0dfc05080b58312073a050c08d030e155c2ac8526810f155c2ac8086811b02340a78ade811b08cc34a4087a07e)) (q (ReplayFast.packedGroup 6 0x16c02140058712014a000c00f00b60084011805b00420004002866b00b6003c015400180b6003c010800720fa00c4022801500060144319803b002245dc19b80750cde16f401f80470186009c000851d0392073c81b8033002604f41c5824a8027054c02582770369004601d8633004200f4007801500b601440188007008a000c0aa8fd521fe16f43378013008e000401781750036004426c84850b36070201ec03b0c660084007801500b6000c0198057023e00f40318089008e19ba01ec003017601b4044403b8c660a6c064801500b6000c092801f017601b40204021802a016c0108039808e010a010c05b002a0082007c01500b619b40078021810a070c0298042801f016c336808300b6000c33686630cd2011400a8fd922ae00840aa807d0392073c0308cb107120e2c1588ad9001d005602784dd0a02016c0048051002a0c5c0c6401580b6014401c8069002900e603d800301020d44003401580f6055c02784dd0a02028c02d800900a2114c7ea8031002a061403c8045013a41640fb8520806b01140478062806300c41a781db1a5900c65e788b7178d00b6206826101d100960fd8070801b000c0334005801a03340068005018100660188990800b0114006800500321c6c0018fdf024201ac01a40198e36071c7194005801a0304066871b17aa001401280190076377a012cd9d03ae36d200cc04d02b90036006841f019619b400c81130c160cdc7eb8171008a055200cc00d0006095c02a860b066e41f40228663006e0164070802d137500360228025007a00140058f2f0cda3cda005c21100a20064039800d00163f5401c85b3086e13dc037403d9abe34cc2f28118804b00141a78dcd17aa000c35f8ddb222a36d404380250946022c83e805d1b7a00f428680510ae214740bd8db6810f17bc0e2843b001a002c1088039010d022e01284a301a500f612791870a2636da00cc0190e0100ae015803c8047008c77781db1b81019e0b580fa805f00bc033401b803605d203dc4dd00f5022612080ff02e9021e02884f680030344000408584760002040cd4d000101f605c800080f744b4000407380e60002037c129000101b60ec800080d3081c000406581da0002031c0fd0001017e8e6800080ab488c0004053a11e0002028c5a10001013e2c3800080931bc400040478dee0002022c4c9000100fe2d480008077169c00040298b160002012c5890001008e1a788b71b7d0086305907d066e0b6a003c48301c900060008003004100060f480e3000e033c821805b004a00042068311008e166c38b80db00460c947c38b2f0fe60cb47b286e70c9a01bc18e400181c600040228113015a03a4150802901ee3892014c04501c602440048047060e0a9a012d04300b607a434d869d054e0024196402387122ecc179401b81c20042004c187007e002400180b10e5500260c38023031200fc00d800900aa14ac352802509ba476c2ab85050a02000c10d802309ae10d4332803b075e451404b83ab074a3552012c03f00360094747801b007e008c0128009030e124c00186f321720c0c0148d48807f061c2d0803f004606248ed8048807f000c0c381cf02c20e0c125401b8006006c911803e8037061c027803f234602e40e481cf010e006c3528cb11fa9013e0c3823b007f32443954033807e367a015c34f03b63cca014c24901e900960d686f880470e140c54009801200947bd802b0045009600180090b4200cc0138187009e008c2c384dd042a00a48ed86a30d4a02141049059233641f47ea866518b216d42648161002a055416d848f056215c456c805117f205344c940238012009c0c38691004623dc88a8024809f00243788032801300cc0278009030e1be474780df070642e40e780a304b1013e073804f030e1cac1c1914121720f4c0a2907d00a5013e01986910de61caa019c033009e0e0c001872a809f013c01980030e560fc409d81f30d21013e0198187009e41f429591db0d461a942ab800300a610a41e9872a809f00cc0c381a706ca1a8c352804f23b6155c214800300a71a8c01080450686415c5eb805e809f061c05a4033a446013c1bf80330d21013e8538187047501261738043800601060cd8174804b061c1bf81890a5608ec194832b203204c417380250992000c33681e5047e017a014c5a106fe061c0ab91db03120732012c6a50d460dfc17d818700820df41d383a900860234012815700d900960578029004a342c09a8274804b06a4115803b039e1684049822d004a19ac1d74043830e0dfc021404186fe061c02080438156073a020c1a905f602bc126802503aa0d6c35186a500520b9c2d0869706fe009c0468359018a0a1414584dd0a360da404580e5014a1324050806880531bc40144031802e010c010908f07120dac26780410dee00dc2c1803103ea07e2018c021244626044bf803104c5010e02080210dee01dc0f380430a8e488c131404380ee26040fc86ab0266008437b816f03223a72020c02100820b9c19e4041804210cc4bc4037930e00dc0f589da806f005c4c340358562007a019c58b234500c60a591e8805716840c383831a9a41ec0e786150669007e3e889ad12f6005e01584c9067a000c01584c9003e005c5ca8b33172a03aa00bc01f019200ac8478b9503160e0c1c480030dee132402d91cd03b2) (ReplayFast.packedGroup 3 0x2800707e6005c0238001008a01dc02d800323be2efc8d780e9011e00d400c839d00fe0b742158da2800f00040064005800601140028001003a011c00b897d13120064329802900be00b404780351c7d0016012800180b6000c12d804500b600240008005086e0d54000805b000a07147fd8039013d001602a84dd009e000402d800900060124023866b000a00dc0058991131226042c083cd090a077c00391a6801702fc00180370b06137402783cd005e05fc34e84b1090a077c003c805003e1ea48df400580b6009c000800900a2013c1b0800b010201941aa81ef05e100060288069002a00043488005002a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30235 : (runProg 6 (evenMask 217) (s30235,get4 s30235 0) p30235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h44 h60 h63 h64 h78 h79 h80 h88 h103 h104 h120 h124 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s30235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3880,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u16 (R u14 Z791 14) 16),(R Z4922 u79 79),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1645,Z6062,Z1645,Z1645⟩,⟨(R u49 Z2589 49),Z6914,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z162 u20 20),(R Z4207 u79 79),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u29 Z1044 29),(R Z5233 u79 79),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u104 Z1863 104),(R Z6248 u88 88),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2965,Z7243,Z2965,Z2965⟩⟩,⟨⟨Z325,Z4414,Z325,Z325⟩,⟨(R u93 Z1292 93),(R Z5377 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),(R Z6482 u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3320,(R (R Z7677 u64 64) u88 88),Z3320,Z3320⟩⟩,⟨⟨Z542,(R Z4772 u79 79),Z542,Z542⟩,⟨Z1444,Z5693,Z1444,Z1444⟩,⟨(R u45 Z2337 45),Z6692,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3991,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z907 u20 20),Z4952,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1723,Z6102,Z1723,Z1723⟩,⟨(R u120 Z2660 120),(R Z6977 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z182,(R Z4256 u20 20),Z182,Z182⟩,⟨Z1119,(R Z5263 u79 79),Z1119,Z1119⟩,⟨(R Z1950 u40 40),(R Z6356 u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z3018 63),(R Z7501 u88 88),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩,⟨⟨(R u16 Z364 16),Z4495,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1335,Z5434,Z1335,Z1335⟩,⟨Z2232,Z6524,Z2232,Z2232⟩,⟨Z3378,Z7725,Z3378,Z3378⟩⟩,⟨⟨(R u16 Z570 16),(R (R Z4791 u20 20) u103 103),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u93 Z1488 93),Z5841,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),Z6729,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4031,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z957 u20 20),Z5015,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1765,Z6154,Z1765,Z1765⟩,⟨(R u120 Z2773 120),(R Z7035 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4296 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1155,(R Z5296 u79 79),Z1155,Z1155⟩,⟨(R Z2002 u40 40),(R Z6400 u64 64),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u60 Z3067 60),Z7558,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z459,Z4583,Z459,Z459⟩,⟨Z1370,Z5516,Z1370,Z1370⟩,⟨(R u44 Z2253 44),(R Z6566 u64 64),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3488,Z7789,Z3488,Z3488⟩⟩,⟨⟨Z594,Z4826,Z594,Z594⟩,⟨(R u29 Z1504 29),(R Z5984 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2513 113),(R Z6823 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4094,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1018,(R Z5208 u79 79),Z1018,Z1018⟩,⟨(R u44 Z1826 44),Z6194,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u120 Z2871 120),Z7128,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z289,Z4342,Z289,Z289⟩,⟨Z1200,(R Z5335 u20 20),Z1200,Z1200⟩,⟨(R u109 Z2116 109),Z6442,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3207,(R Z7631 u64 64),Z3207,Z3207⟩⟩,⟨⟨Z509,(R Z4735 u20 20),Z509,Z509⟩,⟨Z1408,Z5567,Z1408,Z1408⟩,⟨(R u109 Z2319 109),Z6658,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3540⟩,⟨⟨(R u16 Z729 16),Z4853,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1556 29),Z6024,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2549 113),(R Z6880 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3884,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u16 Z802 16),(R Z4928 u79 79),(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6078,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2603 113),Z6950,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4214 u79 79),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u93 Z1082 93),(R Z5242 u79 79),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),Z6258,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2991,Z7251,Z2991,Z2991⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4438 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1307,(R Z5398 u20 20),Z1307,Z1307⟩,⟨Z2187,(R (R Z6492 u64 64) u88 88),Z2187,Z2187⟩,⟨Z3333,(R Z7683 u88 88),Z3333,Z3333⟩⟩,⟨⟨Z554,(R (R Z4776 u79 79) u103 103),Z554,Z554⟩,⟨Z1451,Z5720,Z1451,Z1451⟩,⟨(R u109 Z2357 109),(R Z6700 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3996,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z923,Z4957,Z923,Z923⟩,⟨Z1736,Z6118,Z1736,Z1736⟩,⟨(R Z2678 u124 124),Z6992,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z186,(R Z4266 u20 20),Z186,Z186⟩,⟨Z1139,(R Z5270 u79 79),Z1139,Z1139⟩,⟨(R u104 Z1963 104),Z6366,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R (R Z3047 u124 124) u127 127),(R Z7507 u88 88),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨Z380,Z4519,Z380,Z380⟩,⟨Z1352,Z5459,Z1352,Z1352⟩,⟨(R Z2238 u108 108),Z6534,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3417,Z7736,Z3417,Z3417⟩⟩,⟨⟨(R u44 Z575 44),Z4799,(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u93 Z1492 93),Z5956,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u104 Z2475 104),Z6739,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4054 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z967,(R Z5031 u103 103),Z967,Z967⟩,⟨Z1791,Z6164,Z1791,Z1791⟩,⟨Z2778,(R Z7095 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z247,Z4316,Z247,Z247⟩,⟨Z1161,(R Z5313 u20 20),Z1161,Z1161⟩,⟨(R u120 (R u104 Z2070 104) 120),Z6410,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7576 u88 88),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z475,Z4615,Z475,Z475⟩,⟨Z1381,Z5526,Z1381,Z1381⟩,⟨(R u60 (R u44 Z2259 44) 60),Z6582,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨Z3495,(R Z7839 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z4830 u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5992,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2519 113),Z6839,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4103,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R Z5213 u79 79),Z1025,Z1025⟩,⟨(R u44 Z1833 44),Z6210,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u120 (R u104 Z2878 104) 120),Z7165,(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩⟩,⟨⟨(R Z297 u78 78),Z4352,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1215,(R Z5347 u20 20),Z1215,Z1215⟩,⟨(R u44 Z2139 44),(R Z6450 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7639 u88 88),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z513,Z4740,Z513,Z513⟩,⟨Z1412,Z5603,Z1412,Z1412⟩,⟨(R u109 Z2323 109),Z6666,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3547⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R Z4860 u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6034,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u113 Z2553 113),Z6888,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3974,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4932 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6086,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6959 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z174,(R Z4227 u79 79),Z174,Z174⟩,⟨Z1098,(R Z5251 u79 79),Z1098,Z1098⟩,⟨Z1924,Z6274,Z1924,Z1924⟩,⟨(R Z2995 u124 124),(R Z7291 u64 64),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4451,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1321,Z5418,Z1321,Z1321⟩,⟨(R u44 Z2198 44),Z6500,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3351,Z7688,Z3351,Z3351⟩⟩,⟨⟨(R Z561 u79 79),(R Z4782 u79 79),(R Z561 u79 79),(R Z561 u79 79)⟩,⟨(R Z1463 u124 124),Z5745,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2363 109),(R Z6712 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4007,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z928,(R Z4971 u103 103),Z928,Z928⟩,⟨Z1753,Z6128,Z1753,Z1753⟩,⟨Z2731,Z7003,Z2731,Z2731⟩⟩,⟨⟨Z190,(R Z4278 u20 20),Z190,Z190⟩,⟨(R Z1144 u88 88),(R Z5278 u79 79),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1989,Z6382,Z1989,Z1989⟩,⟨(R Z3051 u127 127),(R (R Z7511 u64 64) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4532,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1356,Z5468,Z1356,Z1356⟩,⟨(R u44 Z2243 44),Z6550,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3454,Z7755,Z3454,Z3454⟩⟩,⟨⟨Z579,Z4804,Z579,Z579⟩,⟨(R u93 Z1496 93),Z5964,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2505 49),Z6746,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3680⟩⟩,⟨⟨⟨Z87,Z4064,Z87,Z87⟩,⟨Z979,(R (R Z5193 u20 20) u79 79),Z979,Z979⟩,⟨(R Z1813 u103 103),Z6178,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u63 Z2805 63),(R Z7112 u88 88),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨(R u14 Z262 14),Z4328,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1172,(R Z5318 u20 20),Z1172,Z1172⟩,⟨(R u104 Z2074 104),Z6426,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3179 u61 61) u64 64),Z7591,(R (R Z3179 u61 61) u64 64),(R (R Z3179 u61 61) u64 64)⟩⟩,⟨⟨Z489,Z4655,Z489,Z489⟩,⟨Z1391,Z5537,Z1391,Z1391⟩,⟨(R u45 Z2299 45),Z6590,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3501,Z7844,Z3501,Z3501⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4838,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1528 93),Z6008,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),Z6850,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3774⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4192 u20 20) u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1035,(R Z5222 u79 79),Z1035,Z1035⟩,⟨Z1847,Z6218,Z1847,Z1847⟩,⟨Z2893,(R Z7172 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z308,Z4382,Z308,Z308⟩,⟨(R (R Z1226 u20 20) u56 56),(R Z5357 u20 20),(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨(R u44 Z2151 44),(R Z6458 u88 88),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u120 Z3304 120),(R Z7647 u88 88),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z524,Z4744,Z524,Z524⟩,⟨(R u60 Z1417 60),Z5633,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2328 109),Z6674,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3566⟩,⟨⟨(R u16 Z783 16),Z4871,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1580 93),Z6046,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2557 113),Z6895,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3984 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,(R Z4941 u20 20),Z883,Z883⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6094,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2617 113),(R Z6971 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z178,(R Z4236 u79 79),Z178,Z178⟩,⟨Z1109,(R Z5259 u79 79),Z1109,Z1109⟩,⟨(R Z1946 u40 40),Z6288,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u63 (R u60 Z3000 60) 63),Z7356,(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z356,Z4486,Z356,Z356⟩,⟨Z1328,Z5424,Z1328,Z1328⟩,⟨Z2215,Z6516,Z2215,Z2215⟩,⟨Z3359,(R Z7704 u64 64),Z3359,Z3359⟩⟩,⟨⟨Z565,(R Z4787 u20 20),Z565,Z565⟩,⟨(R u93 Z1484 93),(R Z5791 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),Z6721,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4015,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z933,Z4996,Z933,Z933⟩,⟨Z1760,Z6136,Z1760,Z1760⟩,⟨(R Z2757 u56 56),Z7027,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z194,(R Z4286 u20 20),Z194,Z194⟩,⟨Z1148,(R (R Z5287 u79 79) u103 103),Z1148,Z1148⟩,⟨Z1996,Z6390,Z1996,Z1996⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z7530 u64 64),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u1 Z421 1),Z4555,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1360,Z5479,Z1360,Z1360⟩,⟨(R u60 (R u44 Z2248 44) 60),Z6558,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨Z3460,(R Z7765 u64 64),Z3460,Z3460⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),(R Z4818 u103 103),(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1500,Z5976,Z1500,Z1500⟩,⟨(R u113 Z2509 113),(R Z6794 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4074,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z985,(R (R Z5198 u20 20) u79 79),Z985,Z985⟩,⟨Z1818,(R Z6186 u88 88),Z1818,Z1818⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R Z7117 u64 64) u88 88),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z276,Z4334,Z276,Z276⟩,⟨(R Z1196 u88 88),(R Z5329 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z6434,Z2083,Z2083⟩,⟨(R Z3183 u61 61),(R Z7622 u64 64),(R Z3183 u61 61),(R Z3183 u61 61)⟩⟩,⟨⟨Z505,Z4676,Z505,Z505⟩,⟨Z1401,Z5554,Z1401,Z1401⟩,⟨(R u109 Z2314 109),(R Z6598 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3527,Z7849,Z3527,Z3527⟩⟩,⟨⟨(R u16 (R u14 Z684 14) 16),Z4849,(R u16 (R u14 Z684 14) 16),(R u16 (R u14 Z684 14) 16)⟩,⟨(R u93 Z1535 93),Z6016,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2529 49),(R Z6873 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4200 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1039,(R (R Z5227 u79 79) u103 103),Z1039,Z1039⟩,⟨Z1854,Z6238,Z1854,Z1854⟩,⟨Z2946,(R Z7214 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z320,(R Z4392 u103 103),Z320,Z320⟩,⟨(R u29 Z1267 29),(R Z5368 u20 20),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2171,(R Z6474 u88 88),Z2171,Z2171⟩,⟨(R (R Z3313 u124 124) u127 127),(R Z7655 u88 88),(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩,⟨⟨Z534,(R (R Z4768 u20 20) u79 79),Z534,Z534⟩,⟨(R u60 Z1429 60),Z5666,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6682,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3589⟩,⟨⟨(R u16 Z787 16),Z4889,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1606,(R Z6054 u88 88),Z1606,Z1606⟩,⟨(R u49 Z2578 49),(R Z6900 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3881,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u16 (R u14 Z792 14) 16),(R Z4923 u79 79),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6064,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2590 49),(R Z6947 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z163,(R Z4210 u79 79),Z163,Z163⟩,⟨(R u93 Z1070 93),(R Z5236 u79 79),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1868 u108 108),Z6252,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2978,Z7245,Z2978,Z2978⟩⟩,⟨⟨Z329,Z4416,Z329,Z329⟩,⟨(R u93 Z1293 93),(R Z5385 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),(R Z6484 u88 88),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3323,(R Z7678 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z4773 u79 79),Z546,Z546⟩,⟨Z1445,Z5700,Z1445,Z1445⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6694,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3992,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,Z4953,Z920,Z920⟩,⟨Z1733,Z6106,Z1733,Z1733⟩,⟨(R u120 Z2661 120),(R Z6979 u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z183,(R Z4258 u20 20),Z183,Z183⟩,⟨Z1120,(R Z5266 u79 79),Z1120,Z1120⟩,⟨(R u104 Z1951 104),Z6358,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3041,(R Z7502 u88 88),Z3041,Z3041⟩⟩,⟨⟨Z365,Z4506,Z365,Z365⟩,⟨Z1347,Z5438,Z1347,Z1347⟩,⟨Z2235,Z6528,Z2235,Z2235⟩,⟨Z3382,Z7727,Z3382,Z3382⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),(R Z4793 u20 20),(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R u93 Z1489 93),Z5845,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2435,(R Z6730 u64 64),Z2435,Z2435⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z958 u20 20),Z5016,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1770,Z6156,Z1770,Z1770⟩,⟨(R u120 Z2774 120),(R Z7036 u64 64),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4306 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1156,(R Z5298 u79 79),Z1156,Z1156⟩,⟨(R u104 Z2067 104),(R Z6402 u88 88),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u60 (R u44 Z3068 44) 60),Z7559,(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u14 Z460 14),Z4599,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1374,Z5521,Z1374,Z1374⟩,⟨(R u60 (R u44 Z2254 44) 60),(R Z6568 u64 64),(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨Z3489,(R Z7790 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z599,Z4827,Z599,Z599⟩,⟨(R u29 Z1505 29),Z5986,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2514 113),(R Z6824 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4096,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1019,(R Z5210 u79 79),Z1019,Z1019⟩,⟨(R u44 Z1827 44),Z6196,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u120 (R u104 Z2872 104) 120),Z7131,(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩⟩,⟨⟨(R Z294 u78 78),Z4346,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1203,(R Z5340 u20 20),Z1203,Z1203⟩,⟨(R u109 Z2121 109),Z6444,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3208,(R Z7634 u88 88),Z3208,Z3208⟩⟩,⟨⟨(R Z510 u78 78),Z4736,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1409,Z5572,Z1409,Z1409⟩,⟨(R u109 Z2320 109),Z6660,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3543⟩,⟨⟨(R u16 Z732 16),Z4854,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6026 u64 64),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u113 Z2550 113),(R Z6882 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4929 u79 79) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6080,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2604 113),Z6954,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z167 u20 20),(R Z4215 u79 79),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u93 Z1088 93),(R Z5248 u79 79),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1906 109),Z6260,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2992,Z7259,Z2992,Z2992⟩⟩,⟨⟨(R Z349 u103 103),Z4442,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1309,(R Z5401 u20 20),Z1309,Z1309⟩,⟨(R Z2188 u108 108),Z6494,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3335,(R (R Z7684 u64 64) u88 88),Z3335,Z3335⟩⟩,⟨⟨Z558,(R Z4777 u79 79),Z558,Z558⟩,⟨Z1453,(R Z5727 u103 103),Z1453,Z1453⟩,⟨(R u109 Z2358 109),(R Z6706 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z924,Z4961,Z924,Z924⟩,⟨Z1737,Z6120,Z1737,Z1737⟩,⟨(R u49 Z2682 49),Z6995,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z187,(R Z4272 u20 20),Z187,Z187⟩,⟨Z1140,(R Z5271 u79 79),Z1140,Z1140⟩,⟨(R u104 Z1966 104),Z6368,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R (R Z3048 u124 124) u127 127),(R Z7508 u88 88),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4524 u103 103),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1353,Z5464,Z1353,Z1353⟩,⟨(R Z2239 u108 108),Z6536,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3427,Z7737,Z3427,Z3427⟩⟩,⟨⟨(R u16 Z576 16),Z4800,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1493 93),Z5958,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6742,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4055 u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z968,Z5037,Z968,Z968⟩,⟨Z1799,(R Z6166 u64 64),Z1799,Z1799⟩,⟨Z2785,(R Z7106 u64 64),Z2785,Z2785⟩⟩,⟨⟨(R u14 Z255 14),Z4318,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1165,(R Z5314 u20 20),Z1165,Z1165⟩,⟨(R u104 Z2071 104),Z6412,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7577 u64 64) u88 88),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4627 u103 103),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1382,Z5527,Z1382,Z1382⟩,⟨(R u60 (R u44 Z2261 44) 60),Z6584,(R u60 (R u44 Z2261 44) 60),(R u60 (R u44 Z2261 44) 60)⟩,⟨Z3496,Z7840,Z3496,Z3496⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4832,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1509 29),Z5994,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2521 113),Z6842,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4104,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1029,(R Z5215 u79 79),Z1029,Z1029⟩,⟨Z1834,Z6212,Z1834,Z1834⟩,⟨(R u120 (R u104 Z2880 104) 120),Z7168,(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩⟩,⟨⟨(R Z298 u78 78),Z4362,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1222 u20 20),(R Z5350 u20 20),(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u44 Z2140 44),(R Z6452 u88 88),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7640 u88 88),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,Z4741,Z518,Z518⟩,⟨Z1413,Z5612,Z1413,Z1413⟩,⟨(R u109 Z2324 109),Z6668,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3550⟩,⟨⟨(R u16 (R u14 Z780 14) 16),Z4861,(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨(R u29 Z1567 29),Z6036,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2554 113),(R Z6889 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3976,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4935 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6088,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2614 113),Z6962,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z175,(R Z4231 u79 79),Z175,Z175⟩,⟨Z1099,(R Z5252 u79 79),Z1099,Z1099⟩,⟨Z1931,Z6278,Z1931,Z1931⟩,⟨(R Z2996 u124 124),(R Z7308 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z353,Z4462,Z353,Z353⟩,⟨Z1322,Z5420,Z1322,Z1322⟩,⟨(R u44 Z2199 44),Z6510,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3352,Z7691,Z3352,Z3352⟩⟩,⟨⟨Z562,(R Z4784 u20 20),Z562,Z562⟩,⟨(R u29 Z1474 29),Z5769,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6713,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4008,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z930,Z4974,Z930,Z930⟩,⟨Z1754,Z6130,Z1754,Z1754⟩,⟨Z2734,Z7004,Z2734,Z2734⟩⟩,⟨⟨Z191,(R Z4280 u20 20),Z191,Z191⟩,⟨(R Z1145 u88 88),(R Z5280 u79 79),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1990,Z6384,Z1990,Z1990⟩,⟨(R u60 Z3054 60),Z7517,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z406,Z4534,Z406,Z406⟩,⟨Z1357,(R Z5473 u103 103),Z1357,Z1357⟩,⟨(R u44 Z2244 44),Z6552,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3455,(R Z7758 u64 64),Z3455,Z3455⟩⟩,⟨⟨(R u44 Z580 44),Z4814,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u93 Z1497 93),Z5966,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2506 113),(R Z6747 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3682⟩⟩,⟨⟨⟨Z88,Z4066,Z88,Z88⟩,⟨Z980,(R (R Z5194 u20 20) u79 79),Z980,Z980⟩,⟨(R Z1814 u103 103),Z6180,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u63 Z2807 63),(R Z7113 u88 88),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z263,Z4330,Z263,Z263⟩,⟨Z1174,(R (R Z5319 u20 20) u103 103),Z1174,Z1174⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6428,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7596 u64 64),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z499,Z4656,Z499,Z499⟩,⟨Z1394,(R Z5543 u103 103),Z1394,Z1394⟩,⟨(R u45 Z2303 45),Z6592,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3503,Z7846,Z3503,Z3503⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4839,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1530 93),Z6010,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2525 49),Z6851,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4194 u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1036 u88 88),(R Z5223 u79 79),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1848,Z6220,Z1848,Z1848⟩,⟨(R u113 Z2921 113),(R Z7203 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z309,Z4384,Z309,Z309⟩,⟨(R (R Z1227 u20 20) u56 56),(R Z5358 u20 20),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2156,(R Z6460 u88 88),Z2156,Z2156⟩,⟨(R u120 Z3305 120),(R Z7649 u88 88),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z528,Z4745,Z528,Z528⟩,⟨(R u60 Z1420 60),Z5638,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2329,Z6676,Z2329,Z2329⟩,Z3572⟩,⟨⟨(R u16 Z784 16),(R Z4881 u103 103),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1581 93),Z6048,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2558 113),Z6896,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3986 u20 20),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z904 u20 20),(R Z4942 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6096,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2626,(R Z6972 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z179,(R Z4246 u79 79),Z179,Z179⟩,⟨Z1111,(R (R Z5260 u79 79) u103 103),Z1111,Z1111⟩,⟨(R Z1947 u40 40),(R Z6292 u64 64),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u63 (R u60 Z3005 60) 63),Z7390,(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨(R u16 Z358 16),Z4490,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1329,Z5426,Z1329,Z1329⟩,⟨Z2229,Z6518,Z2229,Z2229⟩,⟨Z3372,Z7720,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z566 16),(R Z4788 u20 20),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R u93 Z1485 93),Z5809,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u63 (R u45 Z2396 45) 63),Z6722,(R u63 (R u45 Z2396 45) 63),(R u63 (R u45 Z2396 45) 63)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4016,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z934,Z4997,Z934,Z934⟩,⟨Z1761,Z6146,Z1761,Z1761⟩,⟨(R u120 Z2762 120),Z7029,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4288 u20 20),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1149,(R (R Z5290 u79 79) u103 103),Z1149,Z1149⟩,⟨(R Z1998 u40 40),Z6392,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u60 Z3061 60),Z7533,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4556,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1363,(R Z5483 u103 103),Z1363,Z1363⟩,⟨(R u60 (R u44 Z2250 44) 60),Z6560,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨Z3462,Z7782,Z3462,Z3462⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4819,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R u29 Z1501 29),Z5978,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R Z6805 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z986,(R (R Z5201 u20 20) u79 79),Z986,Z986⟩,⟨(R u44 Z1820 44),(R Z6188 u88 88),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u120 Z2867 120),Z7118,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z283,Z4336,Z283,Z283⟩,⟨(R Z1197 u88 88),(R Z5330 u20 20),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z6436,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3195,Z7625,Z3195,Z3195⟩⟩,⟨⟨(R Z506 u78 78),Z4702,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1404,(R Z5560 u103 103),Z1404,Z1404⟩,⟨(R u109 Z2316 109),(R Z6600 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3528,(R Z7850 u64 64),Z3528,Z3528⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),Z4850,(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1553,Z6018,Z1553,Z1553⟩,⟨(R u49 Z2530 49),Z6875,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4202 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1040 u88 88),(R Z5228 u79 79),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z1856 104),Z6242,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u60 Z2958 60),(R Z7233 u88 88),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z321,Z4394,Z321,Z321⟩,⟨(R u93 Z1281 93),(R (R Z5374 u20 20) u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2179,(R Z6476 u88 88),Z2179,Z2179⟩,⟨Z3317,(R (R Z7659 u64 64) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z536,(R Z4769 u79 79),Z536,Z536⟩,⟨Z1440,Z5667,Z1440,Z1440⟩,⟨(R u45 Z2334 45),Z6684,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3591⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z4892,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u16 Z1623 16),(R Z6056 u88 88),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2579 49),Z6903,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3882,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u16 (R u14 Z793 14) 16),(R Z4926 u79 79),(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R Z1654 u88 88),Z6066,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2591 49),Z6948,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z164 u20 20),(R Z4211 u79 79),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u93 Z1076 93),(R Z5237 u79 79),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 Z1873 45),Z6254,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2979,Z7246,Z2979,Z2979⟩⟩,⟨⟨Z332,Z4422,Z332,Z332⟩,⟨(R u93 Z1299 93),(R (R Z5392 u20 20) u103 103),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2185 u108 108),(R Z6486 u88 88),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3325,(R Z7679 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z547,(R Z4774 u79 79),Z547,Z547⟩,⟨Z1447,Z5711,Z1447,Z1447⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6696,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3994,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z921,Z4955,Z921,Z921⟩,⟨Z1734,Z6108,Z1734,Z1734⟩,⟨(R u120 Z2667 120),(R (R Z6981 u64 64) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z184,(R Z4260 u20 20),Z184,Z184⟩,⟨Z1128,(R Z5268 u79 79),Z1128,Z1128⟩,⟨(R u104 Z1954 104),Z6360,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3045,(R Z7503 u88 88),Z3045,Z3045⟩⟩,⟨⟨(R u16 Z367 16),Z4515,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1348,Z5445,Z1348,Z1348⟩,⟨(R Z2236 u108 108),(R Z6530 u64 64),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3385,Z7730,Z3385,Z3385⟩⟩,⟨⟨Z573,(R Z4794 u20 20),Z573,Z573⟩,⟨(R u93 Z1490 93),Z5855,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u44 (R u16 Z2442 16) 44),(R Z6736 u88 88),(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4042,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z959 u20 20),Z5023,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1788,Z6158,Z1788,Z1788⟩,⟨(R u120 Z2775 120),(R Z7056 u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z239 65),Z4314,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1158,(R Z5301 u79 79),Z1158,Z1158⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z6404 u88 88),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z7565 u64 64),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R u14 Z471 14),Z4602,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1375,Z5522,Z1375,Z1375⟩,⟨(R u60 (R u44 Z2256 44) 60),Z6578,(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨Z3491,(R Z7793 u64 64),Z3491,Z3491⟩⟩,⟨⟨Z605,Z4828,Z605,Z605⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5988,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2515 113),(R (R Z6828 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4098,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1023,(R Z5211 u79 79),Z1023,Z1023⟩,⟨Z1828,Z6198,Z1828,Z1828⟩,⟨(R u120 (R u104 Z2874 104) 120),Z7139,(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩⟩,⟨⟨(R Z295 u78 78),Z4347,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1204,(R Z5341 u20 20),Z1204,Z1204⟩,⟨(R u109 Z2122 109),(R Z6446 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3209,(R Z7637 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R Z511 u78 78),Z4737,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1410,Z5579,Z1410,Z1410⟩,⟨(R u109 Z2321 109),Z6662,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3545⟩,⟨⟨(R Z750 u13 13),Z4857,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u29 Z1564 29),(R Z6028 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2551 113),Z6885,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4930 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6082,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 Z2605 113),Z6956,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z172,(R Z4219 u79 79),Z172,Z172⟩,⟨Z1095,(R Z5249 u79 79),Z1095,Z1095⟩,⟨(R u109 Z1917 109),Z6270,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2993 u124 124),Z7284,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4446,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1310,(R Z5403 u20 20),Z1310,Z1310⟩,⟨Z2189,Z6496,Z2189,Z2189⟩,⟨Z3337,(R Z7685 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R Z559 u79 79),(R Z4778 u79 79),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1456,Z5733,Z1456,Z1456⟩,⟨(R u109 Z2360 109),(R Z6708 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4002,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,Z4967,Z926,Z926⟩,⟨Z1749,(R Z6122 u88 88),Z1749,Z1749⟩,⟨(R u113 Z2708 113),Z6996,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z188,(R Z4274 u20 20),Z188,Z188⟩,⟨(R Z1142 u88 88),(R Z5272 u79 79),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1969,Z6378,Z1969,Z1969⟩,⟨(R Z3049 u124 124),(R Z7509 u88 88),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u104 Z386 104),Z4528,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1354,(R Z5465 u103 103),Z1354,Z1354⟩,⟨(R Z2240 u108 108),Z6546,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3451,(R Z7740 u64 64),Z3451,Z3451⟩⟩,⟨⟨(R u16 Z577 16),Z4802,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u93 Z1494 93),Z5960,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2490 49),Z6743,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4058 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,Z5042,Z970,Z970⟩,⟨Z1800,(R Z6168 u64 64),Z1800,Z1800⟩,⟨Z2787,(R Z7108 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u14 Z256 14),Z4319,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1167,(R Z5316 u20 20),Z1167,Z1167⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6414,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7585,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z483,(R Z4631 u103 103),Z483,Z483⟩,⟨Z1383,Z5532,Z1383,Z1383⟩,⟨(R u60 (R u44 Z2262 44) 60),Z6586,(R u60 (R u44 Z2262 44) 60),(R u60 (R u44 Z2262 44) 60)⟩,⟨Z3498,(R Z7841 u64 64),Z3498,Z3498⟩⟩,⟨⟨(R Z615 u108 108),Z4833,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5996,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨Z2522,Z6843,Z2522,Z2522⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4114,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1030,(R Z5217 u79 79),Z1030,Z1030⟩,⟨(R u44 Z1838 44),Z6214,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 (R u104 Z2883 104) 120),(R Z7169 u64 64),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩⟩,⟨⟨(R Z299 u78 78),Z4370,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1223 u20 20) u56 56),(R Z5352 u20 20),(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨(R u44 Z2147 44),(R Z6454 u88 88),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7643 u88 88),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,Z4742,Z519,Z519⟩,⟨Z1414,Z5620,Z1414,Z1414⟩,⟨(R u109 Z2325 109),(R Z6670 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3563⟩,⟨⟨(R u16 (R u14 Z781 14) 16),Z4862,(R u16 (R u14 Z781 14) 16),(R u16 (R u14 Z781 14) 16)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6038,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2555 113),Z6891,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3982 u79 79),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4937 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6090,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2615 113),Z6966,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z176,(R Z4234 u79 79),Z176,Z176⟩,⟨Z1107,(R Z5253 u79 79),Z1107,Z1107⟩,⟨Z1943,Z6280,Z1943,Z1943⟩,⟨(R Z2998 u124 124),Z7330,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z354,Z4476,Z354,Z354⟩,⟨Z1323,Z5422,Z1323,Z1323⟩,⟨Z2204,Z6512,Z2204,Z2204⟩,⟨Z3353,(R Z7696 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R Z563 u79 79),(R Z4785 u20 20),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨(R u29 Z1477 29),Z5774,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),Z6715,(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4010,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z931,Z4980,Z931,Z931⟩,⟨Z1755,Z6132,Z1755,Z1755⟩,⟨Z2753,(R Z7008 u64 64),Z2753,Z2753⟩⟩,⟨⟨Z192,(R (R Z4282 u20 20) u103 103),Z192,Z192⟩,⟨Z1146,(R Z5283 u79 79),Z1146,Z1146⟩,⟨Z1994,Z6386,Z1994,Z1994⟩,⟨(R u60 (R u44 Z3055 44) 60),Z7519,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u1 Z408 1),Z4535,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1358,Z5474,Z1358,Z1358⟩,⟨(R u60 (R u44 Z2245 44) 60),Z6554,(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨Z3456,Z7761,Z3456,Z3456⟩⟩,⟨⟨(R u44 Z581 44),Z4815,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u93 Z1498 93),Z5968,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2507 113),Z6759,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3684⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4068,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z983,(R (R Z5196 u20 20) u79 79),Z983,Z983⟩,⟨Z1815,Z6182,Z1815,Z1815⟩,⟨(R u120 Z2817 120),(R Z7115 u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u14 Z267 14),Z4331,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1193,(R Z5322 u20 20),Z1193,Z1193⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6430,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R Z3181 u61 61) u64 64),Z7599,(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩,⟨⟨Z500,Z4666,Z500,Z500⟩,⟨Z1395,Z5544,Z1395,Z1395⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u61 61),Z6594,(R (R u45 (R Z2312 u13 13) 45) u61 61),(R (R u45 (R Z2312 u13 13) 45) u61 61)⟩,⟨Z3505,(R Z7847 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4843,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1531 93),Z6012,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),(R Z6855 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4196 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1037 u88 88),(R Z5224 u79 79),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z1850 104),Z6224,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2933 113),Z7210,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z310,Z4386,Z310,Z310⟩,⟨Z1254,(R Z5363 u20 20),Z1254,Z1254⟩,⟨Z2161,(R Z6470 u88 88),Z2161,Z2161⟩,⟨Z3306,(R (R Z7651 u64 64) u88 88),Z3306,Z3306⟩⟩,⟨⟨Z529,Z4746,Z529,Z529⟩,⟨(R u60 Z1423 60),Z5645,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u45 Z2331 45),Z6678,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3574⟩,⟨⟨(R u16 Z785 16),Z4883,(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1590 93),Z6050,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2575,Z6897,Z2575,Z2575⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3988 u20 20),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z905 u20 20),(R Z4945 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6098 u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2628,(R Z6973 u88 88),Z2628,Z2628⟩⟩,⟨⟨Z180,(R Z4247 u79 79),Z180,Z180⟩,⟨Z1114,(R Z5261 u79 79),Z1114,Z1114⟩,⟨(R Z1948 u40 40),Z6350,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 (R u60 Z3006 60) 63),(R Z7397 u64 64),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩,⟨⟨Z359,Z4492,Z359,Z359⟩,⟨Z1330,Z5429,Z1330,Z1330⟩,⟨Z2230,Z6520,Z2230,Z2230⟩,⟨Z3373,Z7721,Z3373,Z3373⟩⟩,⟨⟨Z567,(R Z4789 u20 20),Z567,Z567⟩,⟨(R u93 Z1486 93),(R Z5823 u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2397 45),Z6726,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4019 u103 103),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z5002,Z936,Z936⟩,⟨Z1762,Z6148,Z1762,Z1762⟩,⟨(R u120 Z2764 120),(R Z7030 u64 64),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4290 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1151,(R Z5292 u79 79),Z1151,Z1151⟩,⟨(R Z1999 u40 40),Z6394,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z7534,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4568,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1368,Z5501,Z1368,Z1368⟩,⟨(R u44 Z2251 44),Z6562,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3465,Z7783,Z3465,Z3465⟩⟩,⟨⟨(R u44 Z585 44),Z4820,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1502 29),Z5980,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),Z6813,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4082,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z988,(R (R Z5202 u20 20) u79 79),Z988,Z988⟩,⟨Z1821,Z6190,Z1821,Z1821⟩,⟨(R u120 Z2868 120),Z7122,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z285,(R Z4338 u103 103),Z285,Z285⟩,⟨(R Z1198 u88 88),(R (R Z5332 u20 20) u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2110 109),Z6438,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3205,(R Z7629 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R Z507 u78 78),Z4703,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1406,(R Z5561 u103 103),Z1406,Z1406⟩,⟨(R u109 Z2317 109),Z6654,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3531,(R Z7852 u64 64),Z3531,Z3531⟩⟩,⟨⟨(R u16 (R u14 Z686 14) 16),(R Z4851 u103 103),(R u16 (R u14 Z686 14) 16),(R u16 (R u14 Z686 14) 16)⟩,⟨(R u29 Z1554 29),Z6020,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2531 49),Z6876,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3811⟩⟩,⟨⟨⟨Z141,(R Z4203 u79 79),Z141,Z141⟩,⟨(R Z1041 u88 88),(R Z5229 u79 79),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z1857 104),Z6244,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u60 Z2959 60),(R Z7235 u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z322,Z4399,Z322,Z322⟩,⟨(R u93 Z1286 93),(R Z5375 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,(R Z6478 u88 88),Z2180,Z2180⟩,⟨Z3318,(R Z7673 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z537,(R Z4770 u79 79),Z537,Z537⟩,⟨Z1441,Z5675,Z1441,Z1441⟩,⟨(R u45 Z2335 45),(R Z6688 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3593⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z4896,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R Z1628 u64 64),Z6058,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u49 Z2587 49),Z6908,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3883,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u16 Z797 16),(R Z4927 u79 79),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1655 u80 80),Z6068,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2602 113),Z6949,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z165 u20 20),(R Z4212 u79 79),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u93 Z1077 93),(R Z5240 u79 79),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u45 Z1886 45),Z6256,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2989,Z7248,Z2989,Z2989⟩⟩,⟨⟨(R Z347 u79 79),Z4434,(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1304,(R Z5397 u20 20),Z1304,Z1304⟩,⟨(R Z2186 u108 108),(R Z6488 u88 88),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3328,(R Z7680 u88 88),Z3328,Z3328⟩⟩,⟨⟨Z548,(R Z4775 u79 79),Z548,Z548⟩,⟨Z1450,Z5712,Z1450,Z1450⟩,⟨(R u109 Z2356 109),(R Z6698 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z3995,Z35,Z35⟩,⟨Z922,Z4956,Z922,Z922⟩,⟨Z1735,Z6114,Z1735,Z1735⟩,⟨(R u120 Z2673 120),Z6987,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z185,(R Z4262 u20 20),Z185,Z185⟩,⟨Z1138,(R (R Z5269 u79 79) u103 103),Z1138,Z1138⟩,⟨(R u104 Z1962 104),Z6362,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R (R Z3046 u124 124) u127 127),(R Z7506 u88 88),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨(R u16 Z370 16),Z4516,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1349,Z5449,Z1349,Z1349⟩,⟨(R Z2237 u108 108),(R Z6532 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3413,Z7735,Z3413,Z3413⟩⟩,⟨⟨(R u44 Z574 44),(R Z4797 u20 20),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u93 Z1491 93),Z5954,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u104 Z2469 104),Z6738,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4043,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z960 u20 20),Z5024,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1789,Z6162,Z1789,Z1789⟩,⟨(R u120 Z2776 120),(R Z7083 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z244,Z4315,Z244,Z244⟩,⟨Z1160,(R Z5305 u79 79),Z1160,Z1160⟩,⟨(R u104 Z2069 104),Z6408,(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7573 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u14 Z472 14),Z4603,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1380,(R Z5524 u103 103),Z1380,Z1380⟩,⟨(R u60 (R u44 Z2258 44) 60),Z6580,(R u60 (R u44 Z2258 44) 60),(R u60 (R u44 Z2258 44) 60)⟩,⟨Z3493,Z7835,Z3493,Z3493⟩⟩,⟨⟨(R Z612 u80 80),Z4829,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1507 29),Z5990,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2517 113),(R Z6838 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4102,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1024,(R Z5212 u79 79),Z1024,Z1024⟩,⟨(R u44 Z1832 44),Z6200,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u120 Z2877 120),Z7160,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z296,Z4350,Z296,Z296⟩,⟨Z1209,(R Z5345 u20 20),Z1209,Z1209⟩,⟨Z2136,(R Z6448 u64 64),Z2136,Z2136⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7638 u88 88),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z512,Z4739,Z512,Z512⟩,⟨Z1411,Z5593,Z1411,Z1411⟩,⟨(R u109 Z2322 109),Z6664,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3546⟩,⟨⟨(R u16 (R u14 Z778 14) 16),Z4859,(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R u29 Z1565 29),Z6030,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2552 113),Z6887,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4931 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6084,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6958 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z173,(R (R Z4223 u79 79) u103 103),Z173,Z173⟩,⟨Z1096,(R (R Z5250 u79 79) u103 103),Z1096,Z1096⟩,⟨(R Z1920 u103 103),Z6272,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2994 u124 124),Z7285,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4450,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1315,(R Z5410 u20 20),Z1315,Z1315⟩,⟨(R u44 Z2197 44),Z6498,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3339,(R (R Z7686 u64 64) u88 88),Z3339,Z3339⟩⟩,⟨⟨(R Z560 u79 79),(R Z4779 u79 79),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨(R Z1462 u124 124),Z5738,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2361 109),(R Z6710 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4006,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z4968,Z927,Z927⟩,⟨Z1751,(R Z6124 u88 88),Z1751,Z1751⟩,⟨(R u113 Z2719 113),(R Z7000 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z189,(R Z4276 u20 20),Z189,Z189⟩,⟨(R Z1143 u88 88),(R Z5275 u79 79),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1975,Z6380,Z1975,Z1975⟩,⟨(R (R Z3050 u124 124) u127 127),(R Z7510 u88 88),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R u104 Z392 104),Z4531,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1355,Z5466,Z1355,Z1355⟩,⟨Z2241,Z6548,Z2241,Z2241⟩,⟨Z3452,Z7754,Z3452,Z3452⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4803,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u93 Z1495 93),Z5962,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2497 49),Z6744,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4062,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z972,Z5049,Z972,Z972⟩,⟨(R Z1812 u103 103),Z6170,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u63 Z2802 63),(R Z7109 u88 88),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨(R u14 Z261 14),Z4322,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1170,(R Z5317 u20 20),Z1170,Z1170⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6416,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3158,Z7588,Z3158,Z3158⟩⟩,⟨⟨Z488,Z4652,Z488,Z488⟩,⟨Z1388,Z5536,Z1388,Z1388⟩,⟨(R u44 Z2264 44),Z6588,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3500,(R Z7842 u64 64),Z3500,Z3500⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4836,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1527 93),Z6006,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R Z6847 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4190 u20 20) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1031,(R Z5220 u79 79),Z1031,Z1031⟩,⟨(R u104 Z1845 104),Z6216,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z7171 u64 64),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z300,Z4374,Z300,Z300⟩,⟨(R (R Z1224 u20 20) u56 56),(R (R Z5355 u20 20) u103 103),(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨(R u44 Z2150 44),(R Z6456 u88 88),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7646 u88 88),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨Z522,(R Z4743 u103 103),Z522,Z522⟩,⟨Z1416,(R Z5627 u103 103),Z1416,Z1416⟩,⟨(R u109 Z2326 109),(R Z6672 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3564⟩,⟨⟨(R u16 Z782 16),Z4866,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6040,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2556 113),Z6892,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3983 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4938 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6092,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2616 113),(R Z6970 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z177,(R Z4235 u79 79),Z177,Z177⟩,⟨Z1108,(R Z5258 u79 79),Z1108,Z1108⟩,⟨(R Z1945 u40 40),Z6282,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2999,(R Z7341 u88 88),Z2999,Z2999⟩⟩,⟨⟨(R u16 Z355 16),(R Z4482 u103 103),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1327,(R Z5423 u103 103),Z1327,Z1327⟩,⟨Z2209,Z6514,Z2209,Z2209⟩,⟨Z3357,Z7699,Z3357,Z3357⟩⟩,⟨⟨(R Z564 u79 79),(R Z4786 u20 20),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5781,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z6719 u88 88),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4012,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z932,Z4986,Z932,Z932⟩,⟨Z1759,Z6134,Z1759,Z1759⟩,⟨Z2754,(R Z7026 u64 64),Z2754,Z2754⟩⟩,⟨⟨Z193,(R (R Z4284 u20 20) u103 103),Z193,Z193⟩,⟨(R Z1147 u88 88),(R (R Z5286 u79 79) u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1995,Z6388,Z1995,Z1995⟩,⟨(R u60 Z3056 60),Z7522,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u1 Z420 1),Z4536,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1359,Z5476,Z1359,Z1359⟩,⟨(R u44 Z2247 44),Z6556,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3458,(R Z7762 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u16 Z582 16),Z4816,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u93 Z1499 93),Z5974,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2508 113),Z6774,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3688⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4070,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z984,(R (R Z5197 u20 20) u79 79),Z984,Z984⟩,⟨(R Z1817 u103 103),Z6184,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 Z2820 120),(R Z7116 u88 88),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z270,Z4332,Z270,Z270⟩,⟨(R Z1195 u88 88),(R Z5328 u20 20),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u104 (R Z2078 u103 103) 104),Z6432,(R u104 (R Z2078 u103 103) 104),(R u104 (R Z2078 u103 103) 104)⟩,⟨(R (R Z3182 u61 61) u64 64),(R Z7604 u64 64),(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨Z501,Z4675,Z501,Z501⟩,⟨Z1396,Z5546,Z1396,Z1396⟩,⟨(R u109 Z2313 109),Z6596,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3506,(R Z7848 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z4844,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u93 Z1533 93),Z6014,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2528 49),Z6869,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4198 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1038 u88 88),(R Z5225 u79 79),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z1851 104),Z6228,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2942,Z7212,Z2942,Z2942⟩⟩,⟨⟨Z314,Z4388,Z314,Z314⟩,⟨(R u29 Z1255 29),(R Z5366 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,(R Z6472 u88 88),Z2170,Z2170⟩,⟨(R u120 Z3310 120),(R Z7654 u88 88),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨Z531,Z4749,Z531,Z531⟩,⟨(R u60 Z1426 60),Z5658,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2332 45),Z6680,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3575⟩,⟨⟨(R u16 Z786 16),Z4884,(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R (R Z1604 u79 79) u127 127),Z6052,(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u49 Z2576 49),Z6899,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3990,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z906 u20 20),(R Z4947 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1712,(R Z6100 u64 64),Z1712,Z1712⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6976 u88 88),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z181,(R Z4254 u20 20),Z181,Z181⟩,⟨Z1116,(R Z5262 u79 79),Z1116,Z1116⟩,⟨Z1949,(R Z6354 u88 88),Z1949,Z1949⟩,⟨(R u60 Z3009 60),(R Z7489 u88 88),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨(R u16 Z361 16),Z4494,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1333,Z5433,Z1333,Z1333⟩,⟨Z2231,Z6522,Z2231,Z2231⟩,⟨Z3375,Z7724,Z3375,Z3375⟩⟩,⟨⟨(R u44 Z569 44),(R Z4790 u20 20),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R u93 Z1487 93),(R Z5830 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),Z6728,(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z953,Z5007,Z953,Z953⟩,⟨Z1763,Z6150,Z1763,Z1763⟩,⟨(R u120 Z2771 120),(R Z7033 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4294 u20 20),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1154,(R Z5293 u79 79),Z1154,Z1154⟩,⟨(R Z2001 u40 40),(R Z6398 u64 64),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z7538 u64 64),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z455,Z4571,Z455,Z455⟩,⟨Z1369,(R Z5513 u103 103),Z1369,Z1369⟩,⟨(R u60 (R u44 Z2252 44) 60),Z6564,(R u60 (R u44 Z2252 44) 60),(R u60 (R u44 Z2252 44) 60)⟩,⟨Z3471,(R Z7786 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z593,Z4824,Z593,Z593⟩,⟨(R u29 (R u14 Z1503 14) 29),(R Z5982 u88 88),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2512 113),(R Z6819 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4084,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1017,(R (R Z5203 u20 20) u79 79),Z1017,Z1017⟩,⟨Z1822,Z6192,Z1822,Z1822⟩,⟨(R u120 (R u104 Z2869 104) 120),Z7125,(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩⟩,⟨⟨Z286,(R Z4340 u103 103),Z286,Z286⟩,⟨(R Z1199 u88 88),(R Z5333 u20 20),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2115 109),Z6440,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3206,Z7630,Z3206,Z3206⟩⟩,⟨⟨(R Z508 u78 78),(R Z4734 u79 79),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1407,(R Z5564 u103 103),Z1407,Z1407⟩,⟨(R u109 Z2318 109),Z6656,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3536⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4852,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1555 29),Z6022,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2532 49),(R Z6877 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3813⟩⟩,⟨⟨⟨Z159,(R Z4206 u79 79),Z159,Z159⟩,⟨Z1042,(R Z5230 u79 79),Z1042,Z1042⟩,⟨Z1860,(R Z6246 u88 88),Z1860,Z1860⟩,⟨(R u60 Z2962 60),(R (R Z7237 u64 64) u88 88),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z323,Z4402,Z323,Z323⟩,⟨(R u93 Z1287 93),(R Z5376 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,(R Z6480 u88 88),Z2182,Z2182⟩,⟨Z3319,(R Z7675 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z541,(R Z4771 u79 79),Z541,Z541⟩,⟨Z1442,(R Z5682 u103 103),Z1442,Z1442⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6690,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3594⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (R Z4921 u20 20) u79 79),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z1639,Z6060,Z1639,Z1639⟩,⟨(R u49 Z2588 49),Z6912,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30235 ok30235)
