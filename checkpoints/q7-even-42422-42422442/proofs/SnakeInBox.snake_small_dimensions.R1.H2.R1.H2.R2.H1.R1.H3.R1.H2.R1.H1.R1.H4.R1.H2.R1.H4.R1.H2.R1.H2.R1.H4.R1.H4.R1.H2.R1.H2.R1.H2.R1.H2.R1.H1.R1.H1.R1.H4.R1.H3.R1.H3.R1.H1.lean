import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s37250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16175177961) (lf 1153035867104346182) (lf 57349)) (node (lf 7896026205551489900690) (lf 1008895937198424092) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 65425170161703) (lf 1130481580922486792) (lf 65425170161703) (lf 65425170161703)) (node (lf 942163) (lf 107762072190996) (lf 942163) (lf 942163))) (node (node (lf 1122313) (lf 17248944352) (lf 1122313) (lf 1122313)) (node (lf 999903581552459918) (lf 85771570872336) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 2056371) (lf 1130531060825522212) (lf 2056371) (lf 2056371)) (node (lf 123709622509721) (lf 8707908120375079010326) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 95117487743109) (lf 3457325) (lf 95117487743109) (lf 95117487743109)) (node (lf 128105521160359) (lf 123155503644696) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535120453641) (lf 1098968478158979080) (lf 44535120453641) (lf 44535120453641)) (node (lf 827427) (lf 135254426697816) (lf 827427) (lf 827427))) (node (node (lf 3422740499) (lf 3244397) (lf 3422740499) (lf 3422740499)) (node (lf 11745468585) (lf 131952670539816) (lf 11745468585) (lf 11745468585)) (node (lf 130306960662733) (lf 16375709708) (lf 130306960662733) (lf 130306960662733)) (node (lf 132506789159081) (lf 1098986072358551590) (lf 132506789159081) (lf 132506789159081)))) (node (node (node (lf 1597579) (lf 16577880243) (lf 9076770976141740277840) (lf 1597579)) (node (lf 10330573028832560988168) (lf 11544059948) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015642742935) (lf 1130534357481406472) (lf 105015642742935) (lf 105015642742935)) (node (lf 65426915254295) (lf 7231952420594004721684) (lf 65426915254295) (lf 65426915254295))) (node (node (lf 110510650499207) (lf 3383707) (lf 110510650499207) (lf 110510650499207)) (node (lf 88255274414894044026257412) (lf 98965710602256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228309039) (lf 1130533261996294212) (lf 4228309039) (lf 4228309039)) (node (lf 2056413) (lf 17181212708) (lf 2056413) (lf 2056413))) (node (node (lf 17043571204107) (lf 3522875) (lf 17043571204107) (lf 17043571204107)) (node (lf 7181017131) (lf 6715389547731715719196) (lf 7181017131) (lf 7181017131)) (node (lf 128106595147973) (lf 7674728314962298044424) (lf 128106595147973) (lf 128106595147973)) (node (lf 1990819) (lf 6789149506826970382372) (lf 1990819) (lf 1990819))) (node (node (lf 29139004465157) (lf 3449251) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 123156845821996) (lf 3691421747) (lf 3691421747)) (node (lf 16040681671) (lf 7674674273965792755724) (lf 16040681671) (lf 16040681671)) (node (lf 7584194605) (lf 7969930289725995352120) (lf 7584194605) (lf 7584194605)))) (node (node (node (lf 10000343173) (lf 135805189939383) (lf 140753864687704) (lf 10000343173)) (node (lf 972878684850667656) (lf 13423370312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 3825639465) (lf 12348489755) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 8707836061681529323540) (lf 135804116164807) (lf 135804116164807))) (node (node (lf 7379454313395251101828) (lf 3195157) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 88859811120682653817520134) (lf 85772107743256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 6789032397843495747592) (lf 1663171) (lf 1663171)) (node (lf 6510338135) (lf 130854232637496) (lf 6510338135) (lf 6510338135))) (node (node (lf 96217938927759) (lf 3457357) (lf 96217938927759) (lf 96217938927759)) (node (lf 11068532865973856059404) (lf 131951865233436) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128107132035209) (lf 8707800026287440527368) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 9076626836764408348708) (lf 16443547845) (lf 16443547845))) (node (node (lf 810733705035423876) (lf 3473791) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11363464596172608782356) (lf 8264961099116549947444) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 62127843418129) (lf 8707836057283482812428) (lf 62127843418129) (lf 62127843418129)) (node (lf 1067481769849749676) (lf 1153052358839484472) (lf 1067481769849749676) (lf 1067481769849749676)))) (node (node (node (lf 2617368583) (lf 2056435) (lf 2617368583) (lf 2617368583)) (node (lf 121506572181645) (lf 1080973874818842696) (lf 121506572181645) (lf 121506572181645)) (node (lf 499739) (lf 2056436) (lf 499739) (lf 499739)) (node (lf 53332287348809) (lf 135249997512726) (lf 53332287348809) (lf 53332287348809))) (node (node (lf 42332338626565) (lf 3473695) (lf 42332338626565) (lf 42332338626565)) (node (lf 57728185999399) (lf 94568200896536) (lf 57728185999399) (lf 57728185999399)) (node (lf 12027736542807803314182) (lf 91268592222216) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 193520556769360) (lf 129755660517446) (lf 193520556769360) (lf 193520556769360))) (node (node (lf 1224988445433233416) (lf 3318163) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11142328850567594852390) (lf 7896107270340352737310) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 59928820162629) (lf 6051198665889813790732) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577847527) (lf 8781623046772594769956) (lf 16577847527) (lf 16577847527))) (node (node (lf 118207768879251) (lf 900803493190197272) (lf 118207768879251) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 117661166649416) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16175079633) (lf 6125057700878335901710) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913489) (lf 8560262135479863541828) (lf 62129856913489) (lf 62129856913489))))) (node (node (node (node (lf 77978150488493595035746308) (lf 141303419314385) (lf 1153040265150922822) (lf 77978150488493595035746308)) (node (lf 1253401) (lf 10940039198) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 738675560167014408) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16309182611) (lf 127553281785876) (lf 16309182611) (lf 16309182611))) (node (node (lf 40133852209159) (lf 3195139) (lf 40133852209159) (lf 40133852209159)) (node (lf 417827) (lf 7526983229984559317008) (lf 417827) (lf 417827)) (node (lf 1548349) (lf 1130538757407031332) (lf 1548349) (lf 1548349)) (node (lf 123159866687640) (lf 140753864146966) (lf 123159866687640) (lf 123159866687640))) (node (node (lf 112711552868493) (lf 3408175) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637749925) (lf 8855337958876459368472) (lf 15637749925) (lf 15637749925)) (node (lf 48933703852101) (lf 7969741112153366380552) (lf 48933703852101) (lf 48933703852101)) (node (lf 1925349) (lf 135255500439656) (lf 1925349) (lf 1925349))) (node (node (lf 14161191059) (lf 3244399) (lf 14161191059) (lf 14161191059)) (node (lf 16174669993) (lf 8855337967672552390696) (lf 16174669993) (lf 16174669993)) (node (lf 130306960629901) (lf 6789140486433576091660) (lf 130306960629901) (lf 130306960629901)) (node (lf 1049465172316979368) (lf 1153049059096592422) (lf 1049465172316979368) (lf 1049465172316979368)))) (node (node (node (lf 1089541) (lf 16443654324) (lf 9076843033735778336848) (lf 1089541)) (node (lf 119307280507029) (lf 11677491246) (lf 119307280507029) (lf 119307280507029)) (node (lf 9076653869361651925142) (lf 9395462156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103366625961301253300994070) (lf 7305793440084505690132) (lf 103366625961301253300994070) (lf 103366625961301253300994070))) (node (node (lf 84122371432581) (lf 3326217) (lf 84122371432581) (lf 84122371432581)) (node (lf 99517413499013) (lf 8264961079325340647440) (lf 99517413499013) (lf 99517413499013)) (node (lf 516143) (lf 140750777180230) (lf 516143) (lf 516143)) (node (lf 2056415) (lf 118758396592166) (lf 2056415) (lf 2056415))) (node (node (lf 25840603766799) (lf 3195205) (lf 25840603766799) (lf 25840603766799)) (node (lf 15772000427) (lf 98966515908636) (lf 15772000427) (lf 15772000427)) (node (lf 114912455614601) (lf 1098986070345285640) (lf 114912455614601) (lf 114912455614601)) (node (lf 7047258181) (lf 8560036937906308562980) (lf 7047258181) (lf 7047258181))) (node (node (lf 86321931657363) (lf 3219847) (lf 86321931657363) (lf 86321931657363)) (node (lf 12282405043) (lf 98967723868206) (lf 12282405043) (lf 12282405043)) (node (lf 1071978771065159878) (lf 1098979473543856140) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 7315497005) (lf 9076734934150581715000) (lf 7315497005) (lf 7315497005)))) (node (node (node (lf 11074117765) (lf 1112522164304265398) (lf 1153052362060709992) (lf 11074117765)) (node (lf 221203) (lf 14362632278) (lf 221203) (lf 221203)) (node (lf 101717107974297) (lf 13288824902) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804116066455) (lf 1099005862360186900) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1138699) (lf 3375385) (lf 1138699) (lf 1138699)) (node (lf 127005875314855) (lf 6198817661073102192664) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681079912863791333380) (lf 81372987424776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6376054815) (lf 108864805060676) (lf 6376054815) (lf 6376054815))) (node (node (lf 10671480971) (lf 3244369) (lf 10671480971) (lf 10671480971)) (node (lf 15906218155) (lf 94568603549726) (lf 15906218155) (lf 15906218155)) (node (lf 8560226109437932765320) (lf 8560262102494514708488) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 8560172045895129923620) (lf 7047274567) (lf 7047274567))) (node (node (lf 17044108140551) (lf 702640711203520528) (lf 17044108140551) (lf 17044108140551)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192721) (lf 91268994875406) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856897071) (lf 7674737355146901635140) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 4765048839) (lf 3113020) (lf 4765048839) (lf 4765048839)) (node (lf 990895282651873420) (lf 6198790635077291409424) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11584834534455200006170) (lf 2097179) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 5973401625) (lf 7231862349700968775702) (lf 5973401625) (lf 5973401625))) (node (node (lf 42333143932933) (lf 3195173) (lf 42333143932933) (lf 42333143932933)) (node (lf 57727112224777) (lf 8264925054926368129048) (lf 57727112224777) (lf 57727112224777)) (node (lf 15503794375) (lf 114358336749576) (lf 15503794375) (lf 15503794375)) (node (lf 123709890961617) (lf 17181491270) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 79724190736521) (lf 3490145) (lf 79724190736521) (lf 79724190736521)) (node (lf 11745452175) (lf 8855211866882985787432) (lf 11745452175) (lf 11745452175)) (node (lf 12249124497688531386436) (lf 6051207673089068548108) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16577781927) (lf 1099005863433928740) (lf 16577781927) (lf 16577781927))) (node (node (lf 100615582834823) (lf 1008913529116033048) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857884217955877012) (lf 123158993305676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 132505178579145) (lf 7969732108252646506510) (lf 132505178579145) (lf 132505178579145)) (node (lf 1657386792662138960) (lf 1099005865581412420) (lf 1657386792662138960) (lf 1657386792662138960))))) (node (node (node (node (lf 1335429) (lf 9445818464107210014928) (lf 1153049061244076102) (lf 1335429)) (node (lf 31337759301641) (lf 918841536971112478) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015777091735) (lf 828747552714588168) (lf 105015777091735) (lf 105015777091735)) (node (lf 1531272257321074708) (lf 135249863294996) (lf 1531272257321074708) (lf 1531272257321074708))) (node (node (lf 40134926082057) (lf 3293443) (lf 40134926082057) (lf 40134926082057)) (node (lf 1466531) (lf 6715371526736136437776) (lf 1466531) (lf 1466531)) (node (lf 4094009373) (lf 1130534359494672422) (lf 4094009373) (lf 4094009373)) (node (lf 778323) (lf 108862657576996) (lf 778323) (lf 778323))) (node (node (lf 112711552966797) (lf 3408183) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416524425) (lf 6346391615862070296604) (lf 12416524425) (lf 12416524425)) (node (lf 48933166948361) (lf 7231952413996934955016) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925351) (lf 135255768875116) (lf 1925351) (lf 1925351))) (node (node (lf 7748434236364146507923) (lf 3408241) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174653585) (lf 8855446054063609479208) (lf 16174653585) (lf 16174653585)) (node (lf 8707854109071898132620) (lf 8560027917512914272268) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449976939) (lf 1153056755678101542) (lf 7449976939) (lf 7449976939)))) (node (node (node (lf 4630585349) (lf 2023543) (lf 1153052360450097232) (lf 4630585349)) (node (lf 101715094446217) (lf 918833290969448500) (lf 101715094446217) (lf 101715094446217)) (node (lf 1515577) (lf 16845537300) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 7674737328758622568468) (lf 119311441748167) (lf 119311441748167))) (node (node (lf 110511187370117) (lf 3293453) (lf 110511187370117) (lf 110511187370117)) (node (lf 8412490009117514285188) (lf 123154966773776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819226783) (lf 1130538760359821392) (lf 12819226783) (lf 12819226783)) (node (lf 1728667) (lf 135251071254566) (lf 1728667) (lf 1728667))) (node (node (lf 9961448974183116652550) (lf 3162439) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1417261) (lf 8264952078723155656732) (lf 1417261) (lf 1417261)) (node (lf 119311039013061) (lf 7969885227341442498568) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778560549) (lf 1153012775078117412) (lf 6778560549) (lf 6778560549))) (node (node (lf 99516339658901) (lf 3441021) (lf 99516339658901) (lf 99516339658901)) (node (lf 16308920467) (lf 112161863598126) (lf 16308920467) (lf 16308920467)) (node (lf 1071978771065127054) (lf 8560172032700990390284) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 132507057823949) (lf 8781623057767711047736) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 13221798021) (lf 7986815033) (lf 140753864851564) (lf 13221798021)) (node (lf 1269907) (lf 15033172035) (lf 1269907) (lf 1269907)) (node (lf 101717040857256) (lf 14496784472) (lf 101717040857256) (lf 101717040857256)) (node (lf 9076770979996205891734) (lf 91269531746326) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 13624254603) (lf 3391773) (lf 13624254603) (lf 13624254603)) (node (lf 8486285992611741450374) (lf 86871619387416) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878649893058) (lf 7674512142180183867400) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101321375) (lf 129755526299716) (lf 15101321375) (lf 15101321375))) (node (node (lf 11745222791) (lf 3539285) (lf 11745222791) (lf 11745222791)) (node (lf 12684992653) (lf 98966650126366) (lf 12684992653) (lf 12684992653)) (node (lf 1679563) (lf 1099005861554880520) (lf 1679563) (lf 1679563)) (node (lf 7449927719) (lf 7969885242734605287460) (lf 7449927719) (lf 7449927719))) (node (node (lf 30238650327059) (lf 1008913528579162128) (lf 30238650327059) (lf 30238650327059)) (node (lf 103916265447573) (lf 117659958689846) (lf 103916265447573) (lf 103916265447573)) (node (lf 12396716473473078722576) (lf 114358739402766) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 13503521126143666995246) (lf 1098987173883461700) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 13355786375) (lf 210014640652350) (lf 13355786375) (lf 13355786375)) (node (lf 10551960965571011592206) (lf 7379382255796850196496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1548443) (lf 1130494776941264932) (lf 1548443) (lf 1548443)) (node (lf 729161) (lf 8781388851895389683734) (lf 729161) (lf 729161))) (node (node (lf 81000834017446539126980612) (lf 3162407) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11342766245) (lf 8264952076524132401176) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 130851011411976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445746397716005191888) (lf 130855843250256) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 14026940559) (lf 3195235) (lf 14026940559) (lf 14026940559)) (node (lf 16040452263) (lf 7896017203845363302440) (lf 16040452263) (lf 16040452263)) (node (lf 12249124497688531337228) (lf 101164465455116) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7047274537) (lf 1153051257985663012) (lf 7047274537) (lf 7047274537))) (node (node (lf 118208171532435) (lf 783715955829489692) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772796951) (lf 131956428636256) (lf 31339772796951) (lf 31339772796951)) (node (lf 132505178579089) (lf 1098986070747938830) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507192107217) (lf 1153051260133146692) (lf 132507192107217) (lf 132507192107217))))) (node (node (node (node (lf 1335431) (lf 16577896691) (lf 1153056757825585222) (lf 1335431)) (node (lf 48929945329673) (lf 900812295390167080) (lf 48929945329673) (lf 48929945329673)) (node (lf 135802102669463) (lf 1130517864806744072) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587207) (lf 7231862348601457147924) (lf 48934106587207) (lf 48934106587207))) (node (node (lf 79791760605869319544422404) (lf 3449251) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 88253503491431971867082756) (lf 7895963147455695224848) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12685058205) (lf 138005085356088) (lf 12685058205) (lf 12685058205)) (node (lf 1558297153620230170) (lf 129753378816036) (lf 1558297153620230170) (lf 1558297153620230170))) (node (node (lf 7527046286980976582794) (lf 3391803) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 8560118005452542083208) (lf 6346436651858344083484) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 57729796874249) (lf 8707691939896383438856) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990891) (lf 17181818990) (lf 1990891) (lf 1990891))) (node (node (lf 29139004497941) (lf 3252619) (lf 29139004497941) (lf 29139004497941)) (node (lf 1080959579624636560) (lf 7527091331768779194412) (lf 1080959579624636560) (lf 1080959579624636560)) (node (lf 16040730823) (lf 1153011673955860492) (lf 16040730823) (lf 16040730823)) (node (lf 9224444023324234301610) (lf 9076680890955053170744) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 2483200005) (lf 974903) (lf 1153049062452035672) (lf 2483200005)) (node (lf 828746454143238280) (lf 12214362166) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339772715033) (lf 738672804676984854) (lf 31339772715033) (lf 31339772715033)) (node (lf 122610110881943) (lf 8560226080294565445652) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 110512261177481) (lf 3408145) (lf 110512261177481) (lf 110512261177481)) (node (lf 30239724216359) (lf 8265042144118633463824) (lf 30239724216359) (lf 30239724216359)) (node (lf 614467) (lf 140754334629998) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 114361557975096) (lf 15101305037) (lf 15101305037))) (node (node (lf 96216999387275) (lf 3293511) (lf 96216999387275) (lf 96216999387275)) (node (lf 59926403915789) (lf 109961632350236) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502109321) (lf 9076689871766028861448) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 8560118002699601379364) (lf 15638241445) (lf 15638241445))) (node (node (lf 702645114753925252) (lf 3359103) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 29140480991253) (lf 7527172397661583638574) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418185) (lf 7969930265536739541004) (lf 62127843418185) (lf 62127843418185)) (node (lf 1080994218402152652) (lf 9076843020541638803512) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 1543577607) (lf 206716105719864) (lf 1543577607) (lf 1543577607)) (node (lf 1279038238836817932) (lf 963880277192015939) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 101716906541208) (lf 15838961772) (lf 101716906541208) (lf 101716906541208)) (node (lf 6510288983) (lf 118757322850326) (lf 6510288983) (lf 6510288983))) (node (node (lf 1155085) (lf 3522845) (lf 1155085) (lf 1155085)) (node (lf 31338833174565) (lf 6641584554839210524696) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026932878448541828) (lf 6124994647185017716744) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1843297) (lf 17181474884) (lf 1843297) (lf 1843297))) (node (node (lf 9346855575561) (lf 3490135) (lf 9346855575561) (lf 9346855575561)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1153051256106614792) (lf 1679437) (lf 1679437)) (node (lf 16040927463) (lf 1098987171735978020) (lf 16040927463) (lf 16040927463))) (node (node (lf 84023517546404981246148614) (lf 810731499300347928) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 134702591025301) (lf 8265042165009354391606) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027432081) (lf 130851414065166) (lf 14027432081) (lf 14027432081)) (node (lf 1080995317913796782) (lf 8707800059272789360708) (lf 1080995317913796782) (lf 1080995317913796782)))) (node (node (node (lf 11208417415) (lf 17248944352) (lf 11208417415) (lf 11208417415)) (node (lf 105014031999119) (lf 5829873768000938803216) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564827) (lf 1130512369127571492) (lf 1564827) (lf 1564827)) (node (lf 53332287234073) (lf 1153030366324899862) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 95118293049483) (lf 3309863) (lf 95118293049483) (lf 95118293049483)) (node (lf 12416524455) (lf 8264961083723387158552) (lf 12416524455) (lf 12416524455)) (node (lf 57729259987013) (lf 6125057697579801018376) (lf 57729259987013) (lf 57729259987013)) (node (lf 1153045214564909264) (lf 127557845188696) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 14026940553) (lf 3211625) (lf 14026940553) (lf 14026940553)) (node (lf 131403384971431) (lf 109962437656616) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 118756651761676) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047028777) (lf 7969822193439333613606) (lf 7047028777) (lf 7047028777))) (node (node (lf 118209782210711) (lf 900827138327379996) (lf 118209782210711) (lf 118209782210711)) (node (lf 65424767508503) (lf 8855446071655795523656) (lf 65424767508503) (lf 65424767508503)) (node (lf 132506252353681) (lf 7674521155976508391444) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194345) (lf 8560226107782356140102) (lf 16175194345) (lf 16175194345)))))) (node (node (node (node (node (lf 90117) (lf 141303419347153) (lf 8560262136579375169606) (lf 90117)) (node (lf 7896026202252887867526) (lf 1080953531236483100) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424633159703) (lf 1130485978969063432) (lf 65424633159703) (lf 65424633159703)) (node (lf 679955) (lf 108861583835156) (lf 679955) (lf 679955))) (node (node (lf 13745036271623) (lf 17248944352) (lf 13745036271623) (lf 13745036271623)) (node (lf 8191210140077751713934) (lf 6198817656675055681552) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 2056363) (lf 1130533259848810532) (lf 2056363) (lf 2056363)) (node (lf 119311441666201) (lf 1153049058022850582) (lf 119311441666201) (lf 119311441666201))) (node (node (lf 112709673787525) (lf 3506477) (lf 112709673787525) (lf 112709673787525)) (node (lf 128104447402121) (lf 131951596797976) (lf 128104447402121) (lf 128104447402121)) (node (lf 57730333745223) (lf 1153011673687425032) (lf 57730333745223) (lf 57730333745223)) (node (lf 843843) (lf 17181638744) (lf 843843) (lf 843843))) (node (node (lf 82814444134824463330082835) (lf 3309933) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11745468561) (lf 7527172394363048755240) (lf 11745468561) (lf 11745468561)) (node (lf 130306960629957) (lf 135249326424076) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080992019110461640) (lf 1153035864956862502) (lf 1080992019110461640) (lf 1080992019110461640)))) (node (node (node (lf 1335443) (lf 9224480056519836713138) (lf 1153040265822011472) (lf 1335443)) (node (lf 10330573028832560971784) (lf 11543273516) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 135801968320663) (lf 138005084962824) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232641372183) (lf 7305739396888977145876) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 92919001325703) (lf 3178761) (lf 92919001325703) (lf 92919001325703)) (node (lf 99517413531813) (lf 100065222246416) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228309023) (lf 1130538759554515012) (lf 4228309023) (lf 4228309023)) (node (lf 1810587) (lf 101166210285606) (lf 1810587) (lf 1810587))) (node (node (lf 25839664226315) (lf 3350935) (lf 25839664226315) (lf 25839664226315)) (node (lf 7181033515) (lf 94568469331996) (lf 7181033515) (lf 7181033515)) (node (lf 110514274869385) (lf 7969876220142187741192) (lf 110514274869385) (lf 110514274869385)) (node (lf 8929278100447367282850) (lf 7231871364596804927524) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1946329093) (lf 3473785) (lf 1946329093) (lf 1946329093)) (node (lf 3557187603) (lf 131952938975276) (lf 3557187603) (lf 3557187603)) (node (lf 13624729743) (lf 7969822179145682452492) (lf 13624729743) (lf 13624729743)) (node (lf 62129722466349) (lf 8560226100085774745656) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 11074084997) (lf 135805928259798) (lf 1153056759033544792) (lf 11074084997)) (node (lf 972878684850651272) (lf 13691543628) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 3825639449) (lf 16845832248) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 1098997066267033620) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 7379454317793297612932) (lf 3162391) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 88859811120685952352403462) (lf 7379400274593406222360) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 7305541231908302716936) (lf 1728707) (lf 1728707)) (node (lf 794719) (lf 16376070200) (lf 794719) (lf 794719))) (node (node (lf 10671497359) (lf 3490125) (lf 10671497359) (lf 10671497359)) (node (lf 11068532865973856010252) (lf 92369580261406) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 128107668906121) (lf 1098992667415150600) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 1153022670682914852) (lf 16443547813) (lf 16443547813))) (node (node (lf 1237015) (lf 3506559) (lf 1237015) (lf 1237015)) (node (lf 11363464596172608667668) (lf 109963242962996) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 62128917192777) (lf 81373390077966) (lf 62128917192777) (lf 62128917192777)) (node (lf 1080994217999302828) (lf 1108019661100728376) (lf 1080994217999302828) (lf 1080994217999302828)))) (node (node (node (lf 4764852231) (lf 2056427) (lf 4764852231) (lf 4764852231)) (node (lf 846763051944411276) (lf 963882483530252364) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 516147) (lf 16509747227) (lf 516147) (lf 516147)) (node (lf 6510288983) (lf 17181098006) (lf 6510288983) (lf 6510288983))) (node (node (lf 24740957921293) (lf 3490079) (lf 24740957921293) (lf 24740957921293)) (node (lf 57727112241161) (lf 7895981166252251250712) (lf 57727112241161) (lf 57727112241161)) (node (lf 98531217821732469624815622) (lf 101164197019656) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123710025179345) (lf 130855172161606) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1225023080250851340) (lf 3375457) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 11142328850567594852366) (lf 8265042151815214858270) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535388872717) (lf 6124985642184786214924) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911047) (lf 1098997067340775460) (lf 16040911047) (lf 16040911047))) (node (node (lf 87421443301511) (lf 900827138058944536) (lf 87421443301511) (lf 87421443301511)) (node (lf 9002857885867424759972) (lf 123158724870216) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15101206673) (lf 6789140487533087719438) (lf 15101206673) (lf 15101206673)) (node (lf 62129722695761) (lf 8707836088069808390212) (lf 62129722695761) (lf 62129722695761))))) (node (node (node (node (lf 1106053) (lf 17248952553) (lf 8707908146763358076998) (lf 1106053)) (node (lf 13745439023113) (lf 10603749406) (lf 13745439023113) (lf 13745439023113)) (node (lf 101717107957927) (lf 1130493675550572552) (lf 101717107957927) (lf 101717107957927)) (node (lf 1089988771729391762) (lf 129752305074196) (lf 1089988771729391762) (lf 1089988771729391762))) (node (node (lf 22541666230281) (lf 3219847) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351843) (lf 8264852992934283558928) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 1130504672680280102) (lf 4094074925) (lf 4094074925)) (node (lf 119311374549144) (lf 91270471270436) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 95118293049477) (lf 3457327) (lf 95118293049477) (lf 95118293049477)) (node (lf 101716168319113) (lf 7896125281440327368728) (lf 101716168319113) (lf 101716168319113)) (node (lf 57729796874309) (lf 8560036922513145774088) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990885) (lf 17181769832) (lf 1990885) (lf 1990885))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 16174669969) (lf 7896125290236420390952) (lf 16174669969) (lf 16174669969)) (node (lf 8707854109071898132676) (lf 7231862344203410636812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110232232) (lf 1153051258119880742) (lf 1080992019110232232) (lf 1080992019110232232)))) (node (node (node (lf 872488965) (lf 134706416615604) (lf 1153049061915164752) (lf 872488965)) (node (lf 101715094462601) (lf 918829992434565166) (lf 101715094462601) (lf 101715094462601)) (node (lf 9076626847213796245654) (lf 10403037198) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215151126) (lf 7674728321559367811092) (lf 103367511432038939215151126) (lf 103367511432038939215151126))) (node (node (lf 92918464454789) (lf 3457291) (lf 92918464454789) (lf 92918464454789)) (node (lf 125906229502117) (lf 109960827043856) (lf 125906229502117) (lf 125906229502117)) (node (lf 516127) (lf 1130531063778312272) (lf 516127) (lf 516127)) (node (lf 1826971) (lf 127554489745446) (lf 1826971) (lf 1826971))) (node (node (lf 25840603750411) (lf 3227973) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745452171) (lf 7379508363183486566428) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906183) (lf 9076680864566774104072) (lf 128107668906183) (lf 128107668906183)) (node (lf 7047258149) (lf 8781397866791225835556) (lf 7047258149) (lf 7047258149))) (node (node (lf 99516071190675) (lf 3375485) (lf 99516071190675) (lf 99516071190675)) (node (lf 12148170899) (lf 8264952088618760306734) (lf 12148170899) (lf 12148170899)) (node (lf 999913480043151502) (lf 1153022669072302092) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 110016382146554406048989228) (lf 1153035866164822072) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 13221601413) (lf 135805122822326) (lf 1108019664321953896) (lf 13221601413)) (node (lf 221195) (lf 14362001475) (lf 221195) (lf 221195)) (node (lf 101717107875993) (lf 16845946950) (lf 101717107875993) (lf 101717107875993)) (node (lf 9076798002144061571270) (lf 1153049057888632852) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 1006739467) (lf 3408153) (lf 1006739467) (lf 1006739467)) (node (lf 100617059360903) (lf 6346391613663047041048) (lf 100617059360903) (lf 100617059360903)) (node (lf 125907840344261) (lf 6789068426640514777096) (lf 125907840344261) (lf 125907840344261)) (node (lf 778271) (lf 114362363281476) (lf 778271) (lf 778271))) (node (node (lf 11745222795) (lf 3375445) (lf 11745222795) (lf 11745222795)) (node (lf 12684992677) (lf 7527046288075924013086) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769480) (lf 8707836055084459556872) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047274535) (lf 8707745998485074772004) (lf 7047274535) (lf 7047274535))) (node (node (lf 30238650343447) (lf 878287698908119056) (lf 30238650343447) (lf 30238650343447)) (node (lf 134702322573477) (lf 131953475846196) (lf 134702322573477) (lf 134702322573477)) (node (lf 12396716473473078755400) (lf 101164599672846) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 7584210991) (lf 7969885260326791331908) (lf 7584210991) (lf 7584210991)))) (node (node (node (lf 9597689991) (lf 25502253116) (lf 9597689991) (lf 9597689991)) (node (lf 8117414155484147122316) (lf 6346364587667236257808) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564861) (lf 2097307) (lf 1564861) (lf 1564861)) (node (lf 6510288969) (lf 7305649325995941199894) (lf 6510288969) (lf 6510288969))) (node (node (lf 42334217674757) (lf 3227941) (lf 42334217674757) (lf 42334217674757)) (node (lf 57728185999369) (lf 98966247473176) (lf 57728185999369) (lf 57728185999369)) (node (lf 13490512007) (lf 118756383326216) (lf 13490512007) (lf 13490512007)) (node (lf 141302345474265) (lf 118761215164496) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 9731956877) (lf 3514795) (lf 9731956877) (lf 9731956877)) (node (lf 16040452267) (lf 6715425583125804515368) (lf 16040452267) (lf 16040452267)) (node (lf 12248998395249496195084) (lf 7674521151578461880332) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 15503777959) (lf 9076843009546522525732) (lf 15503777959) (lf 15503777959))) (node (node (lf 118207768879239) (lf 1080953530968047640) (lf 118207768879239) (lf 118207768879239)) (node (lf 9002857885867424645268) (lf 131955086458956) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 114912724066449) (lf 8560027918612425900046) (lf 114912724066449) (lf 114912724066449)) (node (lf 1657386792527921232) (lf 9076843027138708570180) (lf 1657386792527921232) (lf 1657386792527921232))))) (node (node (node (node (lf 1597573) (lf 1990771) (lf 1153051260267364422) (lf 1597573)) (node (lf 48929945346057) (lf 774711505823563816) (lf 48929945346057) (lf 48929945346057)) (node (lf 135802505339063) (lf 1130504670667014152) (lf 135802505339063) (lf 135802505339063)) (node (lf 186922882973716) (lf 17181081620) (lf 186922882973716) (lf 186922882973716))) (node (node (lf 79790579942186610048679940) (lf 3326211) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 29140078370853) (lf 92368640737296) (lf 29140078370853) (lf 29140078370853)) (node (lf 499757) (lf 1130511270958104632) (lf 499757) (lf 499757)) (node (lf 778315) (lf 114360215797796) (lf 778315) (lf 778315))) (node (node (lf 6346382602072256233604) (lf 3424567) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15637881001) (lf 6641539521041959993372) (lf 15637881001) (lf 15637881001)) (node (lf 57729259970569) (lf 7674674271766769500168) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990887) (lf 17181802604) (lf 1990887) (lf 1990887))) (node (node (lf 1220629) (lf 3457393) (lf 1220629) (lf 1220629)) (node (lf 16174620817) (lf 95669054717996) (lf 16174620817) (lf 16174620817)) (node (lf 8707854109071898083468) (lf 8707601870102859120652) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960491) (lf 7674728341350577111096) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 1409392645) (lf 974963) (lf 140753864622160) (lf 1409392645)) (node (lf 119307280490633) (lf 918841538447507508) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772813353) (lf 138005085061140) (lf 31339772813353) (lf 31339772813353)) (node (lf 135804250415315) (lf 7969885233938512265236) (lf 135804250415315) (lf 135804250415315))) (node (node (lf 110512261111941) (lf 3162383) (lf 110512261111941) (lf 110512261111941)) (node (lf 8412526037914533249156) (lf 131951059927056) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 105015575691422) (lf 140751448268880) (lf 105015575691422) (lf 105015575691422)) (node (lf 2056395) (lf 17181229094) (lf 2056395) (lf 2056395))) (node (node (lf 9961448981879765196806) (lf 3211591) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 24741897609229) (lf 100066027552796) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 8560181037701221892104) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 7231952429390097743908) (lf 15906709733) (lf 15906709733))) (node (node (lf 99516071190661) (lf 3473789) (lf 99516071190661) (lf 99516071190661)) (node (lf 8929043885775664726162) (lf 117659421818926) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1071978770662473870) (lf 1098986070613721100) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 132507057823917) (lf 1098997068682952760) (lf 132507057823917) (lf 132507057823917)))) (node (node (node (lf 7231862348606289805445) (lf 7986683961) (lf 1108019664724607086) (lf 7231862348606289805445)) (node (lf 1269899) (lf 15033983072) (lf 1269899) (lf 1269899)) (node (lf 101717040857240) (lf 16846094424) (lf 101717040857240) (lf 101717040857240)) (node (lf 9076798002144061472918) (lf 101165136543766) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 11476787339) (lf 3440925) (lf 11476787339) (lf 11476787339)) (node (lf 8486322021408760414342) (lf 7379409281792660979736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 918844288368394372) (lf 8559955857719852957704) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1827031) (lf 130855037943876) (lf 1827031) (lf 1827031))) (node (node (lf 11745353871) (lf 3359063) (lf 11745353871) (lf 11745353871)) (node (lf 15906218125) (lf 8264952079822667284510) (lf 15906218125) (lf 15906218125)) (node (lf 13758980235) (lf 9076842994153359736840) (lf 13758980235) (lf 13758980235)) (node (lf 7986798663) (lf 8560181053094384680996) (lf 7986798663) (lf 7986798663))) (node (node (lf 47832447049751) (lf 1080943082922860560) (lf 47832447049751) (lf 47832447049751)) (node (lf 134702859493557) (lf 123157516910646) (lf 134702859493557) (lf 134702859493557)) (node (lf 14027432137) (lf 118756785979406) (lf 14027432137) (lf 14027432137)) (node (lf 16175194347) (lf 1153030369411907652) (lf 16175194347) (lf 16175194347)))) (node (node (node (lf 10134610055) (lf 210014640521278) (lf 10134610055) (lf 10134610055)) (node (lf 10551960982613777399830) (lf 7526956208386795044880) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2056381) (lf 828752501791981604) (lf 2056381) (lf 2056381)) (node (lf 5973286937) (lf 9076536757075279380502) (lf 5973286937) (lf 5973286937))) (node (node (lf 86321394720907) (lf 3211559) (lf 86321394720907) (lf 86321394720907)) (node (lf 101716168335525) (lf 8855247886883911794712) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646665) (lf 16375676936) (lf 1646665) (lf 1646665)) (node (lf 1013431976714764496) (lf 16376266832) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 9731940489) (lf 3309923) (lf 9731940489) (lf 9731940489)) (node (lf 12819226767) (lf 100066832859176) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 107761535320076) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584161865) (lf 9076870031144286797860) (lf 7584161865) (lf 7584161865))) (node (node (lf 118209782145171) (lf 810737553593761820) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930791) (lf 8855355999663247949896) (lf 34638441930791) (lf 34638441930791)) (node (lf 132506252353737) (lf 1153035863346249742) (lf 132506252353737) (lf 132506252353737)) (node (lf 16175194349) (lf 1099009164116344900) (lf 16175194349) (lf 16175194349))))) (node (node (node (node (lf 1597575) (lf 16443662547) (lf 8560262142076933308496) (lf 1597575)) (node (lf 48932092846101) (lf 900812289283219496) (lf 48932092846101) (lf 48932092846101)) (node (lf 100617327796375) (lf 1044920334828765192) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232775721031) (lf 7969732111551181389844) (lf 52232775721031) (lf 52232775721031))) (node (node (lf 79791760605869320014209030) (lf 3482023) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 88255274414894044227608610) (lf 94567664025616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12684992669) (lf 1130512371275055172) (lf 12684992669) (lf 12684992669)) (node (lf 1827037) (lf 130852890460196) (lf 1827037) (lf 1827037))) (node (node (lf 7527046286980775231620) (lf 3440955) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1400875) (lf 6641584557038233780252) (lf 1400875) (lf 1400875)) (node (lf 57730333745161) (lf 9076626821371245559816) (lf 57730333745161) (lf 57730333745161)) (node (lf 1925315) (lf 16510779510) (lf 1925315) (lf 1925315))) (node (node (lf 1946361877) (lf 3375481) (lf 1946361877) (lf 1946361877)) (node (lf 131953073684624) (lf 109962706092076) (lf 131953073684624) (lf 131953073684624)) (node (lf 14027382927) (lf 7231871351402665394188) (lf 14027382927) (lf 14027382927)) (node (lf 1941613) (lf 1153029269094957112) (lf 1941613) (lf 1941613)))) (node (node (node (lf 4630683653) (lf 7986667575) (lf 1099008065946878040) (lf 4630683653)) (node (lf 972861642219094152) (lf 13422362659) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825655849) (lf 16845668388) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 1098992668220456980) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 110512261243017) (lf 3457297) (lf 110512261243017) (lf 110512261243017)) (node (lf 88858040197222780681601030) (lf 8855337954478412857360) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 680003) (lf 135256306049142) (lf 680003) (lf 680003)) (node (lf 15101304989) (lf 118759604551736) (lf 15101304989) (lf 15101304989))) (node (node (lf 9731956875) (lf 3342663) (lf 9731956875) (lf 9731956875)) (node (lf 11068316684945203691532) (lf 112160655638556) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595131529) (lf 1153030365385375752) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 8707691955289546227748) (lf 16443613413) (lf 16443613413))) (node (node (lf 810733705035423890) (lf 3383707) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 33538930286629) (lf 7896107279136445759534) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535388905489) (lf 8560226075896518934540) (lf 44535388905489) (lf 44535388905489)) (node (lf 1080994218402152620) (lf 1153049060304551992) (lf 1080994218402152620) (lf 1080994218402152620)))) (node (node (node (lf 2617319431) (lf 206716105588792) (lf 2617319431) (lf 2617319431)) (node (lf 1279055281468424212) (lf 963880284506996808) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 516157) (lf 16846258284) (lf 516157) (lf 516157)) (node (lf 5973401673) (lf 127553416003606) (lf 5973401673) (lf 5973401673))) (node (node (lf 24740957888523) (lf 3359007) (lf 24740957888523) (lf 24740957888523)) (node (lf 22542605918217) (lf 92369177608216) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 7305586267904576503816) (lf 1630279) (lf 1630279)) (node (lf 1585320401457315920) (lf 114362497499206) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 44531361898509) (lf 3359067) (lf 44531361898509) (lf 44531361898509)) (node (lf 34637770711055) (lf 117658348077086) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388921925) (lf 1108019657879502856) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577798375) (lf 9076689887159191650340) (lf 16577798375) (lf 16577798375))) (node (node (lf 84023517546408279781031942) (lf 10200834072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 134702859460773) (lf 8265105215404137693238) (lf 134702859460773) (lf 134702859460773)) (node (lf 15101206729) (lf 16375726094) (lf 15101206729) (lf 15101206729)) (node (lf 1974385) (lf 1098992671441682500) (lf 1974385) (lf 1974385)))) (node (node (node (lf 13355901063) (lf 2105584) (lf 13355901063) (lf 13355901063)) (node (lf 855771350710796430) (lf 6198808649475800924176) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 2056383) (lf 972867689868099620) (lf 2056383) (lf 2056383)) (node (lf 6510288921) (lf 8707800033984021921814) (lf 6510288921) (lf 6510288921))) (node (node (lf 112710479093899) (lf 3326247) (lf 112710479093899) (lf 112710479093899)) (node (lf 11342766217) (lf 109961363914776) (lf 11342766217) (lf 11342766217)) (node (lf 40136939708425) (lf 6789140484234552836104) (lf 40136939708425) (lf 40136939708425)) (node (lf 1153045214430691536) (lf 129756868477016) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 936828446616682632) (lf 3228009) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 131404458746023) (lf 112161460944936) (lf 131404458746023) (lf 131404458746023)) (node (lf 121510062301381) (lf 127552744914956) (lf 121510062301381) (lf 121510062301381)) (node (lf 108807456308923179341512744) (lf 8560118003799113007142) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 118209782145159) (lf 918823944650850332) (lf 118209782145159) (lf 118209782145159)) (node (lf 30239992635415) (lf 8855446073854818779212) (lf 30239992635415) (lf 30239992635415)) (node (lf 8855446076609772716176) (lf 90169885884436) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17248952559) (lf 8707800060372300988486) (lf 17248952559) (lf 17248952559)))))) (node (node (node (node (node (lf 548871) (lf 17248952557) (lf 8707836089169320017990) (lf 548871)) (node (lf 7896026205551489900678) (lf 1080949679992627228) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 93696104730989123407855638) (lf 10402988040) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309215443) (lf 114359142055956) (lf 16309215443) (lf 16309215443))) (node (node (lf 22541129293831) (lf 3162371) (lf 22541129293831) (lf 22541129293831)) (node (lf 303139) (lf 6346391609265000529936) (lf 303139) (lf 303139)) (node (lf 2056347) (lf 1130534359360454692) (lf 2056347) (lf 2056347)) (node (lf 123709622395033) (lf 1153051257046138902) (lf 123709622395033) (lf 123709622395033))) (node (node (lf 95118293082253) (lf 3522861) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416524453) (lf 7896107267041817853976) (lf 12416524453) (lf 12416524453)) (node (lf 48933166964745) (lf 6789149491433807593480) (lf 48933166964745) (lf 48933166964745)) (node (lf 106994141370981130044981282) (lf 129757942218856) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10134659219) (lf 3162479) (lf 10134659219) (lf 10134659219)) (node (lf 16174669997) (lf 7896107275837910876200) (lf 16174669997) (lf 16174669997)) (node (lf 121509793800333) (lf 17181016076) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461608) (lf 8560262118987189125158) (lf 1080992019110461608) (lf 1080992019110461608)))) (node (node (node (lf 1597587) (lf 16443654372) (lf 8707908152260916215888) (lf 1597587)) (node (lf 84122774184073) (lf 918828892922937388) (lf 84122774184073) (lf 84122774184073)) (node (lf 7010591510958326464662) (lf 1130538755527983112) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 7674674278363839266836) (lf 65426780905495) (lf 65426780905495))) (node (node (lf 110511187370119) (lf 3211529) (lf 110511187370119) (lf 110511187370119)) (node (lf 99517145063557) (lf 7379517363785671557136) (lf 99517145063557) (lf 99517145063557)) (node (lf 516151) (lf 1130517868967493702) (lf 516151) (lf 516151)) (node (lf 1827027) (lf 108862791794726) (lf 1827027) (lf 1827027))) (node (node (lf 17043571204103) (lf 3547567) (lf 17043571204103) (lf 17043571204103)) (node (lf 11745468587) (lf 95667980976156) (lf 11745468587) (lf 11745468587)) (node (lf 119311039013063) (lf 8560172030501967134728) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876069) (lf 7305658340891777351716) (lf 1876069) (lf 1876069))) (node (node (lf 3557007381) (lf 3539321) (lf 3557007381) (lf 3557007381)) (node (lf 7717953587) (lf 8265060173910305767468) (lf 7717953587) (lf 7717953587)) (node (lf 14966907023) (lf 8560117989505461846028) (lf 14966907023) (lf 14966907023)) (node (lf 7315693645) (lf 8707800052675719594040) (lf 7315693645) (lf 7315693645)))) (node (node (node (lf 13221568645) (lf 135805928259766) (lf 1099008067020619880) (lf 13221568645)) (node (lf 237595) (lf 13690830915) (lf 237595) (lf 237595)) (node (lf 3825541145) (lf 13154607172) (lf 3825541145) (lf 3825541145)) (node (lf 135804116164759) (lf 1153040261795479572) (lf 135804116164759) (lf 135804116164759))) (node (node (lf 7379454317793767399558) (lf 3211543) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 100617059377319) (lf 7895909108658213191704) (lf 100617059377319) (lf 100617059377319)) (node (lf 1613893) (lf 8559919828922833928200) (lf 1613893) (lf 1613893)) (node (lf 6510338079) (lf 135252279214136) (lf 6510338079) (lf 6510338079))) (node (node (lf 11745239183) (lf 3178833) (lf 11745239183) (lf 11745239183)) (node (lf 11611234469) (lf 7379454321087469649950) (lf 11611234469) (lf 11611234469)) (node (lf 8560262142083443769540) (lf 9076734907762302648328) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 7305793448880598712356) (lf 15369543845) (lf 15369543845))) (node (node (lf 17044108140563) (lf 684626310546522128) (lf 17044108140563) (lf 17044108140563)) (node (lf 101716973740197) (lf 112162266251316) (lf 101716973740197) (lf 101716973740197)) (node (lf 53331750363153) (lf 82472901722126) (lf 53331750363153) (lf 53331750363153)) (node (lf 1957999) (lf 140753864425528) (lf 1957999) (lf 1957999)))) (node (node (node (lf 2617434119) (lf 3113068) (lf 2617434119) (lf 2617434119)) (node (lf 990878240020267148) (lf 1008923977362178134) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 516139) (lf 16510050422) (lf 516139) (lf 516139)) (node (lf 53332287348761) (lf 6125057705276382412822) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 42333143965709) (lf 3522847) (lf 42333143965709) (lf 42333143965709)) (node (lf 31338833158153) (lf 95667712540696) (lf 31338833158153) (lf 31338833158153)) (node (lf 12027736550504384708614) (lf 107761266884616) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 141302345490649) (lf 16376184902) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1225023080250851336) (lf 3408225) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 11142328850567594819598) (lf 94569274638376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59928820162573) (lf 1098959682334261260) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040911015) (lf 9076770951952484466724) (lf 16040911015) (lf 16040911015))) (node (node (lf 100615985504407) (lf 918823944382414872) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857885867424759956) (lf 131954818023496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16174948497) (lf 7231862345302922264590) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792662171752) (lf 1153040265016705092) (lf 1657386792662171752) (lf 1657386792662171752))))) (node (node (node (node (lf 1138821) (lf 16175145169) (lf 1099005865715630150) (lf 1138821)) (node (lf 31337759301653) (lf 900806791724818462) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669491) (lf 747682759421771784) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973254165) (lf 130851816718356) (lf 5973254165) (lf 5973254165))) (node (node (lf 40133852274697) (lf 3227907) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368227) (lf 6346436645261274316816) (lf 1368227) (lf 1368227)) (node (lf 4094074909) (lf 1044926383417786406) (lf 4094074909) (lf 4094074909)) (node (lf 1008925627905540248) (lf 101166076067876) (lf 1008925627905540248) (lf 1008925627905540248))) (node (node (lf 112710479093893) (lf 3424565) (lf 112710479093893) (lf 112710479093893)) (node (lf 128105521160357) (lf 8265105198911463276568) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535120437257) (lf 1098969577670623240) (lf 44535120437257) (lf 44535120437257)) (node (lf 1876163) (lf 130857722298476) (lf 1876163) (lf 1876163))) (node (node (lf 14161207443) (lf 3342703) (lf 14161207443) (lf 14161207443)) (node (lf 11611218065) (lf 8265105207707556298792) (lf 11611218065) (lf 11611218065)) (node (lf 8117504253868195217548) (lf 7305649320498383061004) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992018976014504) (lf 1108019659892768806) (lf 1080992018976014504) (lf 1080992018976014504)))) (node (node (node (lf 1409359877) (lf 134706416615604) (lf 1099008065410007120) (lf 1409359877)) (node (lf 119307280507017) (lf 12080930868) (lf 119307280507017) (lf 119307280507017)) (node (lf 9076653869361651826838) (lf 16845488142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511405016791359471638) (lf 7969876226739257507860) (lf 103367511405016791359471638) (lf 103367511405016791359471638))) (node (node (lf 110510650499205) (lf 3195149) (lf 110510650499205) (lf 110510650499205)) (node (lf 6641602578041397330052) (lf 112159850332176) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 1130533262801600592) (lf 12819292335) (lf 12819292335)) (node (lf 1728715) (lf 129753513033766) (lf 1728715) (lf 1728715))) (node (node (lf 25840603750407) (lf 3293509) (lf 25840603750407) (lf 25840603750407)) (node (lf 15772016811) (lf 7527082315773431414812) (lf 15772016811) (lf 15772016811)) (node (lf 119310502125705) (lf 1153029265873731592) (lf 119310502125705) (lf 119310502125705)) (node (lf 7315693637) (lf 1098969579549671460) (lf 7315693637) (lf 7315693637))) (node (node (lf 99516339626131) (lf 3391869) (lf 99516339626131) (lf 99516339626131)) (node (lf 16308936883) (lf 100067235512366) (lf 16308936883) (lf 16308936883)) (node (lf 1071971074081079438) (lf 7674728317161321299980) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507057873101) (lf 8560262128882793775160) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 11074183301) (lf 1112522164304265398) (lf 140753864818792) (lf 11074183301)) (node (lf 1286299) (lf 15033172003) (lf 1286299) (lf 1286299)) (node (lf 101716973658265) (lf 13959913552) (lf 101716973658265) (lf 101716973658265)) (node (lf 8191327264458147414166) (lf 1153051256911921172) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 80396297311661228071944203) (lf 3424537) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 6715398561535624495238) (lf 6420178589958019465240) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 112713432342661) (lf 7231790284410349322248) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321431) (lf 118760409858116) (lf 15101321431) (lf 15101321431))) (node (node (lf 96217938911367) (lf 3391829) (lf 96217938911367) (lf 96217938911367)) (node (lf 11611185293) (lf 8264916051025648255006) (lf 11611185293) (lf 11611185293)) (node (lf 8560262142083443753096) (lf 1153040260990173192) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7986864231) (lf 8781532974780047196196) (lf 7986864231) (lf 7986864231))) (node (node (lf 47830836387863) (lf 10939924496) (lf 47830836387863) (lf 47830836387863)) (node (lf 134702322573461) (lf 109963377180726) (lf 134702322573461) (lf 134702322573461)) (node (lf 12396644407632368042000) (lf 107761669537806) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7449960495) (lf 8560181070686570725444) (lf 7449960495) (lf 7449960495)))) (node (node (node (lf 10134560903) (lf 25502253116) (lf 10134560903) (lf 10134560903)) (node (lf 1302559) (lf 6641512492847125954576) (lf 1302559) (lf 1302559)) (node (lf 1548467) (lf 2097403) (lf 1548467) (lf 1548467)) (node (lf 794713) (lf 7969732112650693017622) (lf 794713) (lf 794713))) (node (node (lf 42334217805837) (lf 3309861) (lf 42334217805837) (lf 42334217805837)) (node (lf 10920940896786378440712) (lf 7379508360984463310872) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 15503909063) (lf 127552476479496) (lf 15503909063) (lf 15503909063)) (node (lf 141302345474257) (lf 127557308317776) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 9731956873) (lf 3539297) (lf 9731956873) (lf 9731956873)) (node (lf 12819226791) (lf 98967321215016) (lf 12819226791) (lf 12819226791)) (node (lf 12249124497688531386380) (lf 90169349013516) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1908841) (lf 1153049058962374692) (lf 1908841) (lf 1908841))) (node (node (lf 118209782161559) (lf 756694358065217564) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 132506252353741) (lf 1098968478561632270) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507192107241) (lf 1153049061109858372) (lf 132507192107241) (lf 132507192107241))))) (node (node (node (node (lf 1138823) (lf 7986896979) (lf 1108019662040252486) (lf 1138823)) (node (lf 48932092846103) (lf 783718705078321192) (lf 48932092846103) (lf 48932092846103)) (node (lf 101717107859607) (lf 1130511267736879112) (lf 101717107859607) (lf 101717107859607)) (node (lf 186922882859028) (lf 6125057704176870785044) (lf 186922882859028) (lf 186922882859028))) (node (node (lf 79791760533807327459983364) (lf 3350935) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140078338053) (lf 7379454313390888255504) (lf 29140078338053) (lf 29140078338053)) (node (lf 499741) (lf 1130517868027969592) (lf 499741) (lf 499741)) (node (lf 778267) (lf 118758262374436) (lf 778267) (lf 778267))) (node (node (lf 7526974222789667537028) (lf 3506487) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15637749897) (lf 86871887822876) (lf 15637749897) (lf 15637749897)) (node (lf 57730333810761) (lf 7969822176946659196936) (lf 57730333810761) (lf 57730333810761)) (node (lf 1892547) (lf 16376512622) (lf 1892547) (lf 1892547))) (node (node (lf 15944596496403) (lf 3482023) (lf 15944596496403) (lf 15944596496403)) (node (lf 95669055717520) (lf 98967589650476) (lf 95669055717520) (lf 95669055717520)) (node (lf 14027415751) (lf 8781388846397831544844) (lf 14027415751) (lf 14027415751)) (node (lf 16040960235) (lf 8560172056890246201400) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 2483134469) (lf 974951) (lf 8707908156658962727000) (lf 2483134469)) (node (lf 119309428007061) (lf 1008913530995081268) (lf 119309428007061) (lf 119309428007061)) (node (lf 31339772813337) (lf 10403102742) (lf 31339772813337) (lf 31339772813337)) (node (lf 119311441748119) (lf 8560181044298291658772) (lf 119311441748119) (lf 119311441748119))) (node (node (lf 92919001391241) (lf 3211535) (lf 92919001391241) (lf 92919001391241)) (node (lf 8412526040113556504708) (lf 7527172381168909221904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 1130533264412213352) (lf 565315) (lf 565315)) (node (lf 1663131) (lf 107764488110136) (lf 1663131) (lf 1663131))) (node (node (lf 9961448981879698046982) (lf 3227975) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 59926403964965) (lf 7527091322972686172188) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 8707754990291166740488) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 7305739405685070168100) (lf 16443580645) (lf 16443580645))) (node (node (lf 99516339626117) (lf 3506557) (lf 99516339626117) (lf 99516339626117)) (node (lf 1482805) (lf 123156980039726) (lf 1482805) (lf 1482805)) (node (lf 1712209) (lf 7674737324360576057356) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 8707908139066776682552) (lf 132507057627309) (lf 132507057627309)))) (node (node (node (lf 1105927) (lf 7047159865) (lf 140753999134838) (lf 1105927)) (node (lf 1286173) (lf 16107044931) (lf 1286173) (lf 1286173)) (node (lf 833265998702641304) (lf 15570526312) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9076798001593970114710) (lf 108861718052886) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 13624270987) (lf 3473693) (lf 13624270987) (lf 13624270987)) (node (lf 8486322024707295297670) (lf 7895918115857467949080) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 1153002877594271752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 14967038111) (lf 16376168516) (lf 14967038111) (lf 14967038111))) (node (node (lf 6420178585566483398790) (lf 3408215) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130303739076749) (lf 100066161770526) (lf 130303739076749) (lf 130303739076749)) (node (lf 1925323) (lf 1153049057083326472) (lf 1925323) (lf 1925323)) (node (lf 7986798631) (lf 8707755005684329529380) (lf 7986798631) (lf 7986798631))) (node (node (lf 84022336846697872777953286) (lf 734172511369134104) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 101716973625493) (lf 131953610063926) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101206733) (lf 127552879132686) (lf 15101206733) (lf 15101206733)) (node (lf 16175194343) (lf 7969930296323065118788) (lf 16175194343) (lf 16175194343)))) (node (node (node (lf 11208351879) (lf 210014103650366) (lf 11208351879) (lf 11208351879)) (node (lf 10551960982613777399822) (lf 7895891089861657165840) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 1130504672546062372) (lf 1564851) (lf 1564851)) (node (lf 729113) (lf 7305658333195195957270) (lf 729113) (lf 729113))) (node (node (lf 95117487743115) (lf 3227943) (lf 95117487743115) (lf 95117487743115)) (node (lf 92919941079177) (lf 100065759117336) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535120453701) (lf 135249057988616) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153045214564942040) (lf 135253889826896) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 114908697043081) (lf 3342691) (lf 114908697043081) (lf 114908697043081)) (node (lf 16040452239) (lf 7379517376979811090472) (lf 16040452239) (lf 16040452239)) (node (lf 114912724082829) (lf 108861046964236) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584161833) (lf 140753864261668) (lf 7584161833) (lf 7584161833))) (node (node (lf 100615985488007) (lf 10940022812) (lf 100615985488007) (lf 100615985488007)) (node (lf 31339772698647) (lf 8265105225299742343240) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709085524113) (lf 1108019658282156046) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419363561) (lf 140753864523844) (lf 141303419363561) (lf 141303419363561))))) (node (node (node (node (lf 1204363) (lf 16443662515) (lf 8707836094666878156880) (lf 1204363)) (node (lf 48932092846089) (lf 918826693899681832) (lf 48932092846089) (lf 48932092846089)) (node (lf 135801968418983) (lf 1130531058946473992) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254343) (lf 8560027921910960783380) (lf 65426915254343) (lf 65426915254343))) (node (node (lf 79791760605869320014209028) (lf 3514795) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 88255274378863047984037892) (lf 95667175669776) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 103915929829532) (lf 1130517868833275972) (lf 103915929829532) (lf 103915929829532)) (node (lf 1810643) (lf 16375906340) (lf 1810643) (lf 1810643))) (node (node (lf 7527046286980976582788) (lf 3473723) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 3154485291) (lf 92369446043676) (lf 3154485291) (lf 3154485291)) (node (lf 114912455614661) (lf 1153022668803866632) (lf 114912455614661) (lf 114912455614661)) (node (lf 1925283) (lf 2097396) (lf 1925283) (lf 1925283))) (node (node (lf 1677893637) (lf 3408249) (lf 1677893637) (lf 1677893637)) (node (lf 131953073651856) (lf 112161729380396) (lf 131953073651856) (lf 131953073651856)) (node (lf 14966988943) (lf 7969741114352389636108) (lf 14966988943) (lf 14966988943)) (node (lf 59930564993069) (lf 7674737348549831868472) (lf 59930564993069) (lf 59930564993069)))) (node (node (node (lf 4630814725) (lf 7986896951) (lf 1153051261475323992) (lf 4630814725)) (node (lf 972878684850667668) (lf 13423108168) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 3825655833) (lf 11141341222) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 1153035863748902932) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 6198790635083801870468) (lf 3522833) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 88859811120685952419553314) (lf 8855355968876922372112) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1614019) (lf 138005220065398) (lf 1614019) (lf 1614019)) (node (lf 14832738461) (lf 127555697705016) (lf 14832738461) (lf 14832738461))) (node (node (lf 87420906365063) (lf 3375437) (lf 87420906365063) (lf 87420906365063)) (node (lf 11068532865973856059428) (lf 117658213859356) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 128107668971721) (lf 7969930263337716285448) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 8781478931584518651940) (lf 15906676933) (lf 15906676933))) (node (node (lf 810731505810817156) (lf 3408255) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339638464533) (lf 8265060175009817395246) (lf 31339638464533) (lf 31339638464533)) (node (lf 62128917192781) (lf 1098992667683586060) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855504637150434525356) (lf 1153051259327840312) (lf 8855504637150434525356) (lf 8855504637150434525356)))) (node (node (node (lf 4764803079) (lf 1693418338057388088) (lf 4764803079) (lf 4764803079)) (node (lf 1279055281468424204) (lf 1008916280780783688) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 499763) (lf 16846274670) (lf 499763) (lf 499763)) (node (lf 729175) (lf 129752439291926) (lf 729175) (lf 729175))) (node (node (lf 42333143932939) (lf 3408159) (lf 42333143932939) (lf 42333143932939)) (node (lf 57727112241189) (lf 7379454317788934766616) (lf 57727112241189) (lf 57727112241189)) (node (lf 12027736550504451858498) (lf 7674521149379438624776) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 193520556818520) (lf 118760544075846) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 44531361898505) (lf 3391835) (lf 44531361898505) (lf 44531361898505)) (node (lf 61026049777679) (lf 123155906297886) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162635) (lf 1153056753664835592) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257863) (lf 8560262117887677497380) (lf 15638257863) (lf 15638257863))) (node (node (lf 87421443301523) (lf 10939990040) (lf 87421443301523) (lf 87421443301523)) (node (lf 134702859460757) (lf 8855401025763917086774) (lf 134702859460757) (lf 134702859460757)) (node (lf 16174948553) (lf 135249460641806) (lf 16174948553) (lf 16174948553)) (node (lf 62129856946281) (lf 9076734940747651481668) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 13356032135) (lf 2105568) (lf 13356032135) (lf 13356032135)) (node (lf 999886538786652302) (lf 6641530507245635469328) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1466539) (lf 1130522264732368932) (lf 1466539) (lf 1466539)) (node (lf 5973286937) (lf 1153035863883120662) (lf 5973286937) (lf 5973286937))) (node (node (lf 112711552835723) (lf 3375401) (lf 112711552835723) (lf 112711552835723)) (node (lf 15637749927) (lf 112160387203096) (lf 15637749927) (lf 15637749927)) (node (lf 48933703852103) (lf 7969732104954111623176) (lf 48933703852103) (lf 48933703852103)) (node (lf 843877) (lf 130856380121176) (lf 843877) (lf 843877))) (node (node (lf 1204243) (lf 3309929) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 117659019165736) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 129751768203276) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404873) (lf 9076626837863919976486) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6715326495144419672198) (lf 918820090991370268) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 65424633258023) (lf 137997836312584) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728595) (lf 91269397528596) (lf 1728595) (lf 1728595)) (node (lf 16175194321) (lf 1098992671575900230) (lf 16175194321) (lf 16175194321)))))) (node (node (node (node (node (lf 155659) (lf 16175177937) (lf 1098997069622476870) (lf 155659)) (node (lf 7896026205551422750854) (lf 1080971123422527516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 16845438984) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14430134419) (lf 118757188632596) (lf 14430134419) (lf 14430134419))) (node (node (lf 40133315338247) (lf 3187075) (lf 40133315338247) (lf 40133315338247)) (node (lf 319523) (lf 86871082516496) (lf 319523) (lf 319523)) (node (lf 9224227824150015983770) (lf 138005085192228) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 123159866687688) (lf 1108019658819026966) (lf 123159866687688) (lf 123159866687688))) (node (node (lf 112710479126669) (lf 3359023) (lf 112710479126669) (lf 112710479126669)) (node (lf 11342749833) (lf 8265042148516679974936) (lf 11342749833) (lf 11342749833)) (node (lf 57729259986953) (lf 7305658325498614562824) (lf 57729259986953) (lf 57729259986953)) (node (lf 1892581) (lf 16376463464) (lf 1892581) (lf 1892581))) (node (node (lf 12013707411) (lf 3211631) (lf 12013707411) (lf 12013707411)) (node (lf 11745435793) (lf 8265042157312772997160) (lf 11745435793) (lf 11745435793)) (node (lf 130305886822541) (lf 6125057699778824273932) (lf 130305886822541) (lf 130305886822541)) (node (lf 8855486620552901755048) (lf 1099005863568146470) (lf 8855486620552901755048) (lf 8855486620552901755048)))) (node (node (node (lf 7158066364012550996100) (lf 134706416615604) (lf 1099005866386718800) (lf 7158066364012550996100)) (node (lf 101715094462613) (lf 11678277678) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 140747891343368) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1098979474080727060) (lf 103367511432038939215151174) (lf 103367511432038939215151174))) (node (node (lf 110512261111943) (lf 3293449) (lf 110512261111943) (lf 110512261111943)) (node (lf 125906229469349) (lf 7527091316375616405520) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228243487) (lf 1130531063107223622) (lf 4228243487) (lf 4228243487)) (node (lf 1827019) (lf 114360350015526) (lf 1827019) (lf 1827019))) (node (node (lf 25839664226311) (lf 3178821) (lf 25839664226311) (lf 25839664226311)) (node (lf 11611234443) (lf 8264925057125391384604) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035271) (lf 8707745983091911983112) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315726437) (lf 7969741127546529169444) (lf 7315726437) (lf 7315726437))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7717969971) (lf 8855446056262632734764) (lf 7717969971) (lf 7717969971)) (node (lf 16040648847) (lf 8707691942095406694412) (lf 16040648847) (lf 16040648847)) (node (lf 59930162339885) (lf 1098992670636376120) (lf 59930162339885) (lf 59930162339885)))) (node (node (node (lf 10000375941) (lf 135805928128694) (lf 1153051262549065832) (lf 10000375941)) (node (lf 253979) (lf 14362001443) (lf 253979) (lf 253979)) (node (lf 101717107974313) (lf 16845930564) (lf 101717107974313) (lf 101717107974313)) (node (lf 135804653068487) (lf 8707908119275567382548) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 7379454317793767399556) (lf 3277079) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 100616656707719) (lf 8264843990133075312664) (lf 100616656707719) (lf 100616656707719)) (node (lf 5167980613) (lf 78074452492296) (lf 5167980613) (lf 5167980613)) (node (lf 778327) (lf 17181376568) (lf 778327) (lf 778327))) (node (node (lf 96217938911371) (lf 3211601) (lf 96217938911371) (lf 96217938911371)) (node (lf 11611234445) (lf 8855193846986918133790) (lf 11611234445) (lf 11611234445)) (node (lf 7969930299079227113608) (lf 1153035862943596552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 7969876235535350530084) (lf 7449944167) (lf 7449944167))) (node (node (lf 47830433718291) (lf 684626312694005776) (lf 47830433718291) (lf 47830433718291)) (node (lf 134702591025331) (lf 117659824472116) (lf 134702591025331) (lf 134702591025331)) (node (lf 62127843385361) (lf 90169483231246) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856929839) (lf 1153056756886061112) (lf 62129856929839) (lf 62129856929839)))) (node (node (node (lf 4764917767) (lf 25502253116) (lf 4764917767) (lf 4764917767)) (node (lf 990895282651873428) (lf 5756068777307456864272) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 417835) (lf 16846340214) (lf 417835) (lf 417835)) (node (lf 5973401673) (lf 6789140491931134230550) (lf 5973401673) (lf 5973401673))) (node (node (lf 42334217707533) (lf 3178789) (lf 42334217707533) (lf 42334217707533)) (node (lf 57728185999397) (lf 7895990173451506008088) (lf 57728185999397) (lf 57728185999397)) (node (lf 14430052551) (lf 108860778528776) (lf 14430052551) (lf 14430052551)) (node (lf 141302345490641) (lf 135253218738246) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 1225023080250834952) (lf 3473761) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11745452199) (lf 7527046293573482151976) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 82472767504396) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781959) (lf 8781695104366632828964) (lf 16577781959) (lf 16577781959))) (node (node (lf 118208171548823) (lf 918841536568459288) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002839869819446395028) (lf 117661435084876) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709085556937) (lf 7305649321597894688782) (lf 123709085556937) (lf 123709085556937)) (node (lf 1657386792662171728) (lf 8707908145663846449220) (lf 1657386792662171728) (lf 1657386792662171728))))) (node (node (node (node (lf 1204357) (lf 17248952529) (lf 9076843028238220197958) (lf 1204357)) (node (lf 48929945346069) (lf 900806791725080606) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015777091751) (lf 1130494775062216712) (lf 105015777091751) (lf 105015777091751)) (node (lf 186922882973764) (lf 16375775252) (lf 186922882973764) (lf 186922882973764))) (node (node (lf 40134926016521) (lf 3260675) (lf 40134926016521) (lf 40134926016521)) (node (lf 1400995) (lf 6641584550441164013584) (lf 1400995) (lf 1400995)) (node (lf 499765) (lf 1130531060959739942) (lf 499765) (lf 499765)) (node (lf 123159866572952) (lf 107763145932836) (lf 123159866572952) (lf 123159866572952))) (node (node (lf 112711552835717) (lf 3359031) (lf 112711552835717) (lf 112711552835717)) (node (lf 128104447385737) (lf 8855401009271242670104) (lf 128104447385737) (lf 128104447385737)) (node (lf 57730333745221) (lf 1153012773199069192) (lf 57730333745221) (lf 57730333745221)) (node (lf 1876131) (lf 16376496236) (lf 1876131) (lf 1876131))) (node (node (lf 14161436819) (lf 3375473) (lf 14161436819) (lf 14161436819)) (node (lf 16174653609) (lf 8855401018067335692328) (lf 16174653609) (lf 16174653609)) (node (lf 8707800064226900869260) (lf 7969732107153134878732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1925227) (lf 140753864278054) (lf 1925227) (lf 1925227)))) (node (node (node (lf 2483101701) (lf 16443539636) (lf 1153051260938453072) (lf 2483101701)) (node (lf 119309428007063) (lf 12080144436) (lf 119309428007063) (lf 119309428007063)) (node (lf 9076653868811560468630) (lf 10403086356) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 8560172037099036901396) (lf 103367511432038939215052822) (lf 103367511432038939215052822))) (node (node (lf 92919001325701) (lf 3244301) (lf 92919001325701) (lf 92919001325701)) (node (lf 8412526040113757855906) (lf 117657408552976) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 138005085552720) (lf 12819292319) (lf 12819292319)) (node (lf 2056403) (lf 16375922726) (lf 2056403) (lf 2056403))) (node (node (lf 9961376916589078724614) (lf 3342661) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8633859947400709554314) (lf 7896017197248293535772) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595147913) (lf 7674737322161552801800) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693605) (lf 9076545771971115532324) (lf 7315693605) (lf 7315693605))) (node (node (lf 86321931657349) (lf 3416479) (lf 86321931657349) (lf 86321931657349)) (node (lf 12282388627) (lf 109962840309806) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065159822) (lf 7969876222341210996748) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 132507057873069) (lf 8707836081472738623544) (lf 132507057873069) (lf 132507057873069)))) (node (node (node (lf 13221666949) (lf 7986815065) (lf 1153052362329145452) (lf 13221666949)) (node (lf 1302683) (lf 15033720928) (lf 1302683) (lf 1302683)) (node (lf 833265998702641304) (lf 16846028880) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 9076798002144061571222) (lf 90170020102166) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 9597722763) (lf 3375389) (lf 9597722763) (lf 9597722763)) (node (lf 8486322024707362447522) (lf 6641539518842936737816) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 125907571875973) (lf 7305577260705321746440) (lf 125907571875973) (lf 125907571875973)) (node (lf 1843423) (lf 127556503011396) (lf 1843423) (lf 1843423))) (node (node (lf 10671480967) (lf 3424597) (lf 10671480967) (lf 10671480967)) (node (lf 15906218149) (lf 95668115193886) (lf 15906218149) (lf 15906218149)) (node (lf 1663051) (lf 8707908112678497615880) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 9076680879959936892964) (lf 7449927751) (lf 7449927751))) (node (node (lf 47832447000599) (lf 9664225296) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916265447589) (lf 112162400469046) (lf 103916265447589) (lf 103916265447589)) (node (lf 12396716465226405969936) (lf 108861181181966) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 7449927727) (lf 8707755023276515573828) (lf 7449927727) (lf 7449927727)))) (node (node (node (lf 11208302727) (lf 210014640652382) (lf 11208302727) (lf 11208302727)) (node (lf 10551816850382935736334) (lf 83572547584016) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1548459) (lf 747687708499165220) (lf 1548459) (lf 1548459)) (node (lf 6510288921) (lf 8560027923010472411158) (lf 6510288921) (lf 6510288921))) (node (node (lf 81000833945388945089052676) (lf 3326245) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10920940896786378424328) (lf 7896017195049270280216) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 14430036103) (lf 129751499767816) (lf 14430036103) (lf 14430036103)) (node (lf 141302345441489) (lf 129756331606096) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 114908697059465) (lf 3162467) (lf 114908697059465) (lf 114908697059465)) (node (lf 11745419407) (lf 7527082322370501181480) (lf 11745419407) (lf 11745419407)) (node (lf 12249124496039062568972) (lf 91268860657676) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7584161895) (lf 9076861023945032040484) (lf 7584161895) (lf 7584161895))) (node (node (lf 100615985488019) (lf 774708756574732316) (lf 100615985488019) (lf 100615985488019)) (node (lf 31339772796967) (lf 131955757547606) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085556881) (lf 9076626824669780443150) (lf 123709085556881) (lf 123709085556881)) (node (lf 141303419363565) (lf 1099008064604700740) (lf 141303419363565) (lf 141303419363565))))) (node (node (node (node (lf 1204359) (lf 1666396741031313458) (lf 140753864540230) (lf 1204359)) (node (lf 31337759285257) (lf 11275624488) (lf 31337759285257) (lf 31337759285257)) (node (lf 135802102669479) (lf 1130512367248523272) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 6789140490831622602772) (lf 1761367) (lf 1761367))) (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 55528894341157) (lf 7527028265980833103888) (lf 55528894341157) (lf 55528894341157)) (node (lf 12685058221) (lf 1044936279022436408) (lf 12685058221) (lf 12685058221)) (node (lf 680011) (lf 127554355527716) (lf 680011) (lf 680011))) (node (node (lf 7527046280383705464964) (lf 3359035) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 128105521160329) (lf 7526983236581629083676) (lf 128105521160329) (lf 128105521160329)) (node (lf 48933703852041) (lf 8560117987306438590472) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892515) (lf 135255903092846) (lf 1892515) (lf 1892515))) (node (node (lf 1946329107) (lf 3539315) (lf 1946329107) (lf 1946329107)) (node (lf 131953073684648) (lf 100067101294636) (lf 131953073684648) (lf 131953073684648)) (node (lf 14027415695) (lf 9076536751577721241612) (lf 14027415695) (lf 14027415695)) (node (lf 16040943819) (lf 8707746009480191049784) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 4630618117) (lf 974935) (lf 1099005866923589720) (lf 4630618117)) (node (lf 119309428007049) (lf 12215148598) (lf 119309428007049) (lf 119309428007049)) (node (lf 3825655861) (lf 16845553686) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881991) (lf 1153030366190682132) (lf 122610110881991) (lf 122610110881991))) (node (node (lf 110511187435657) (lf 3244303) (lf 110511187435657) (lf 110511187435657)) (node (lf 1368103) (lf 7896107262643771342864) (lf 1368103) (lf 1368103)) (node (lf 581699) (lf 140753058881640) (lf 581699) (lf 581699)) (node (lf 9224371956932425629850) (lf 108863999754296) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 87420906365067) (lf 3260743) (lf 87420906365067) (lf 87420906365067)) (node (lf 59927477723173) (lf 7896026204447548293148) (lf 59927477723173) (lf 59927477723173)) (node (lf 128107668906181) (lf 1098987169856929800) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 7969822192339821985828) (lf 15638241477) (lf 15638241477))) (node (node (lf 6641530511650192507012) (lf 3539325) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339638579237) (lf 131953073193006) (lf 31339638579237) (lf 31339638579237)) (node (lf 53331750395977) (lf 1098987170125365260) (lf 53331750395977) (lf 53331750395977)) (node (lf 130307497500845) (lf 1099005864776106040) (lf 130307497500845) (lf 130307497500845)))) (node (node (node (lf 1006706695) (lf 206716105719896) (lf 1006706695) (lf 1006706695)) (node (lf 10478020865789331144716) (lf 918844288233209928) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 101717040758936) (lf 16846225512) (lf 101717040758936) (lf 101717040758936)) (node (lf 1777753) (lf 114359276273686) (lf 1777753) (lf 1777753))) (node (node (lf 7453250302387237781643) (lf 3490077) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1384489) (lf 8855148807692109463576) (lf 1384489) (lf 1384489)) (node (lf 1026930679425286276) (lf 82472499068936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1826975) (lf 135253084520516) (lf 1826975) (lf 1826975))) (node (node (lf 1187857) (lf 3424599) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 109961766567966) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1099008060578168840) (lf 1663115) (lf 1663115)) (node (lf 6912794663) (lf 8781541981979301953572) (lf 6912794663) (lf 6912794663))) (node (node (lf 84023517438318590189256710) (lf 774708756306296856) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 134702591025317) (lf 7896107283534492270646) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 129751902421006) (lf 16174948557) (lf 16174948557)) (node (lf 16175194287) (lf 8560226106682844512324) (lf 16175194287) (lf 16175194287)))) (node (node (node (lf 13355835527) (lf 1720439936224313406) (lf 13355835527) (lf 13355835527)) (node (lf 86441664369572064459407374) (lf 8855121781696298680336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564843) (lf 891802896575283236) (lf 1564843) (lf 1564843)) (node (lf 6510288969) (lf 7674674279463350894614) (lf 6510288969) (lf 6510288969))) (node (node (lf 112709673787531) (lf 3260711) (lf 112709673787531) (lf 112709673787531)) (node (lf 128104447402149) (lf 7896026202248525037592) (lf 128104447402149) (lf 128104447402149)) (node (lf 48933166964805) (lf 17180983304) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153045214564942032) (lf 17181573200) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 14026940557) (lf 3178857) (lf 14026940557) (lf 14026940557)) (node (lf 96218744414351) (lf 7896026211044618059816) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 114358605185036) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129453998121) (lf 1153056755543883812) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 118208171532423) (lf 10469531676) (lf 118208171532423) (lf 118208171532423)) (node (lf 65424767508519) (lf 8855401035659521736776) (lf 65424767508519) (lf 65424767508519)) (node (lf 132505178546321) (lf 82473304375316) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074449) (lf 7969930297422576746566) (lf 132507192074449) (lf 132507192074449))))) (node (node (node (node (lf 1335435) (lf 16577880275) (lf 1098997070293565520) (lf 1335435)) (node (lf 10330573028832560988180) (lf 1080956280485314600) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135801968418967) (lf 1130533257969762312) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 7969741118750436147220) (lf 48934106488855) (lf 48934106488855))) (node (node (lf 84122371432583) (lf 3547567) (lf 84122371432583) (lf 84122371432583)) (node (lf 88255274414891845003001860) (lf 8264925050528321617936) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 1130531062973005892) (lf 1564735) (lf 1564735)) (node (lf 1810635) (lf 135250937036836) (lf 1810635) (lf 1810635))) (node (node (lf 1171471) (lf 3506491) (lf 1171471) (lf 1171471)) (node (lf 3020251147) (lf 7527028272577902870556) (lf 3020251147) (lf 3020251147)) (node (lf 119310502125765) (lf 7305793433487435923464) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990851) (lf 17181884534) (lf 1990851) (lf 1990851))) (node (node (lf 3556974613) (lf 3424633) (lf 3556974613) (lf 3556974613)) (node (lf 131952939434128) (lf 117659287601196) (lf 131952939434128) (lf 131952939434128)) (node (lf 16040730767) (lf 7231952416195958210572) (lf 16040730767) (lf 16040730767)) (node (lf 7584194637) (lf 1153030368606601272) (lf 7584194637) (lf 7584194637)))) (node (node (node (lf 9463472261) (lf 7986667575) (lf 1108019663248212056) (lf 9463472261)) (node (lf 7969822186296669536392) (lf 13422362691) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638497305) (lf 16845684774) (lf 31339638497305) (lf 31339638497305)) (node (lf 135804250415255) (lf 8560262109091584475156) (lf 135804250415255) (lf 135804250415255))) (node (node (lf 7379382255801213173892) (lf 3490067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 88859811084653856798556166) (lf 8265105194513416765456) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 76974940848136) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 129754720993336) (lf 1826911) (lf 1826911))) (node (node (lf 9731956871) (lf 3391821) (lf 9731956871) (lf 9731956871)) (node (lf 11068532857727317475340) (lf 123155772080156) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 119311039013001) (lf 8560226073697495678984) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 1098979475154468900) (lf 15906676901) (lf 15906676901))) (node (node (lf 810733704834072708) (lf 3441023) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11363464596172608782372) (lf 100067638165556) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 53331750395921) (lf 8560262104693537964044) (lf 53331750395921) (lf 53331750395921)) (node (lf 1080994218401956012) (lf 1099009163311038520) (lf 1080994218401956012) (lf 1080994218401956012)))) (node (node (node (lf 1543626759) (lf 206715166064696) (lf 1543626759) (lf 1543626759)) (node (lf 103914386137229) (lf 1080973872671359048) (lf 103914386137229) (lf 103914386137229)) (node (lf 499755) (lf 1999003) (lf 499755) (lf 499755)) (node (lf 5973401625) (lf 16375791638) (lf 5973401625) (lf 5973401625))) (node (node (lf 24740152582149) (lf 3440927) (lf 24740152582149) (lf 24740152582149)) (node (lf 31338833174537) (lf 8264898033328603856920) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027664485213765386246) (lf 90169080578056) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 193520556818512) (lf 127556637229126) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 44531361882121) (lf 3440987) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142112669538808283150) (lf 131951999451166) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 59928551710789) (lf 78074720927756) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 8707836070477622345764) (lf 15638257831) (lf 15638257831))) (node (node (lf 100615582834835) (lf 10201096216) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702322458773) (lf 112163608428616) (lf 134702322458773) (lf 134702322458773)) (node (lf 14027399313) (lf 17181032462) (lf 14027399313) (lf 14027399313)) (node (lf 62129856946257) (lf 1153035866970128452) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 7305658333200028598407) (lf 17248944352) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 999903581552459926) (lf 6715317483540607893520) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1466523) (lf 1044925283906158628) (lf 1466523) (lf 1466523)) (node (lf 123709622509769) (lf 1153040261929697302) (lf 123709622509769) (lf 123709622509769))) (node (node (lf 86321394720901) (lf 3375405) (lf 86321394720901) (lf 86321394720901)) (node (lf 101716168335497) (lf 117657945423896) (lf 101716168335497) (lf 101716168335497)) (node (lf 57729796874311) (lf 8560027915313891016712) (lf 57729796874311) (lf 57729796874311)) (node (lf 876645) (lf 16376332376) (lf 876645) (lf 876645))) (node (node (lf 1543675923) (lf 3342697) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959233624260750) (lf 123156577386536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912724033677) (lf 130851279847436) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 1153022670817132582) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7895918115861830975622) (lf 918841536836894748) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 65424633258007) (lf 1130480481410842632) (lf 65424633258007) (lf 65424633258007)) (node (lf 712787) (lf 101165002326036) (lf 712787) (lf 712787)) (node (lf 141303419347177) (lf 9076734941847163109446) (lf 141303419347177) (lf 141303419347177)))))))
set_option maxRecDepth 524288 in
private def p37250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bda8c6c5330e6e1e0a8c5c4931729462601f80bd002a045a102c2051bfe086475d4205842e08747034201840a005c1005187a30e462474b82e51d79462617482eb1d19461e6768ce305ce337a8c2c28b00920ab2417c44515d520a62a885aa842b08547038ebb041a396210ac8291bfe08546fb48298436083c72947c3905e1c2c41447bf8f861c243df518381ce441c3d48341230326cc480c995120103562d885a901aa0552482c925120945fe18e8362a2fb1d1415a517b819e044a238c819104d0a06238846b0da20a02209c149004d1036209840d090d0b5625784b105a945e62568424a2ef06140ff51758e0e45ce38487d892ff248c4bf501f910e25da7d3cfa7204d0a76142803506720a727d3d01f10aa3e9a8b8c0cf02a945be36986b69097033c08b4847908e1c4c4255093849e424c35b516d851a45ae3b482d4a2d31ae488851658d3645928b3c6cf0de6459634f85a88df712f435c84d884ff1b5c13f46f98df61a6c37c492188d224944905163880a26fc489c9a11225458625e874109b1431625890c484d30934134515f8da21bca8aec0cf0229456e1478327004d44de02e9136a2b30fdc16049319146221e443893109c1455e00c8722a2ab1d5c270c4b709c1134625e84d0a07f3f0c42a903ea2a708c422c5151896e01a4271514f8752121a8a6c22d2205452e02781b8a2930b048a3c8f1114545160c686350c15450e36785aaa2830bfc3b2806f05a144fe04b88e991d244f64d488a4a27723c44bb5139a242251289bc4b709c2025c89ac931134e228a899c60f137326e44dd894aa263146427f8c16986732641de8c32a25f183c896c9b1129f26844a7512b897a14e4894c04509ad449e3f7887aa24b1d643c249ad887a2f3244bc9ad112e259436e51238ef22e024cfc9b110b6226644c899e899312d426444dd896e1372890c9a71261447e1fb8b74a23b0a1414e511b80da02fa88cc48f10cd445e25a87290a16132288ac5510b19444e39d8824a2231b3c379510f877a1cac01c829ea21b0c940698154823b06140dc41198232003408e5077895e41da885c2470946072c1395109906e21ba883c493220b1ea44355069849e09fa185c79f20d107063648247039a09c4315895711bd06ee0dd800f0381031e14580430e860f5c18582b2818b031c00580c4a20701b40625101809e134a87fc6070b361932445c8a51113002444588888aeb03442ba8116a1f31b7c877c87521db417c4b148cd9342233286dc73709a1395e146841506020b4a042c05900b6017402b8055010a373c72a8ea506de0a3487e8edf1cae1da477388511d6e0be420a82cc9caf43f476f828d21f20b5475b842310a23b9a043c72b053902160af805900ae021472b859b1b8902160af805b00ae01540428dd11d4e0dbc3b590fd218643e477684231d72214477a4085810a020c043805b00ae0154876876b21b643e4877859b21fa43fc6ea50ef8ed643e486d836f21de43fe6e988551b9543e614690fea1b712fc86d50ef851a1dac1b78dd50a4e0bf487790f8a1ff0be420a82d2a1df43bc16950fd851a1d7c17e82d086ef034c1bb8154a1f71cd43c250f9897e149c3ae84f0a1ef0ea421350f5809e06f2879d0f31f423e8c4278fa8a1e743cc80d8853205143ce42a8851204143c6198839aa1df07b456e50ed8b363722875c57b0d6d43a625e828b00a2009a873c73d0b061342460c9a9118126164d38984a1cb1d1402884d4a0eb203483a50e3935223a2870c8191091437e1c485faa1bb0ed422950db8c7a149427848ef8c76212244ac89511dd436601380d784a6035a4b6c36d06ce121a472c6b90aa217542c6489f91ca1b7c44f896ca19b007410348dba19a236a86bc26b0d42121a86ac76905a5434e14682d4a1a306140fe50cf8bce1bca46bc6bb11ad43364dd8962a1971c6441350c98b3e169c76d50c7a16e1b7a862c6d7049e054c14050c3851a1dac16a48af933222ba4c0c9991301430640c8824a17f26a449450bd8ed60b4a85dc981133224aa4a9c9bb12a542e64688964a16f41944b250b592a626ec4d5495992d625624abc89912ad24564ac896b122924b6496896111d9416e35e905aa167079c12050b1925226a44bc50af89522eba856c48f10d142ae3ca87ba931f263c3f350a98eb61e0a3c6c70710891e2e3c587070f19429e7618eff10aa3c1a852c89d1369264e3b088448fd31fa44c7c9b91376263a44dc89b1325428e2489084a143417c4d5509f937a419484ec48d10d1426e217847d06fd42660868268a12f0a3c1488486a12b154c35b490f85ba3a7a450c8a1121e1012468c9af11a1424e0c6827ea123130426186b6a11f1974846c5ff0c25422e33a8ebaa11317fc3155087821e0aa41ab5067a0ce1faa842c7a110d5420e1d49081864a125c243425b848a096a83fc4990362099a83ec49706ae0a8c1ce507b84d2099424c81bca0f3112c1205077849e079413f507586260e72839c74109ad41c647388f1934e23c24b7c88712de1c12837c44b014607a4120490b932a242a483c9bb120d41b60c28026a0d7093c14050698fce21ac833c99120cb26bc4d650639376236a830c9c311c725ac471505f937626e282ec70512ee269c4b7505b849a044446bc49b04d1227644e88d684cf093413350598176090a82bc5550b51) (ReplayFast.packedGroup 6 0x1c164ba8704923b25cc382469992be1a6248dc95b0d3124664ae869888d3247c23448bf923611a2455c91d08d1223e48c8468830722fc0c140cd91560332004c88f001122364468008910b2214004489191220022449c893001146f639d91bca413018c90451d3846a474a95ac6bb22bd468e03d91a2a33308dc8cc51e780d2479a216c4bf08590b5614682d4a2fb0a2c8be429d8e5e0a728a2c4c3228945560349154a21f0b9c8875101897a4402873c4bd21cd436e25e90da86ef01d41bb48d7849a235a0c8c2510321208e4308822865f0a3c19742d1851a0b42167c28d059d098e126826284cb0934132426b849a09aa15ac28b05690ace14582b2855f0a2c15742b185160ac2166c28d0599134e25e84d289b312f426c479990c61e62278c4bf09e10ece14883b28c17130c30542ad85160ab213ec24f04f90a0e127828284f7093c13d52b3892a21a226ac4bd09a9108e03c8422a4af1d9c92b4e5780f2395a908c0752421430e03e90c2a1cb12f487252b180c601a46f052af8afe1352881c2fb02da440a956c1dd004d4aae17d816d01814aa618892a782e602f2952c137004d4a8e115831122054a86037828d05f60dbc168529f8d3e16ba94ec7410ca54a6e188816d01794a660b691daa52f14b425f863b08594a5634d920f8d3e16aa8a0c73d241d420e1ce9081073d0dee368868c86f312b484142d385fe01bc14691410eca0de41bd82d2a5270ed40de529180de0bfc8fa48fb924623ea947c31108b148661709218a51b1a74325528b819604ba944c5530b210b4e16992878816121a942c155072a45c41ce80d3250720141ab52818aa2164293fc761108544ee89d877aa4fb011429c91aca1f31d2480f50d58d8643e2211c28d0846435293dd1c10ef549e64448932a4ef1ab432a5275851a105c3b482cea4e71b5c938c5510b5149be14682d305a2102c4b651f5851a47d24a6c9af1299496e17c925aa4bb12dc92e526d83121ada85ec28d00fa1dac17c90bd05a2102c4b683d30f8549ae143835d057d0b0614382c0a4330a1c3a59218a4d30be420a8456a3cb0a1c904835d23c924c63a48930a4cf056404b516b80f20a34211916aa4cb1cec86052638e92138237fc6ff0ef5496e146925aa4c300b410c8098a4bf052c013525d8c3e138a92dc415217947d63b491f492ff22a44bf877aa49b05fc10781d8a41708c492646478c8e482a8d0c07b234149662d286b6a4af12fc03d864909e123de03288f6a4ab0c5492951f1862a47c2929c7f90f0d16c63fc85ad8b5a1a9c2d8525184da07fa459c9a7116526264cc8988a49f08cc926c041018526363e888fb124626328a4c7372291135e25e804b09ad492e0648130a49318fc34549179376245c234524784121a2a8fbc75d23ed49163888784a487475c0bd5241892e0fa291fc819108548f69109208a47748d404a52258c3e489291cc7330f2a1fb43de52378dfa138291ac8a9124624ec26fc4b709bd489625b82df0eae4894919c3f523cd48c6119922f808202fa8f0c06923c2479a916c28d217948ae11280c2a453010405e51df80d2477a8f0d1e111f5489e25e84d6a44b473c271522389c2488609888b71269487e3ad8784a3f31ab4353864a925324a44d4806923f148763af83030a7647f2461c9a71185486e38086fd24330fd4160520f897a012c90751dfa3be473c3aa51e380ba478c04c52178aa216ba3aac2870ea948563c887aa84ff09fc8b8521382fe07628d0c75d097e14ac8d0521186de43f28d8c7150e2e009a201c4b7080646c48f391cfa39e24e2907c58709a948362c285790d6d47de39b91f6a417190435b52098e9e1382903c2fd240b20043c252038a421e1a4b8c9a912e21c12900c28d05a547fe3ae852123fb1cdc3c451fb87b220aa8fcc93322a945668f180948eab1d548ac409d8f2a1ef204dc09b000202728fbc5210f0547d620b82d2a29312f48a451f3a2521ee28f8c7f90f1547be46888dca27b44f449451ed84be06fa8a4c04f229147ae3af82fd23d3202c3c251e7850e1d5c1604e578ebe395a8a4c53709ad264e143821107ea452404d47198eae0a1c25b8993108e1c6430b87d909c60d648f2c939239e0afa8f1c8a923c3248c49d9154a3bf12dc3a9861d09c547761b890fca3b708dc18880c4a3b30fb422b50738016006c83951d786a20d1c24351d5a17e24ca8e9c00b002e47461ec81bca39f258447c51cd8d4e162a443c887124d472e3b091c99326471e38c87d8a38b0d4c2c381168c7318e431ac6350d6d470e47d87910fba248c4c687d0a38344844bb51bf86a2097c8bd51bd8f7644a638c88248ca712fc29191288ca319443528652a3771a3c2738688a3731d0489551b7897a41ca4c5c403131546d625b84e303ae46ce4638936a3631d4c31284e2a35f0264453c961114d46b6116806d018510b63b3807109e110ae2158475085946ae01f8169109546a639a8788a21f0a14887498b850e262a8d3c2030402003c0a180bea34b23d445bc999116d468e38f8713234318f4278519f801e002c0fe519d801607fa8cdc28705be0afc8a3809893171d2c03282c091ef0a1c0bf820d07ea0b040ec88f7118f262c4635199862e465e2a180c487d7178c88843e787d611b41f351958da6139c32551938d9a1bca85ec07d217946462f0918f8d9e)) (q (ReplayFast.packedGroup 6 0x2964994c0cb25e1278602f89e11d1635b474d930d01960d7445ac8b502614c9e56e8b85039a2d12965cadd170a073c5ba4e71862210b496546ff9cde3994738806106ba1f8415f88f511e226244bb86ff0fa14c96235842e911b22340985323808a4c8639b84d4a5b71f5c2d64ab7954a1a2c55b52d98d4e1bda960c74b0eae3d4a7a4c70722552eee3ad8788956f3a4c9608071236a4b62552cab725b63d24552837b17764c6e8f885ac977700fc5dd8173260f01bc17d80c0977708dc9834ab79b8e4b6c7a48aa506f605cc74985ad23364bbc55b931b02524c245dd8bf50fae17245fb531f90aa37a298ec4af04f54c6e9848b60a6330fd48f052db80e210b48da92db046e4b2e9658e8ca62f16bc2a8931581a20452988c3ab03214b6e03891b5085a4b6a7a4ce931e924c4498a8e92a6071fd43c151d1860601bc0604f49a3a23d24552803f09a620a43678686a5ab0ebc0c851d19e922a9401f8e9325ea47427a4caa5007e4b52739c6bd04c92a966b68e9306f64c0c7a48237262e4bb45528e8f1ce6158c74992ed0b5a4a543ac9115156a02d48d48e9c9ce735b474993031e924bb41bd8237262e2a9474785631ce54bc697892d09ce73a4c97685ad252a445455a80b5013e3a3474b8b8324aa0b847454aa580e210b48da91bf085639cc7468e97154a3a2a506c12f141a223298bd311262b3a4427a8e8ea62301c48da8e8f0a163a5a446c8b711194c1635386f29e933d2498887351d39221e01b92d10e92221a967c2fb00de4952912c74900c600dc44392d09e9348941188e9325da4b3c9818f4906f616b455b8e8d016a027c92a93051d1548969819224a627247c49552cfa60610b49674aa587ea0b845ba80b5154939ce7378e6710a239ca967d22504624b3a912ce95259a37ea7a4d22500e246d47a48f470a163d72988d2f925e5436613e86a521b135a66b4861f1b1d4c3e368827ca61b01841438dfb1ada393c0bf80332617032c4444ab7956e4c267488e950c3e393a981d2df26054c1e7458e8d260b4c141fa8e4ea60b4c141708e96a60b47847485303808a4a5491384d326031cf494052ff9d2e215474652fd9e6e3d741708f26a5bf011496ac07125bd4b2696492d4a5f7202c3c552f980e246d297bc7590b594bd639b9226a1b309ec13e847508ee1a9c0c890d8a5e725a42d645538aa6035a84dc4ad21354bbe36b827ca46f0fd41fb8e72a437158c2645183a46e13221bdc37b25dd2ae639987ed0f0d0dee1bd806d243646d48c1803f15723a4a1bdc06d243646d48c18045001e3a4c912822d03fe080c257837b20d54bc64428926a437486c977c06d23064b5e0079206a4374b5c7499183001e011401f921b157308b40548ab925db371c0ad8d6c95732adc8cd8ab90cb23a5296bd183001e01b49039257045608b4967d2c725ad486e0368f49259e495c8df9207045608b479b921b1eb94bae85892e2a5d33ccc2b18d88a59f4b3c7a9850b1e893d2628a85091e914b9e367868ca5cb155c2d752e38e521dea970c76309e14b7e2788707244d4b7689c85d0a307460c03692dd018608ac74652dd86223a3296dce971d2a213c74f52d99d2e145474a52d79e6e4b567a0884f1e714b4e8e791e68847108c74552d18ac6445a967c4ff09ea3d228c1c06d2306030c8d68225258e46d42d68759259e1e1c3fa8ea0a59f37ec74a8737259b18347475183862a460a955d2ab22a9460e8c1806d258e08b405f92cd00da0bec0b98dc7240e3a447458d6d00c605f40c284b7050e45540658dfb126600cc44452cda4ae4b2e74b88511d3d4b2642988551ed54b1e74a88551d2d4b160c29206a307460c116868aa5871a9435685aaa307460c74952c19d2a13f4748518385ae0c5417d91d124ae460c28a8e96a57f1fec1cb52bd81e6009a95dc4af25731b4483552b78d76126413452af8d7609928e8d1d11ea213fc7ae52ab927623ec15f52a98fea1e2a94dd1110d9e4a7a937c5ad24ab0dc4919c76505a148969128f5109ea3d1a912c50909fa3d1290dcf2705c2460a907c6cf1051460e6f48f5d1e4e3d9403091830ea9481e0ff8203095e479636b906aa3071d2c03088f91272460c7a884ff09c1474628a84fd1ea546fe3b584f0a36b1d7427851a7825622228cdd1110d9e483a8c1d25710a23d9238cc7610e31442639d87b8a1330be4937507b80ce46d24ddc073234d26be02d919a93270b7c4c949a9849a41ea4d3c74f23c9268603492249333124c8c14997897a4aba4cac075255525d601f92a892e701ac94d496b846a47424b4c75924a92586032921a92bf1ccc903495d82d646fa201c0690805256e0349232810f0a1404349498d8e4422137c24704dd09d61238274924b1af484c429b850a0a6a150c28505410a661428298853f0a1414f425d848a097212bc24504ad0966122825884ef091c13b4273848e09ca138c24704e10b0e14382c285770a1c15d44e3896e138a15fc287057d0af614382bc89cb12dc27248d9924a236245ec9251179060e4b58182928725ac4b4492392d6250a449c923112522a649188a891232584448493992c224e2458c961116103364ca80cc928326544a048bb932a22ea486c9a1121924664d78918911f26bc447493f935e24fa48dc9bb1235247e4cc8948915b26a44564885934e221240bc997102d) (q (ReplayFast.packedGroup 6 0x1d5c8aa8933126a24ec45b88fb16c21d5429c8d8b02fa4a2a3aacab7160a4bf2201c4031e4a14b4793440383b602cc036828700c2100c2968bf71ea5100e03082871eba28346c741db83b614b43aa41db9ea2148c7a340b389e608b41158f5d1e4e4bf479b874b00c221447b18f6503b63d844d3835d0fc23d4415f852311e202cc7a3437b9b1a100c0038657098a151474b884f1d3e0dec74e4a998cba2a626c6c4db1d2e213c552caa50b59100e74780070a463d4c42784031eb517368aa91390b9936263fc91249ad33a646b0c353231131f6399878494b301b452c417da17e0184143826d03fe08048bb817d07da0b0c095888918fa362c01d8d6098fb27840198e1898f71fec1ce4bf7941a3632582c06d045625d46c780cb025e09b40ff917702fa2c1470d4b6180da283c6c880cb025e09b40ff917702fa3874582c03311252a9674f81db1d3929ce0329218941b12d406589e1006e28344934a59a5ae02f2507c03f254d28364598885025e05f492849c59d1a486472740a7862a029a3aac5391e89100e7ac81db0b590dee3b3923e816725dc97140a7800e0b5c2798311014e02cc7948f3926323d4c2968f5d25921d9c91f8f688167029c18882d7000e13cc1bd8de11bc60fd48f080b31bcd0dee0538311000e3a4c1bd8f2108061d24792852d14b1100e1888f2108063c8c394805f05ae13cc42a88511e4e3cbc796852d10323c9493f8f2b0e3313843f0927a880714e452c437b86220b5c279871906f61d5479a840323c23d041f688468eab14b479b92c90ece48fc79f437b8e96017c16b84f324320fd447c88f1127225dc8aa88550eaa14b47a292e310a21f847ad837b1ead1d565078f468e33017c18882d709e6148c29c87191e6a100c4d391e11e823cf41f6876121c23cfa38cc05f243223e449c915510aa3d42053c311000e0b5c2798e93014e37846f58de30e9602cc6f392b110a247841f6901f141a1f845fb46ff92ee16268909154816714b498f40a786220b5c00384f31d26029c7378e651cce01843a585891cd645548f086ff22420fb491b897701661c6473440b38a7202ca2c4ce6f0622399c29680b390aa39b2053c311000e029c05d80b901660b5c27989c50b1229cc3aa8c8118fe3d4c7948f3900c645544d392c123c224ec7b383ed07ee23ec10182011ed60afc00e818d0ec22a923aac2d71d261d547928f211e46018c3a484e1224225dc97187e110a23cac79781db1e591d5616b8e9325821d5479a8f3322aa1ca48f0893322420fb485f897704064b8c00e81850fc6385c79d803b06a631ea3aac06105ae3a4c58282c1057e1d541f6835d16c131ee2648559022d2d865b09155224225dc5fb92e3108e3d3a5fbce930fc6211c7bb8f73224e3dba5b0c8471eb52c1647c88f1127225dc8aa8f4525c621443f18f5b1eaa49947ac4a738b1227141888007014e02ec05c80b305ae13cc29c8a73190231fc7a98f291e723d7403191df22aa269c96091e11ed624ec7b383ed0ec223ec1018201057e00740c68aa586b24a5436b88290d6e045c3cb838f0fb129ce18880a7017602e405982d709e63a4c5528f351e421d248aa91e122420fb44bb8203003a47145398f3a954b14e452c8539014e02ec05c80b305ae13cc74992c110aa3d448aa91e122420fb44bb8203003a47147af8a738e4e1f8c3bd4589938a0c4400380a7017602e405984f30a5a148c2c492c51e6e3ccc3068e168b130b5c74985891d2e3a2c03088551e8e10f4507458985ae3a4c74b858914b321547934589850e01843a588551e8e12d43948a0f07da080c100801d02fa06140c686d71c3600ec52c84c9124e24ac4788885123e162409182be8b1331f463d8a730aa21adc2c485cf0fc63d7a52cc5590ac2045c1a98f5e941f21447b2874b058223c47b1897710324b8c93f87e11ec127161888007014e02ec16b84f31d2627145528b0516c22fdc5078f25244a3c8a507c28714b2283c25a8f4497ef36346c38d8b00c61d248aa89a723c244846ca885107da25dc6cb8719a5c61f6c38c4a0f819601849608a591e8a00dc5074b6189e60b5c05d8aa50a72215455b4b059e6a3c8452c8d88956f3d447938a591b1d2a967a98f291b22296603080cb02b645548f0893507da22dc100826d025d27161888007014e02ec05c8e930a5a148c4e24a0f93c2249c4788885058205f41f68202938b27149628dfb1d1a271e10d8e94938b4bb490389c5138e05f40c28e8f141e38546b08e1d00c2032c01b92f0941f3a3c4e289c700764b347938d8f1eba01849944a0da5c621546f28ded237237a2003c00700de28348df926e941b0bec00349e1806e4b421bdcf5903b7206493f4007800e4be498d41c7839e138a003cdc71d163a4c1bd8aa5156e071c50680c502ae283c4f081731d22296402f9155126a24dc45b88c7160a04bc099800701960ae40ed868b1ad12c1655b8e9322aa24d448f8e97039a35b42d687750b9e2fdc2b287f31d312966582861f1d2e3a2c74a9155126a1a3448f87750db21742507c37b1c9d28360e38ab706f60c4416b8e4f1d223a2c98c8e8c838f2adc552837b1d2601c49708e71018a030c0ab8029008a00fc02081c693c34b2c98e9326838f4bbc727805f13c229645b08a0f038e28340658d6c94b3017c74b8e8b038a07346b68e8f050e) (ReplayFast.packedGroup 6 0x41a2042c099010a026a965c74b00b6244416083a1094222ae1b1890b11554b2689b92938b824a4a3fbc7f70f0d4b0639c8784a56314dc91352a782ae44da2e8c0750ba147b602391ed037e425c95e51a7922e23fc1a0470380920ac20eac8a3118623c445282871cce0fd40bf87030576469c0ea52a5877a0a62949c929099144e60269138928f1cc44a35291903a0eca8f6c04723d936663a280511b314a2e1688379240149fe026874307be0aca93dc58524f3012c269526f8a3e489a933c74500a21362932c03101314976015805724cd49660c283d5037949462989226a46f18f428f91bea4670c141eb82b2a44b00ac3a3815f12ff1f844bf8096a4371d140289226a43316548f5c6370c621ada506c04b1419477e1ae8910a3b3087404d51d385f20e7a38cc7470e31265e39b8533132d47060288de0a337013c8db49978096265a8c1c521244d378617b8de0a28f168c92c5139861a1ce488bc3d50565438639a8782a0f71cc42644f518ea200ac0ac8f50a03f1cc490d4f6f8e9e3dba7b9c80d0a661e1a7b7c02b02be44da7b5c80d0f153d9e3ae87869ecb0ea42144f6389e61e2a7b0c751057d3d7e2c488a29eb71cdc29b87889eb310ac7abc3f516e93d5603e90989ea71d4402d815d1ea30d7404b9147057d3d3e0bb880d073d3d3629e878a9e971d747a2c52b0f1104c6065835d02613cf603c8de09e77104422b4f359e66426438382b305620f141a2896d090e103c1664f3386960f3c1564f2f8ed60b42795c345090d0dce1b990749e4b00ac0ac8f2380ae482489a80949ce301bc0614e6f845a446a736c4c921621dea735c03b077a0a7a734c54300860c3c8d64e6780ca0fd41604e658e860aca727c3a9095a10a270ec69b0c9d386e084858e9c3307840c84e1780da08ac0614e15861e010c0378de09bdb1ce41584deb8e6e194a6f4c6a50de5379e2c488e68dff1bfc3bd4de58eb24c0a6f1d1c109c537863af87391b33480416882b306f20ac26cbc7450565365640687869b27011429a80c09b231d141584d8fa59e16b26c6c04509a5362e1a682b09b0f01b411580bc9ad312dc93c855a98ef010c1564893912624ec2724c398da6485a5fbd0e3086e0a7a5b0c06f05f602f2582d0e3053d2afe038852f01812ade36b9068954b011429d80c0953306c424c8a598d7a099a506c57f09a5271601e872b0ef625e485f90e3099244742ac83312355251e01e9293053d24463a582e3057d0ee645288a321c623c414f911d057e0b0424583b9063a128444789110809251636c88808b27016c17192608b1f163c34f8592910f1dac0a282d08d5744542a8869b0b510df61be876521a5186e0c292a522ed17461be92328b9f009c0f781548b634bac4f041d582fe08340ea455b80ce4972001c0031b8d0dee01b85630b9e251c4a290bf2242460a196c18521e905f61d483e082671da41684007865a1c8a001c003000e3a4c099837b02fa3a74750873523d505f603184f325223a7c3a984e1126642fc17f806f1d2e05f474a8539046e3a3c4f08a0f1ad90dee09984db0006001c746837b0a863a544298aa486f73a3474b88511d3e0dec74e42ef8d561ad42d542d3a3aa48220edc7110f7104ce001800705de076c2ad84c50eda04cc63b8c790a8a16c411b82ff1eb216b416983d308b116c679a88511eb63d641bdc769247d0bbe177837b1d21156e2ad8f530a863d422adc52d0a5e3d72099c133000d05f60be8e96880727842b180b286f7001c2978e9685df000c3b6817da5fe213c9488e9e826714b474a40a78eb21ccc3f687848007371c74580070006150c74a8403000e13cc7498133000614ec05382ef02e619b40ab9155127623ec49a891f116e1d5c03085cd0ba21f6c0be837b0ac615846c98733224a36541ae91d905850dee0308d8b019615940988f4b06ba1ccc8928f4c82fb3a3c97485630ac205f2177c403000e04cc001852f0a86029c52c837b05de4c242d88e930cea2c3c8cd85c916190bbe52c80070a7614bc2a1876d09e602041778e8e8807001c00185431d2a001c05b820909e604cc8aa89330eae12dc0308287000614ec29785430eda029c0408403045608c474782ef1bf6393c984817f00762224090907a85df10c41778663155d0bbe74985cd1532156c17788fd110e187c30d86191872246a443d19b157d100e00380030a5e029c1bdc5b1154a214c79f85ad0e6a44920becd9310a61ccc90f8d968267001c001852f1d21000e053800706f6000c099817d1d163a5474b80070a7213cc7499155127623ec4998063096e100c0ab92ed1d1e393c443803f141e486400b8e8d12d63a72201c0070a7213cc7499155126642fc74789e1080605cc6b64403800e13cc8aa89330a723a3c25b84031d1a271402080bd23a63a724e2ce93110f42fc9868dfb0076445c2ac85611ad11d562b0911688070b848f0843d14d105f6745806309e6455449d88fb1d2a08dc4e28e968267001c099852d1d2104ce1bd8e9481674c4c2e7400386f6029c00384f31d2601b40598a0f25da100c031875500063ca44438d868007001c26280631d2612dc0368a0f25da13cc143875722aa24cc49a893b217e22dc47d8b6102fa2834097813300060d7488b8d950ac2364c8938d988eab1d5479385391e451d5603184db096e01b450784f3050e)))) (q (q (ReplayFast.packedGroup 6 0x3d9e40087331ecd518e128825328c54f661a793d8a4671d0c9195481924e0d6447882bea8ff1ce440683090f0d23a6474910ea8b31d04a2c547da0e24472270c4fb09c13d3640683131e9951ee1288253051a01f401354798a42379289fc731007a44fc88e458b8d6a093435182530232044c025858a81370bac108809aa8ef0b6c04b54758ea21f8428582dd0b6151ce20a82cca8e31b2c13a546f8e4e0b8c3bd546d900a31aaa35c49510d53cbe03e8f2ea44b146439582e9244951a6365938120c2442a7b7c5011edd519e3998786934314144d054658426187c97f54638e1a1c3c0135461897e16a2546ca7b152e03b4546545f8ebe1e12a2ec1971111516e41893478d964d1aa2cc53109a10c063af83010f09515e39987bd0e221e0a15ac04d0569515639e9454a89f14c4a27522380c6488aa2ac57d0139138e02e84e2a8a70f7c0df545184a209340dc544b8e7a512aa27c57d09a15136128824f0c7a07faa25c57d09a9511e02e82e5288d512616f9447843a02628d8c25104a646c244ac7110f811c1644a8704a88b0fdc5b5544384a211e423f824f03fe081c1178426a87b50f414e544180b2082c049543f81661322a1ec8ed114e021246dc6c511b5484e30b83ed00b2082c909543b8ebe0b42a1cc63b085150de3a49136a86b07341384d998ed601f46cc543387ae0aba3d8c0ed04b91eb63d687b10e454b6e2ee84e702a64b6a3cbc8630f2e1adaa18c1f103ee009a15ac3df056950be25e84c10b154176361939f21da1b723d3c7a70f3a4172a16c4af0daa07e4834542b8e261c1c4155429895e079413d54278daa079c13e54258daa079c8345423895e07d413d5421a82642e436e541fa82642e436f541d811e059aa0dc10d04d5506635686a70c9d236e13a834391b61b7219fc34308be0cfaa0bd05f20c612ac9ef82750f8a047c2d952778da649dc2d954158bae485aa09c49101c609723f8cfd71a7e13ec7fc409d8fe20272a08c50d0a163552a07cfdf1a5a14647f6540d827e13bc2d6505da0ba1deaa05d1eb0b5550262ff865f0c25441698c9104a75f1a6c34f93aea80f176488a50cb8e76432c3dd540580ee195215ac74305694f6e24c93daa80701dc2785401a69a441a9ffc5e110f54ff641b93aaa7f74d544aa53f98d7641fa9fbc83917990efe24987a110ce26c44d9890d12020efa9fac10704c94fce3b482cea7e30c744cc53ef8c0e06429f6c4ef10514fae02080c0a7d301d416653e7863a1e8c0768340a7cb0c7415c8360a7c7495c8df8426a74b4e944d853e18f964f7e25586cb10e90f0e245829308820f0a9eec55701ad4f6e0d88262931f16f44c753d98e7e0ac29ebc491265e23644db9104a38f1c4c8e353d58d760faa9e9c31d234d207e40f860aa7a3105403c90d0a79f267c95953cd90b64cdc43953bf81b24efa9e5c6bb26b54f2603c82cca78f1cfc15753c592164f0e15c835ea7831aec8c84467a20a429412b43bf85260cf423383bea77f064c13153bd8f9621c29ddc6570485240e481889d04ad4ee633686daa76f19d442d53b58cda184a9d9c31d06814ec62a8858aa75f17943eb81450b5d4eb632e885aa75717fc32e862aa7531f0c7e253a78d9a1bda9d2c94f0c254e3e2ab938ea7470b2c8bc53a1912224723d9c7c320811ebe3d987af0e454db6363936c932326dc959493f92b218aa3f3c98f0fce1a4c49f8990a73f1b0c998539d8936041413181a9035e4c4c34f809f004e456c0b680d6a73717fc32e88370c2626e443953998d9212ac41b932ba6564aca9cbc5ef0d721bca9c8c10127214e5615183e0a7271f2c43a539181ea009a9c7c13b01ad4e361d483e4a7171a9c2c85389a142219a9c3c87b0df14e1639e9226a70720c40e1842aa7031b2c998532790b64c9c434537d8d764df29bfc79f0ad14df646b8267008e03e40d48026a6f70e841e0c48f07814de63b282cea6ef1aec1334859907221cc99b8858a6eb1b3c9b9c5e10de54dae24d936aa6e323644a8536f8bf21be29b6c83710e54dae35d9312a6d326ac85643c1878224349b3c9b110d14d963ba87eaa6c7419c432536185460f8a9afc10504c54d762f186f897af20e45eb535b8bc6463a9acc6cd0d021bd29abc9bd26ab419495953538d0244429a8c77510b14d3e3e5898e86171704185534d936a250c36d498f931e21d249fc93f0ad94d2e3689076a303460419e532d89624cb29a4c6630dc14d1e255887320c209d29a2d05f10e54d0e0cc825aa68326f499fd0652159467e8cf91aca67b1a44307533ba14221a299cc85b266f22644df5335929e183a999c83f10e54cc6252883910e54cbe24580ed034a095a996c14125714cae8508872a6531d7c1675327913226c24acc9591385248e49189b4a63f1d0c157531b9362226442f5319936625042b65313820a09a2465c8d111954c3602682aca61312ac13b88732607070c41884289ceb1ce41574d078d7609a266dc8bb11c1336673a8cdb00d2019c66c4cdb9cea341c0328cda9ceb016402d805d1ce94bfe02d85050eae026489a84e2a5fb08948bb52f98e724bc602182b0a5db14bc97c52038e6e480a975c2171cd623a404d52e9808e06fc12682610d6d41b6039906ca5af1d5c15f437d80ea0df2968c72b005e229445190e311e2021c14f891109160c7496552cd8daa) (q (ReplayFast.packedGroup 6 0x5592abac8811d8d4ef641c93bcaae70df42d455718da646faa72c49729ca0f82ab7c449291555b63d18eeeaad70774209541d8b765072a8bd5170c9955a627385468f8f0a941f0432386461f1c1b15507aa0e4ca46e4556783660f82ab2c11f2829558e0ad8ef6a9e7125c8b8910d29e6121aab0c06b00e608eaaafc4e70b595576a68955ba0c209ca981d4d1260609caaacc6d70fae054ca0a55578522547a948c1e7252155562b38f92aaa7429412e538b8d364e2aaa8c8630652121aaa7c6d328295416365950487fb0ff41b052ad83c64ab2aa6c06b0181552e3d0831d067955264858364aa330444a8c5547892e121c1f082a922b5104e0a78412aa8b090c11e806d0181550e2538274aa834194435553f95322fa2a9ed355167d497e0a8925eaa77064c0d88b3f029b12544c8825a828f05340a35539855206cc1f353278cea4c9aa0dc1b5283554de5da8bd316fe4fa4a9ac4392a6154ce6e593e91d4554c615c8ea2aa5f240446a552d904a0f8aa95d35511b954a603c82d0aa4f20941f25525835a06d401355238e862092a77c6bd29dd051e0a38026aa4306ac0134823875a208a5d2c3e307ca013415847998f422e922aac5550f31547e1d58026aa3b20443c08394aa37504c4c8c8d91321546635e826aaa2f1ab42d4458b8d461ad42c58590aa2b012c2a6551384ce543c1344007a12e001c2435511809237b28fac07523e9543e0238116aa1b09a413380471095542e6b793db01ca2cfaa84c2b91b91541e6e38dd505d20b7466394f71b9154160948274aa071c2c3838848aa0353941f454ff930223aaa30c4c128c153f624b83c51e5553ee00e8202a0e341c414f54f9904a3c72a7bc06f0599034e069832ea9eb0f1424354f3878a0d5aa78c5d30b1d53be2e99280a9db12bc2434d8b8092362aa75c1d30d9209caa74c79f0b82419ca73c79f10d5539623e8356a9c70d5c192839ca9c30ae47bc47d38fa61f5439154db8932099aa4bc6d30b5d075603281d4a69f12a49a752938b8e4a4a42cc4a510b143e627a90f886f713d41bd4f3585e63cd2204c4f908111e1e2a08786a39f1d5c8e7547989fe525aa37c80510f551263a5946ea88f016ca2454418a0a511aa1ec03528793d563b58f54a47b018c91e471989fe1c6279ec2f71e7916c628585b09ea301847a8499380b6264a9c9c4a927254c062a89300a1131b0484454358e6e51e2270c05d09c14d863649434a68700b4a2043bf88820efa952c48d268502160158084a3bf125c9b045938a36164a8e2c03925493dce39b8f72910f01f4443501f80b6477a125c035203d092602591c4830709240c140cd84960332a69c4910f61534636594daa667129499954bb8d9e534a34ac6cf0d29097624a825ca8cf1ae4a5d507b807a41eaa26c2fd28cd4b5e03492d6a86701eca2653d18e8650ca901c75d24054c4e11393d0a5fb01b497e526f89364c4a91bc04f24dd3cce1828f32a07f01ec91b495d808e25727d9d03f10a2213c7d94925849a2492948c6d729a10f361e69290a9431d04a50547b897e51ea6c8c0511b214be618792f8a64714ec99151bf80fa46fa8bec05122f9537e255906320be1b2ca6d82731062070c32754dd8b7a1b7aa6dc4ab10e553660cd94d7892a096aa6ac2c522f14cce3639332a9a715442ea85ae8f4f1e8c3d343f98d96418c82f827307f221caa68c4b102a60a0a320c7670c8213c2a67c6c30db94c06980858ca6fb126c9be54cd820a4f6aa65c9630db9532636086dca63b07e498e46958d72175437843fda0be21d4438869507fa245a66dc27519b60592a63c6c9039a09caa62c14302f5530e36b814320d5530636e94bfa1da21ca844c659211152f60f284af084952ee2a885d50b2152e659c80e517bd52de4db8868a96b01d48b654a9a95216baa59c04f270952c635e8268a95f227c13a54ad8bae4a02a55c0e504b952a68b880770b51529e021830727b1160e2a886b70af616ba231c5770b061ada204c0310e9219d404c88a32242197427144078812118c20354a585aa41a2948c1872521244602d8910a947438c4a354a1809e13623c3c75f060647442f88786a93f01b40c282250405473e2ad91cf1ccd527631d8846a3e71cec8f9549b8dde21e2a4cd0d3070e4802a21c07b24ae510aa27c73d289d525e0348718a88718f4a21513ba2760afaa4ac5d31051512e6228c5109ee3122496c73112594aae03492aa925b00f449649a780d2269a8abc03d0e62447200dc01b22ad24b6264892d22394bae299944aa35f29b410b91af11d94aae3ab92aa9cd71ffc8de4a7d8e624baa536c7311cd5299e5338a6d033629f2533c1a5033e299aa49c8e711860762a46c73d0096523286ec20921b9523e0cf829ea91b161c26c54898e521322a42c51d28955146863886aa48b0124a4252058e66481264bc04d27b132363c28c738e262092637c075291130466088c6f18e53046608948f18351ef63998801248a1ef2606c04f28a130266068c09183531fe0a2804702f531ce64b82e918e531be175948c981b303464682db18fd303617182e918dd302660682dd1811524639e84d0a91f0b9c1758c08a91b306c1728c7ea91707b411e546790021d7ca33548984a6093c1b78154a90f089405e54858e7e0d54158495f8ebe257aa41c16d0b5d1ef640087330f79) (ReplayFast.packedGroup 6 0x2fc28e4c2c904c212b45e984b116ba11d424b91c905460f84a9d91cba8d22c028e4c2c904c22dfc2568bd310fa55fa83ec6a71b8b03e406b43f7892a52aa1b2c3f91355088611088de84c30b241308365081e12cc17c8dc486cb09845da82c908ea125c1b282a307c254ec580838f05f62fc443f90610f963b1c67b8b5d1e3208443b28e6300f20b521b2c261056e2ed4164849f02ae2dfc797907d16ba12cc09486cb2a0a108447083f712162c041b2808b0f8a336c2da85ad00ea055406a800d0da602f45f681cd19ad41f62578dc5a7d20b3403c92ee87ef09845da82c9093e2d7425981292a0a108446e88e111a222ecabe94b50471098613083f7071e111c8e543f784c22ed41648b7f07ee12bc5e9884d857221f475943f7976a055c5ae84b302521124580887d011633dca9a8dde84c32ed4164849f08f211dc23a849702ae37142578bd323920a8c1c783e117e221fc3e58ec71d660fdc78c887107ea3c7c8e387610fb226f473186d7109a1e549aa864520fa2cfc1308796a3930b246e284af23922f4aa2dc41325dd37165da82c9093e11d40ab8b5d096604a4830950517e22374470838f11762dfcac98b010116516c2158dc519c63f044058cf6ab272344a5a957d047207b45f69591906e4d1aabec1930362535c59f47af89d216b22aac7af0aaa1c8a42cc2b91d650b26ac9843105920e145f8838116fe21fc635957d16ba56443658bd30eea2162ac9c2c9070a21fc635959105920e1443f959317a5556e25586cb2ab64f7aac9c38116fe55fe21d8ec687ef3acc1fb8ec6aafb43141644bdb906e2f6aab5c4f91a5d55461d48424844323341105549a0c6442aaa3c6d72a7b41a4039906aaa6f125c0da810b04c554ce05e95070082098aa8bc839264d542e4d5905f2665541e01f80bca0eb104c13d4c3d8d361a7c2d94c2d8aa216ca615c4e706ef1b4c2d44349807e02fa164c2c906920be47979275092e055c5da8b7f18560ea422484151602022c6168cf519ce30146038cd70c4a121c5f6942d16ba0ddc0948cc6985b055c5da8ab716ba54d4094887d1bbd30ae17c8b7f176a0adc0ab82cd27d201e413d8b5d025230b461594fd2a0d23aeabf8d0e86930b2461e844716fe1124580808b02ae0e743ed83a9092e0cc41da950b19c2301460391d729fa121c65f8cdf069200d416e8cef19da1cbc83a87f9054233a467888eb0aca1e444c087aaaa170b2461e844716fe055c22483a9092e031443e8c6b18da3acc8eb94fd090e3614750834905ba3c2c83a853b1dee3b642c7856317d153ce3699516987b54cc5bf82c902ae2ed41ce8bd3057230fc61e94fd1d1653cc67082e91d56202c75954f388ae2ed45e982b9187a30fc0ab953716ba04a4a83806b29e645c43da950b17d154de5e9942517da20ec4238eb0aa6b01ac0aa800d12e554ce1c791cb97e2220c5e98bb50f9620e478c91cb1e3d542603580bd297b00340aa532b8d9212ac99981d32ab5435e86b82e505be3a2a86bcce105b2337a7e0cfc105c20b7c6764fc19d560bac6704def89524db2637c75b10921c2c3c242c985922ed46378b5d094e3f049958def0752435c59f952b2a09435e24b824d03620f841a6834521ad37be5da812916fe2f4c9f993e9087620e46f7532b98de2ed45ae812926562f4c1d4945b084d52d6040816101b24f6ca9e532b859247265bf8bb50572564a7e0cbb516ba04a45bf849702ae2c0404591c9056e30ac99583a91f82301cacd8cc6a6572dfc5e984392a654726580849723920ea42128dc5180e331c602848700e60c9c0aa4dc5892e01b46e280bca3932dfc5da8bd32a6e5422637c2c918de47241d48fc783ca3f1ca5e51c9859256541648bb518de055c1ce8bd316fe0ae45278a531d66202c8e482a90dae41a4ab5906aa3933a8c7558f2b85ce3a2a637c2c916fe055c580808b18de56541d48f2b1f8f10a43b482d100ea09ea795c3a91f82093c24b81f521fa301c79591869f83125c5b08dc5855255f2637c2c916fe2c040458157176a294c2548c6f0752109c212883103ea07bc0fc8bed0d8e37149958b3e9b8b093c24b8dc5017a456c60384869b8b125c15481b507c131be1648bb516fe2c04a9a8bd285930e3c5da8bf12b3e0adc1648b5d094e5522615cc6f185532e603a80791b890b26acf838f17e22ed452982a3092e093c7e0887f0f963f1c1d482c705920f84aa881ab0fb232e4aa34fc790fe2f4c7e388391e3d3f06127959f071e2fc45da849710fe1f2c7e083a9059255443ec8f189f833f045804fc7a2d652d413d4fc197a62fc45da87cb087a20e47e08fc70eca4722acfc38f17e22ed4acf8b5d20c3129c830559f871e567c1d48425297a220c0fc8b0117da1a243348f02ab471e7c5f455a1811a2f8aacfcbd3071e220c41c8bd31d8e3acc78f843d07ea211c58081e71cc5567621e8b0090ef20c443b5549825254143e5954911c1566e1bb8486aa8f125c24395470366456aaccc00f0405565e0379200ab2b0b349f4807904f5564e21d8ea2a0c31f2ca82906127bd5646abc8378ab1f1b1c9c95581a6f25602885c6cb221556362b2886aab1701e493b558980160b32ac3c1112b0b1af49405583a5861932ac0d0c327d216b2abfcd0305ba3552abec04107c155ee1d5818507c155e643e8c6caaef104c83555658f8a))) (q (ReplayFast.packedGroup 6 0x50b45f655fd906e3c7aafdc03f022957e63cf87e6abef1c1c3ec55f3a0be4db2ae2d06320be0dac9ef811f2be526be2828757135d30b62a88371185a57142d755f588862c02af9c7c506fd1f963cd87e4abe3047c9a355ef937a4db2af6c75d0e4557ae2ff8610abd3417c9c9552f8dae11ac83547b1a76654bc3d84819903250ac42255e7a13a26d444e848c919b233446955db875e53528b1c4a5107e458c99955d1924226dc43355cf8e720acaaced09d2b3342849b655938fbe21aa952d2a52139123624681a504b553ae1fb90a529cd128e25194eaaaff4d049c0556785d23eea6cbc0511b2d4a964da889d2549558e0078017017951c60248e64a827007c0088114a607564c75e51cb8092011c1f04bdb90722f6a8c4c77d2b32045a838c8392671323600581b893130474aed48f587ca01341f1477d802a002c08b4703854a559a1e8c6cb095609ca1d3c03f260d0dae2559470851317743be84e90a91049614490c502490d96ace8bd2859712641d34261abb6010c1f04125824a32341b28289095a04940ab8261073e0b148e58b5c824b0d94165887d16ba31acabc844708921f6c14484ad07520fb41ac826102ae0f4424c848712da0dac1b48eb31e32377c3a88125058623cc47a90bf13121f443c88f13100e3bdc0ad815d1b0a33dc8c492450b0e03142ac8ea11db213cc83d43d198d655e4130844708920a2425683a902ae1b2c2558ba120e22c04831905f28e209cca6881c3106210bc4b683d11c26082c1078cf71e060314ae7853f2ac63612165c70305120e241448365095a0ea4130930316ba12641268289095a0ea40ab91cb059654ccae88c0712d94c0e5ae8ba1260641c64679413167d1c0e1b28b5d051212b41d482610e062cfc24c83a7058a472a381c26117420a2425683a928264c0c46743a783621c0c9ed436586ca0e9c646c28906b209841da815710fe0e7c17c831306220c1416b8eb31e1633dc75089110e5600bc83843a797a60e9c1b282892afe3232583c6750ce22c1aabfc26115322e845ae8be9220e55f44d54c8d8712115a491c7752bce21a21d3c3a7167d15c62b88923220d0e9e13083a687f31cd4646436596ba0d9443f8ec717a609845d084a309260fe44d5908517e10d961b2838905110d961b2953510fa3b1a1b2c2612afe2a645d08bd316ba2fa4251887d1d8e0d94883557f84c22e845e98b5d167e55fca0954158fae5052687c2e11a1d579e33a931a97f71ea45fd55e5865603ec2a955e38e721cd41f355e189ce560e3699582abbf0cac9ee55dd91361f92aedc3e10e860ac2aecc7c527bd07d60fa81ef004d0ffe25286cb29a20ffc13955d7808e01241f355c193220972144c26102ae0a24ae08447072957566768ce105ba337aae9c87d1e3957061308289076a055c1cd87db2b820b5c43e82f906260c441828eb31e1633dc750805b0e961cac017829f11ce438c478897905821dec28d850710723c0c774949d1e3d570614495c108ad5746580808b16fd573ea83803f002a044aae6c3c71e39506e35e84992835572e40c878d10495726580866917d925664ac8626ab8f181c35b47c7893206d43e355778dae4244abb55c58ba646fa46fc8df119b233410f493f8d8e20fc999865f0bfe073c49f55c390d242846f747038e861c0c1f0428990fa0a22981c6cb0956418c82f93028e870f843a183e4aa3b20c432a54ed895e109a485c5dd0d1d0d8e03d820285130a24ae08b010cea3b1c7818689087a50b45e9433b875253b2144c26102ae0e6c5ae82612b820a245da8ba1063a266419d86bd17d10cee1308bb517420c7424c8269067603643cd95bc867712640ab826901b209845da84a902522e8418e950511c222ec485816302c20d8c2da87c52a3a0ceaae0c28904c22ed45d0953f863a2664a9f55bf892621a2aa0c4932a8156f6249834110db24044d9886c8ad3183c34b8568ab77270c47194c6ab7354bc1a043fd8952241c1fe47058e0a0a6a0fec07303f956de0c9814cab4310f424a9516919701ac05e462b809645ea1d3d51b17410a2659f83b5176a0e9c31588cb01c6124412282892825232e5da8491023e04a458088cb16ba19d4aca86d725de234c83581c3119a12bc10f843d17a518ae0718491048a0ed4a0988cf0512254c08f812916ba1b5c83b942725de2f4c5f681c3107217fc32e86c70c550e9e1308ba086775684580428989520c7446788d5120e245c45d890106c60d7c144816106820cec3e787cd00b60b6c397802f053e239c47882c1074e29444b755b58ac241eaad9cf2f0b5956c63b38844ab5f4accad6c9b5113a5362ad5c6d720ed342e41d85ff0cba074c315488b91160262682c9ab10d133e66828cf905ce342aad4d551026610a27e0cfc119c63a8c1718ebcab4f1a444a68612ab4b17ec77b47e78b8212a43e587e691972c040cd8b3e8447232c111559f83c64bbaacdd0c516b954d6a9a8b7eab2b066c12d559385ba3a8aabfc8cf2afb417c9c0555d83d24e8aa9dcb7f088a2c0242dc83910b54ef625093bca813066ca0455358876111457c54b58eca1f629a8c0150599472e36584ab0752109caa891c99062070caae42c981ca0962130c2c904c212c42568b5d17a647249a8844d23954d461648261239212c45ae84ad17a620e49c089bf11322dfc218838526a2) (q (ReplayFast.packedGroup 6 0x26ea17ac06f00860bd406056ed8dd247aaa28c5bd0f3e5142b75c7df0f220ce43d5513b8e9644eab74d5d505d20b8c74548cd83362334aca56e78cda533ab72c7cb21a95b8e24987a128a152be36294aea8e30f5ca3851cf85b2473a915c06d008248aab70d6e12dc634ea722c47f08f2109266ace451a9a086c66a4e45843a085c72256e39fa6144480456e1adc2353427d8fe4adc313dc2828d2cadbf041c2c756dd80d602fab6dc3092db551de0179476adb70d34a884d958a8236528a8c75722a1365618a8d94adb33a3475182db19c55b5e01e82a0adab0ce467756d388d611b492b91bf08492fce35286f0957b2fcc55d85b715792fce2e285bf17e558c6b1893eaa97f1b0ca5f4ab58b86172455a4c8d802e3232b68c67b0dc14ee685b92b2a3df535c8f782728abf176c88844618cda17fc36093b912c625944a690650c1e21a443284610abe246ab67c4ab26d95b3636086630db94e969d290acad9701d4a1d56c989525302685c6c91a15102602e8408a88300bca2055db8896576a1d3c173074d5b1e39a8300abbf052caef43b980720ee2965c2e325954b4617192d0a8bb12d4a2e53098d964c22a05c6d32815505e3659416a7371b1c9cd4d6980ce35a230dc0730c35173e03985cea7c701ec9f156c5894a2eb2877c6c321de1b72b61c63d2d3d38662ab8e18ad83348c2858d48ad7f4194adf56bd8cf62b2ab5dc3e323360f82b5cc5af0aae046ab5bc1b305520f82029c2a900a543a60ef90e8ad6b0054005811aad6741745cb56b1a9a62e5a1d5c1ab07555abe36286dd12c6417c9ef56438252590ab56d0a5220d5aae43589b51286533ab54d1071535550e0949542ad4f1b6434756a58d521acc2d756a390121fd42d656a18da61932b1dc6a52c755a7e03d84f0ad3b00540058112ad37012c26a4555aa02134a194c72306521552b40d67f1a465a046a456998e0e13c2b26d64d138552fea5f86dead2f11d423583e2a20b039c8825695803a003c08b56938ace35dab48c18903715a3e9338548ad1b1aa435985a8ad1719dc33d8a70ad13144c7ea433b849e0ceab42c497069a5a12b43d21b069a163ab42c3df04c55a0ea928266acff59fc7f084fb20055a0627c8d30acff141c2898fcaacfb41745e6567ba8422c52aebd5d710950eae30383aaaa4f1824a935679a20e2a12894d0e509a244043a083e698e71cec89487c0974b31cc5d256778e6a1ce41f156758d861b7ab33d66709a559ce1529671809e0f9ab37c66f0cb22bfab36d0b710d154060289500966f20e459b566b892a4c9ab34c6d910f9530636194c0accf12640da804b04c550fe2b0872d287d59960be8206acc71264aab83e507c60a2ca92516ba2d6192ab30c28b051a0c62a52c76922d65292588c0e5162138668e5811a912b2d24a698b148207040c01343ab875638621a1c707112909c6362834304e14c0e9818e8cacbf00340058154acbb16fc5ef5555aaaa3e92b1ad63510d154867fb901b0a0e34f2a7ac2e30b613e16020952101853dee02083e880a706cc0294f399b963ae40ad8d709e4f3c9c79c8d7702b233a279cc15b02ba32fa794c07100860302793cdd11abe057c6634f218d8a0d0c1394b1781ce038c58b4cff879e53d267dcb97154650845994cf999fe3c8467d82dd05d233e2790ccff05d60b8467c4cfb99f60b8c7904cff99fe3c9c16c82e519f13c9e7bd82db1a2d33fe79c8f2905be33fa684c1b30356104a67ecf8519fa0b741748d0899fb33f41718f269f0b3d746a482db1f09596e3a08824aa03125c025804f2a01596623e846f07d1595e27887130c1559561d581ab0321594e0f386830c9959460948a26aa3f126412690972a3e121ab27c63d0d0d59364a186deac971c4c3838824aa5b0a2c148952cac931ed42eb9586ac8f041ca58552d8e421c3ca965645a0ca441ab21c4a711b559065a1843b16a958fe9f88b48ac7b1d4447b563b8d5a16caa93c7432a4d58e621e8aa2ac6f124c5c954fb802a53ea882c7a909264412b1ac49316c958ce0a19426ac63005c00581beac5f050ca1448ff91fe4ecab16c4af29851ec607687a30f615776aee89c086c30c741b0562b89225652af4d1850b1d23feaf488feac533c2c78c9173a24a1d648b948df839a237ca635627a7264284a73441d883a25b2110c1cd044146be01891ae8037582c00d8722a97b01aca5e80be83fb58840fe55a3ab462fc2b12c10b083f06bc131418b883e062aafad5f51791588e02180bcac43007400b81548037006c0108154ac3f169c2cf85448317062c41083b2ac3b10dc7e24277838609dab0dc2cd29ee01e411c56178d7a06bcb0b55db83be576ab0cd33710b91f9e06c87e6a2c7074c8b1551989365462ae8c12919b5541625495048667122c19983b72ba1585e0868264ac2b0d4c1cd561389de01fab08c04b1095567e209959f004d583e09295f78f863c72addc5bb02cd550625595bb26d9472625682c509561b2ca6a91c9084d2fee3d09540974f42ac3ca95f68f332e9c3cf8798974f2fec5d355778dae093484b86bd124a15448499576ac1b579c59f482b8e8220aab05c01f003205529d6c83b2759101621a8404a9d71254a75529f8d364a7ab04c529017d581ea128846ac0b00740078114ac07007408a43c1833e0f02164c19b05915806273854aabff) (ReplayFast.packedGroup 6 0x1b4435d86f48e1b1a6c13346e79df213e476644c3acfe141428d85111f99130627b85031a4912fe2878d32897b3b3476e84fb19d50c3e838933080431c3438f88248027004c38d870d097e12f437389d114662904010830f0d721bac35d87b913fe151c503879f1da23bbc2b185c11afa272c0b49294861f1b9c520870d0e3e1304187882518c113064e89110804300844fc86bb0e361c5425f84c109861b3c35b97152d192906386871f29f128ce386871f29f2290437389d114660c3c25f84bd0a8a1fd452b4a418042290252bc6cf28c128ce4e884bf09821aa463687fb0b5127462f085db0042004c37389f90d76130426189d113d31b3c35b49d18bb60084530871b0e1a175452b87b922611b9e386871f104a317a010c4bf097a1b9a009c4bf097a004c01086e793a227a4373944b189213d451949e9897e312c27c84f52122315a373c9e913a2130426186e714c61b9437586b694c712fc62890912e451b9e26084c30dce1bb435b49e993a212fc7748a6509ee28cc78149d193d212fc25e8c471db23b2462284fd061e3b32010c013097e12f4531909100423b24767850313a24ee437049d1804212f425f8ec90026298c8488ecf0a0e339476595e702f22742010c01324e6298c27b934926aa25943708020a693004c531909124e613e427d8ced02f23bb2939c70d0e3e209425f8ee4a12313cc38a870d097e49cc76d90911dd149ce93984fb26923bdc67b870d0e2a36529a4c4f30e2a1c344058782a4e713cc38a870d097a3b64765909190121e0a628c50909ea3b72531c01318a229944058a6298a312fc25e8c511d9213fc7674c5189ea142c76f4a6394c6004a532c4bf097a3b6427a8ee894c713cc38a870d0f05296e289956a9423296ca6b49e38752125c9ca46bfad5a534a009c0130d7e1c3438f88251de51afe35f8a112bce27442ef89e29423004c5088a33ae723134627830f1ded2846508801314665cdc77586ed1e0528ce508973718a6314436790908d7f284400986bf2e6e1b8235fca330d7e278c25e896511a2419412e946b01b21e6ca784a33942228cc4b288d120ca09742b3946a9467004cb3a46bf8026278c9dc86be93cf1a4c36f46bf8dbe1afc4f34a11802627a451a8a3293cf12fc26186e10dbe4d2433d86c514c6279cb298a10946b4acc4da89432ce927a64f49273097a1b9c3768c47188a4242519c01313c600842ef89e98e1a1c7c25e88251fb500967ed86ef1fe9004e0098024861f1bac3729090804b1c3438f8825097a3b52009ca5d13c64d544b2899d061e004c32b95af004a1a0ca6789e8804b004c32b85b5097e12f4a67802514ca15243b6883710ad0c3e00985b50d0a50bcad789e6802716d425f84bd0a8a004c38f870d104a12f4187973710164102187c80b1fe90096af395af13a202dc4f44013ae7e16d425e84bf0a8a151c38a870d0f0a02ec18b80b9061e004c010d5e713a1004e2da82550e361c3401280130e3e00840dc882507ce50bc3dc8115146a579c519542f8d7250ba51aca5d2e8127464e8812514695d0625e97412e8715947685741897a35cab9fc6c32e774ee48d9c66d0db9429624a88d120ca563412e4a5d8ac61584aa94a5ba14a51aa4f1c9e30e1a1c7c25e8825029a46cc77f49e393c6185c38a870d0e3e209442188371e35278e32b973b14b6278c52e973da7721b72b9dc6c714b65cec4f1c6812b5e278ab9cc6ef18d65ce2b9dc6c314b95ce637786e30dd231b4848542f898212f4a17858d0f360364aa9d55328d55cde306814ca4e712f476c401ba4e6006aa8ac03f2a294a1e2a08f6a9637103c9434ad99636066c56c573580de482ab99c15901255cc602b815d0a32025ab96c0592e59071e4789121038e0b02b97c72b0ef55cb6017821105ca0262b95c0cb02b248f2b94c6d10de942162499084ac0f4d2cb035727808a46dab78c72d2de15c8eb918ef91dd613fc76e4e55ae4e39543108ee6ae4f187c30e8e60ae4b383c8d9c60d1da9075e0eb91b309c95c8eb918eed0a063b6ab91c51509fa3b7a494c4f5125256d25fcc53b0e6e25a25c8cbf917221dcc5c34bf98eea1de45fc57218a6e486ab8fd49b18d95bbe35486a12ddd5a961b796a4ae3b08dc061571b901e21eaa43c06d290d5c66171805b22755c0e2949702ae2f018c0ad837aae2b1f641ba85aaae27018c93150b18eaa42c43a487e325c55bc601b96f0ae230fb430b949eae1f25dc890970caa47548c630570d8e921382b85c05d005a085c04c5709aac606f241ec83d12e152d643183712969445e0269116ae0f249cb82d12109c144c63cf8c5a8fef1d643fb4ca5a26230642838ca4995705e40624ca78d521acc2d94c9f994e327c27a8caa8f571e443ee87aa858723ec161570382f23ca2477c8610ece23baa1cd22d287246fab80c05904224992b7fc0310ea95bf691a80988ed318fc3b4552390c2548a3b4c8610ed2210a92cc04d24b156c643095b0993b144c64e56fb9ebe4982b7cc8611086211430b83ed25a504c602d815902614b4e9699150abdb218c43084bf2bd95bde024834d2deb05ac425549b901e526aa29c05128a55bce015815f012d5bc62b384c8a4cb144c9324c99997a214464c4c9590a23252649c8511925326eb7884ff0a16326ab78cca509f23272b77c6f310f926ee296863d045a))))) (q (q (q (ReplayFast.packedGroup 6 0x2e1c354847b187e310c835911f29a22d125c3c00118060f8c60a8c170cae1db4a918c31063230dc5c386c30dba258c82f8c3f180e30ec621805b0e56447ca6096c910de116c89d87dd2d5530de0008c0307c630543b6952318620c6408f8c170d5211ec61f8c43223e4d1c6338b452c0e49248344c3180d6000460b952308e612040b6923107c230ec6218c31077a2f0a3b4c0670e310f8e6388c6d0002305c62b847b09020f8c03782fb259e04cc653822d22050f8e00083e318ea31b46018c17188e300461b8769193130dea91848108e60f8411c8c3715da301c1058c30988f548c240847307c2315c3b688612936209cb2d8c4687c731d463680011806305c62b876d2a4621842398481190631e41f1919b29362094623c73b230e548c6258c3b180e311c6278c5b005e42c2641c06f05f6493a63cc7c318c131d66388c6d0002300c60b8c570eda31d4a4d8ca498eb11ec240806f05f604cc116927d1956326a638cc6d0002305c62b837106de329a62ec5ff2749315e24091bf0c7611ec3b596c30852430ca1c838910f504ce09984290599314e0178059013130ce0c282250082528a612c2eb0811308e95990a129a1308639392a298331cac9514c15aa46306460a8c749833548c17382e118e1305e601800118a621546214c1585ce0b746454c13984a548c6058c1308f61204607842705b25112601cc572ec2318252fc7a114bd26be10e89ae9803548c6198c86860701bc181924e97ff10947ab4bfd849644f4b79498b80da030c05f897b872621ea41ec05b28ed1e4e2bf884a8ec31d8462e45cfa2421372200c6ef0d1d0006636971b000100d61b79472800331b4a918caf00021cac39385ce8003000463694b5184632bc15e8035187e016c1f6952308021e4c4bc897712fa438c89088a712f620f4644497b80b6548cad888470c2e454463c883d805e0a7c86e80988f271d2c002877a880352d46578001057a20e401a42bdaa460b8c1748c70806b00046578c2318da52d4b529523057a3214648874b00b600d215ec001195e308c63695230e8e100402d82c1057a23c474989770fc251242e7c87b100a320a200d4b5187d0af63a38035858223c44bb972f000b1f6c43d400180264a146578c2318da52d4b5295231832303c6108c0b17fa1d2c3f0872b05ba5cbca3c897912ee305c85f90e311e24a8c6008077006a0364067816b12f60004032829f010e300c1989257184a001415e8bcd06b245c41cd81f9100a13c460f87172b6a173c0258c14800b122c002828708020e8441e87930f22469a4bdd52318160b743a5972f12f2438c01a816b019e25ec48f897711e2306416083ed2b6230944c58c030d521a8443d887d0db21bcc2e5822f0c7a156422b838f231100d6a918c0b10c61acc3508bff006a0a740438c1f06622014baa87baa50b32bc6118c6d296a5a9435986a9250a16ba951c35d00c244ea942d52308e61aa423d806b254605b41888c3720d230fc6278c5d1876019494287e10e560b741ac913aa54705b49514cafaece315a611d76718ae31b4b7796a52ed6308cb2d8c9d993a14642858c14993b327460c4c2398461464657576b8d661aa494c85aeae3b05cc8ed565b90c2596ab52c7fb10f552d663696a50ff652d264fc2ff2e39326e64d8c9ead4b0be4b4696a51e5d16462c884d2aed31d24b97576798da0c4c97d4b7590722dd2bb2c31119555d8e0ba8348aec3218439a8824aebf1dacb61575d808201b411280beaeb71c1c421511f88f612044188427223d424e0c490932eb311ac1334635849e1aec95a863520d109660cd8258a9671644a599114aeaf13b493b4467892a03b4233523d819648f2baac7bf0e7a1632081c293067d03de00980f702054af600980ff25795d4e7298ce3041637faba8cadb08862db256cc19f15b15726b3795c8a33b003c8ce4dc19b825d446dc85611b5d5d462b285671fa9370680e8dc10ac63f8aba7c5df0a994e560d89394ae9b1124727574b8cc65302ae9c6251db905061428731007a4e82010c1412851004e00980210db2574aba4c87b26b55d1e1c98788a35f0b948d757458d421aa437b4cc799ce33c44d38cc6ae831b0c9c957398b925b9625496e4ae6f3ac478b835d1bb95c56336905cad5b1b0c4ff56938cf6417220ec41d22f1531e25594c69dfb23ac16d82e91f1129065208ea09dc33bf476e8dd3134e3aa2681c2eb05ce340a748cd751d220ce4770567f81c63612b36c82528c1594e24996aaac1f19ec36e55d189fe146468f55bda142441aab5c5ff033e4e92529c4af20d1004e0098a52a9e3116cb36544b9a5a512c69d5389a7124f7aa67c5630ac235f2a30cfc520aa2144826544b89f23552a17cecb2d263bbaa08c10911c94fd608f836a957b5044a0747b189221ec255acabd0b7a2ad29dcc5071a41088eaca819b04454d563448f02a6930b6c749533f894e57427b2c4af03ca3d92939c48d26e2184a135c6bd020e09aa919c6bd27e9458e75b8ce30a0e3af2898d2331e35427e27d8ceca1232204b075071874210dc8b14c5188760ae47be4c49906e427ca684a65863a56f2531c6d52ca5298625490ee94af0fa411a83e2948333dc16d8eb29467435cb6c4a07a67e25924ffc5bf0dbd27e643989d1a1da1b6a4e5c6b90baa444238fce551cb11c6e366864c8e2b) (ReplayFast.packedGroup 6 0x47c0ad815913e627943cd89fb017e02f44f788071d2527ee4038f2693cb004400c828b13ca02f4b6a8cde93e7056c0ac81570e3a1c3c00880190f76279405e8a1f0f4233ba4f2c01100320a2c4f2833919be3a4c05f83150a7e4b1a4f2c011003233bc77780bf062a14fc78288551df5275e073849d02ae11ac25689d702b605644f9839b051a004400c828b0fb627947458cdf1d260c5405f88070ffa3a5c2798e9918423a6a4f2c33913c927ce06c89ed296228724f2c28d0022006414589ef017e279418c49ef8fb60a34279878113de3ab47828eef0e564a8c3fe8f0c93df1f6c40387f31d4e3bb460c8ef093af12bc256960b051a004400c828b1b8e372419c8dd707360e544f788070fe659846ea8dd11bb202fc395947528f237342918dce8b17162c4eb49ef895a582c1cd88011bad27966038c0519de425c40084ad0735275e07189f48b1710c42c546ab851a0a4435e8e7304d2089423584248b1703649ed870f0e4220b438e828d05220a2c74e83391e1e1f043dd86bd1ce6201c1348ef308d6057c212822519e5127606c81570e1e0a3400880190e420a2c16b849d21ae279405e93db105a1aac51080e714620a4c74e449d94421c74387828d05161274746930306723afc40087ba893b038c07382d701b2055c146828b13ae11241ca839f095a12744f7815f0b16203440396e91e0a0ce474b458b851a0a2c9a48ea6893b0b5c0ab8011051e0064148828b018208c411b89fb0bd239cc24e89f30526162c61d84868b1751b42c549fb8e1e0044390828b14620a4c41684d92e4a3a5224ece73093927be146828b2baa337c40096d493af275c16b845893cb27944f780e5144a1aae16b815700220064145828d21ae030406c8e2505ae055c008801905160a3486b80c101b20b6417386ab1d55279607380e313f60b5c0ab801100320a2c14690d7018203644f28e259d160b8474b86ab957e2a942a086ab0b1d279616b801100320a2c14690d70182036416c82e706723aac7568abf154a1504355d0750d55275e4eb82d702ae004400c80bd1c4a33da4ebc0d9051a0a2c040808b21ae5b6422489d513ae126413480e70d7a2792712c28d05165754405839e93db284c07189ec93ab275407189d6880b0e842024df980e601ec94a4cdd9c4a337473b82171bf13896a8f8cd104223892a8fc20d0416344aa78c4c11a3d045600a800b0229532636984e729294e8e1d493a2a6fb0054005937c9d770ea422483e48ad73b1475d884f1d7909660cd8259098e23544698941129e15ac34b8610a96b1764940547d839a1994790547782864bbaa39c7c50b59516e43f8f12a23f12c488f544590f61bd2a18c1c304dd4e76ac185ad03861f14aad53918ce2131c766537d8da231d409e827ca18f431c85650c18e6a430296ed5bf255b32944d5529385d23c2a942c68f1e0549ceb228964a4bf19bc24987a92d55493e36785d50ded492630381f10c9d48de33294c8a3db1b14aa148978d86225c85651d989ce5a828d3c32501f2052c9ee515ba0be5b3a89ec87b0ded44ee3e18efea23f1b4495c801320d1440e2ed86f8a1f3069493950dd8a1a2ff286cc41529ed42c601782db00b651f41605075862a029a836c0b1014a009a211c2d705c2108a7c2c0cf008e004a7abc51123b13d268358de188d609a255cc75915712c1601c877b12f2067c5824d998416314a684c7950ec61c8a658c05700565cca657cef51bba057467a4ca58d963292653c8cf1356329a2c6c4cd021a1632653c25d28d603643cd9466994b12ac831905f06d621d408f87c52975328e35c85ef0ded3276404878a99371d941b88b1b059d326639487470fba159c7364013802641b264ac0132d05324e00996628653004c1944c918026555a645c0131a113226009951e990f004c7c24c85802654920fac01303e931e6009959e98eb004c9564c718026516a3e9c0130fa5316e009907498af004c92f44138026104a0a3c013028d001e0098006989f004c9be4c47802650c23d6c0130f59310e00991ec986f004c9c84c3180264e7230dc0130c35305e00990d8982b004c8ad472380261c8a013c013004d304e28695b497ef1d2c02d82e5005e304c1608bf7087a02625fbc72b17ee2292609c05b0e560b9401788f311f2438c453829f08860262601c3532de9300602d92d110792ffe27f92dd2e252e1e0ae913696e301346f04b6b85e236624ddc3072e05262e3ab8069252643e4b9748ef845e14c4a2c868b0af615cc31c4761ae0a228a1f1c3e319ce13dc67243e38a221414764432d84520cb2000cc6d0002300c60b83e30ec2526c60a876d2a461acc23986a908f612044c588ef24ae5b0c31e84270e0e1d8c2d789bb0632327491b83e12cb630045b58c1316e2146441f8cb091df262c23d8481084a23bc5c3965b17fe32c42858ca297ff2ffc2858c9497ff596c6494b87931611ec240842511de32622c8d3850b21262e2408ca50eda326c8dc804508f6262c2128c9910c22e1a4c5c22d13152e1e7a48844968b1b0ca6094f10db91d861f18c1718061db40008c6d2a462d1418c887d182a548c3778c4f187e30ec621872b10a2319c94b8c4b28f21d84b7c4b45970e000460183e3182a1aa423d8481187e310c8358c31168a270c25586cb11c609cc0e18bfe9863000460183e3182a)) (q (ReplayFast.packedGroup 6 0x41d68ab8eb10cba239c89091509e7b0c4479cc8551d893cd65fe91af1b063c367c28e109d5b01cc03b8e549d3708641098e111f0a39822b8c7a90ae1378613e827b0d36378274cc00f0016080a748c7590e720c249294e8f8aca1cbc14e94ff2dd504c61ae8131234a4b5a2c6c6bd0b192daea918b6a96e3548c5b84e8b834a423a260c505098139de17597008f571c9c3d54a5b8a16296a06fc0df142d3896a9191c09c2b548c79e4ddb8082521a6ecc6d524910c0e2a183029bab0bfcb9a4dcf844e49626e6c315250d372627f97129b8f1cc4b6b4d95aa463852605d52318153206a918c8086670ce41994d7f80b64b426b7c03b28b935b6a7d91888aab52442aa4c9589323252194c7d30651357e1a79686985b0dbc6164cffaa4653f266fc0e72839324e249954a94fb0b9453e4c61aa463cd261fd52319fd1c0e2268702987715442ec9496984319ecb554c198d76457c133867f03264e6c5244a13851a3acc1458ea106ba377c1c8839302da05ac0b88cf71b0a3bdc16d805b244a284c785833910023c4a607c70f0e4253e2487c90f1d612856146828b1ada35bc6af8d7b1afe0d7416e8a1481bf037c5164c078cfe157a52fd1450d6d2966363934e9463023467b4a2b845e115a512d5dd27bd287e0bc86f8943b178c94d4a19ab6e0f82501c6d120d128062f9915e93f7050c90349f3851a0a2c35549f185ba303a4f7d0b72d9927b633f86f887830e841e049eb839623324f2c6c52c1d275e33a88cc91930c743e583fc843f064c21881cb043e552446449d5892651424e3c50b1cd920b635c924e897b2774516870f0022008c390882d037a12f23ddc28d0032008c14881ff29da080a25ec19f1c1d0f8e1f184bc8e3b126c08b46abadd2575475582db1d2d162e38b870f051a0a2c7508eb305ba0b6c7858d9519ed12762dc84c71fad11c600880230d7606fa219c6fb07d5109e21384331c621434714443389f614047154427999e333427a8cd0884719cc11142bb83860f4206fc433146d006e008801f0226296408b4007800e1c3c3908824800f007c008800702ae006c6c081130576037c256960b1bb6594450440df803e004400c8c9318c20a2c74e8ec318be0a3c14880de8577007c0088019192631841458e9d1d86317c1478291095e037e243825f1c1e0ef45164007800e0b5c00d81570e1e0a340088721003e0fb422380df022e209c75782bb06260c447838cf30e96016c16088f112ee0b5c862828d1d5e1d2c1458e9d0e560e6c3ed85d70ef6146477942bb800e1c3c3908447104e055c008801f07da006c22580df022e108c25682bb06b20a34757871d0e1e0c4c188838906ea3c1c67987bb1e2a1d2c48891c31e1d0aee1458e9d02ae004400f8113051e31841268291090e097c707803906b20a3475782d70e3a1c3c6ed806106260c441c482bb1e0e33cc3dd88f30e561d2c78790e32162523c4f5442382ae582c6ed8311073633cc0ae85d71de5001e5108a17000e006c0ab849d0022007c08981170d7a0a3400c829105160e541cf84ad22f2109c2388e8d21ae108c0608e970bd22a9440093b088e30e7c008801f0226045c35e870f051a0064145858b21ae0b641738a0f1d5641fc40584711e39162e146828b2606202c763449d851a0a2c6b68d6f05b235c2003c01b02ae1c5c387828d0022006414580071ada35bc50b82dd05b60e7c6bd8cbf157e2a946ca88011aea35cc6bb89291af9037e3878721104e3602003ca1702ae004400f8113000e126438787210516037c4138e9c81bf055c008801f0226001c24c82931459001e0ab8011003e044c08b86bd049a1c5c387828d00321c84148828b04ce285c1ca84ad000e30ec61f82db180e08c44ba401b82ae12741ca849d02ae037c136960b1442038c073801b01b2004400c858b1b963ce40ac812919c628ac4f889c70d5602fa2c5c49d01be162c51049c781ce174c515458b82ae09b4b0580d905160c441cd8f27100e203c2c587c182b233da06fca090dae41dc51080e301ce03644fa80df1485127651080e301ce127406c90c5142e282452189f50522472422580de8b17371c19c8dd680372884218849d01b20a34008802305220a2c073858b13ae109c212801b0f8227944f68339148617a4749858f02be337c06f81b90a7227544e38dfa93db03640088023148617a4777858f02be33bc06f81b90a722754705821b1df5279614580d902ae004400c80bf24ae3a444f2833919de057c777880d13d927961458cdf02be3a4c406966113ca3a5a3e0c28b01b2055c00880190f8202fc92b8e9113de0ce466f89eb011a297a4f5c7a113d527be218871719de3c3c87089edacc23c144f2c50714311f063e080e301ce036452194ef14061e842e98eee8f83038c07380d90b6a057c521858f01be280c3d085c919de280429c89ca81bf004401189f2803712742c589e50e3a1c3c4f789ed0f76055c0088019017a02fc2da871d0e2e1c3c146872105161f6c3c083890fe620143e08f0b01be3a2c6e3874b003616c42918e8e81bf13cc06f872b143a25e4871829f221e0ed44fd4a1d8ef61d1c78c49fb8e1e00440118721037a20b470749ed893a162c21880d90e3a1c3c00880230f761f04400966113da27ce35e89a893df1c7438787bb100e201477b49e581b2055c00880190516) (q (ReplayFast.packedGroup 6 0x4c62808b86806714dc6ee89971e9a360c76280331b9a33d445f813105ae0c2417e8e9f077a32c2098c9971b06203439b8f730fee480c3af8f171dce3ac416f813080ff080c6ee87371c223c0403f8cf51bd6011429d8315264625a47738f17096e018c3a78a71132e1e1c0bc8d831d62030401980cb050e01b47308e5502fe224a538cdeb0e6e14ec979407f9e02080c6ee8e110102015c016821900fe300416b831306120bf476282431d3e0ef46588ef5195e145c04a895d114a3b9c8718521053e29c4397924f02f532c67588ddd00ae265c6c19733114a228c87188f105320a7c14e83310dfa3c4415f94552e6d30066ee8737180220344cb85330fee480c6c18f171dce14147924c019bba020477a8caf0a2e2574773920310163c7a4aec057012a228c89091551e463ac48ee8f1680ff38447808219005a080c6ee80570102002c03f8e6100f601e47738eb10a0a1d5c4ae8c01195e4562600c737132e14cc3fb8d831e4a3c5a4aec505005a015c16b8313061249845c38ec51d3e229477a90e3132e4bac8e28d8306723c4203fce111e02086401682031bba015c04081c3047601fc16b831305fa3b1475881d51962024c6c18997195d01fe0408f0106e63a7c2d28eb100fe0b6c3ae852115ba3dcc28b8ef48b4b377402b80810ebe01f47b98ee71caa32bc282923a86e702047808ddd2db6360c0ac88f700fe194472a875f14ea3dcc0bd42039c22080c005807300d601dc03a8e6119ea3b9c758820b005a257474f83091bda573c2d28f011d5a14141b9913522a11696184853725f63c7a101c2031d3e1694b908f008b4b31941018e9f11ee3b9c7128eb100a238442d28cf5005a086428283091bda573c7af8373adb6360c02d8c65288e0254762815702be33fc1b98ef491ef148490d45a58a76486a101ce1104064844758459da91a3c42101c58519ea0b6c2ce8ee70a4246d42d3859b0c2e3c5c77a8751040605ac6c18e8f1e223d9c1898ec50b4a23dc28b91a51cc116762c28cf505b600e4142873718ca319c25b875712e63bd44cb85331b06167c78b8c011d3614147808f4d1d8a425c788872f06720a743c890b111ce25bc1fa88131cc216742cb84d1228a43aa84bc5330afa436a74dc2db23c5300610b82191d8a3d3478049738eae161467a82db04061404953495d8b0a33d416d802f0e6e002c03980771cc23b9ca3292b11e01080e2028f090b0a33d416d820306263b144ae84f30a02145c7738f01236a169c8a4863d0c2e3c5c708963d1cc125762028f090b0a33d410183131d8a22fc16d802f00b602644518f1b12ba38448cd85210c8525762028f0904060c4c762858519ea00bc02d82db117e026445188a521c60ef414f872f1e2220048fb86438b123b9a2d2c58519ea00bc16d805b117e026445290e31e36228c89088f10e6e3194633861722a23b9c290919b0b4e16947088f17077a1d44268829f1cce1cbc7308f110c86118a45fc21d042e3c048a48e1084071014784858519ea0b6c017805b0e6e319c45f89730a4214dc7738f0128ca39846008e11009e0614101861725a6454497f83ed1276082486888a904f25bcc6c1895d09b255dc0dc4203880a3c242c28cf505b600bc4b985211dce14dc78094651cc222fc6008e11030a016c6328c672256228cb7980991b06082474d895d22ee080c2579096a2571014784858519ea25cc2908ee7117e1622600c4051e12161467a82db1e02016cb7d4973880a3c242c28cf505b622fc39b8a9502be135c6c148bf8e6e140428b8ee71e963c022c2c06b02da0c54552440592e6360c067816b04923c443f1840519ea161428a92d08b0b01ac0b5804b05ba1d2c395877b12f225dc87188f10b123b9c29180c1017e0c44762910f1cce4a1a202c9731b0605ac06782491e221f8c02582dd0e961cac08f8c6318ca319c02d802f0a325124b8c897912ee25f487188f1114e021c14f82c101320cc419b83350742128442588bf259615e42c2891328f210147738213039e3c0428f91eb17c125ce08f8c6312e633d402d851902be4894600497385ba1cac035816d008a44ac77380690e323c5c1ba93490a723c049a789731e714d3e16e8ee700d21cac38c8f17017631ec78f5349808a030498fc3111d8a2154968cf01258f46e478d512b808a05b403582dd0b4e148c78b80c11d1e0c447888ec50e7a44ac8af52879c2208947305259a4923c5a929c5a71bb9493e8a08f10a493166477a51d38b323c5a8e1d44f1e2147063ab8069186623cc49982c12e2245428d2c63d1e010f6e3a387e105ae142c9718979217e1ca44e3907b00623a7c1838cf487970b5c85d8f1b27a24c7c1ed83cb1d8a09848c4c2eb19e939962b087e10e8e142c732875520f600ec74f8e11217749fc78d4e658f22249c4959121130a247c26e87d10b9612a4ba547aba59e3c5c76282fb05ce3a7c02194a71e22457c29c853f1dae3bd42b08f1b24fe39941ed83cb1c22098401d83310eaa42ec3d5515f90aa3c028a9c06f0086318285ecf0105ae319463388551e3e3b1478d80c71d3e0b7475890bd1b8f1db48af8ddd259e3c5c76b8f0109e63b9c2a2920902f2203c49991d321c60cc43068dc71c220ed48a9515f82da4a841b7876b073a203c2a250d782da3cf442a8f1f1d8a3c6c40780c7073e0e7474f833106de) (ReplayFast.packedGroup 6 0x228c478891106b2229c4be88a521c60b8c3a5803909e6020401780872e5e101419887db0fc63c442c3817b07351bf6150802c8b27016c171803909e6020401685931d3e00bc41e809904121bf42988f01042639841508727830a013c2bf857b1352047237ecef5080a32ba2c9c7f7057d0b561829116857f0b8c01c84f3005a3b145fb8e9f05aa0afc6c18583869a0ad478d42d5805a228c4788a731cc23c6c0c294a1056a416ca2942bf8056016c27996f3288e0afa0d3c07d034d0afe77a85311e0109fe179911680ff00b40278c6500fe0bac1748ec518c23a7a03fc1a71dce1d24146803909e600b4632807f1e2e1d941b8925512620bc47628e9f10aa00bc78085311dea04c46ee82bf02ae057c6c18f8504fe0b548b842bf805e50da03fc1a71dce1d24040803909e61db4016804f18ca01fc780854b10aa3b1417c8c611d3e0afc6c185831cc2084c2ad913518a5160e146802d009e06149898415059a0d640a3972b1bb90afe016857f0543528478d4203a412377203fc05d007214c477a87191ede1c9c03f41a7851a00e4279802d18ca147c28e8f011dea069c78b87470fc22dac74f82e9005e5cbc4be88a72e6237741b78f2f05f23b1410e972d010a39847c28d82834f069c4988ec4834f00e428f915e807300b4019d19b1e3500b60198f09005a3b14150803905ce080a01ccf1b054200e4773802d1d8a069c0198f091c2246e467a921b0a0e5c2c4748e9e854300e4773802d1d8a069c0198f091c2213cc29c8cf505d6017445f4039834e147c01c8203a4363a7a01cc1a700724b1c67a40519cde5b0c0bc87631dea1f8478b4039807200b476280331e12014475882bf17ed01460168ec51c22085c04080331e12443c47688a711ce230c17381a70a3e3194633903f2ae246fc73086170c6201640bf972d268607641018157195e0fb42cc85952dda48b4861858321bd00e60168ec5034e00cc7848e1118ca1d243a587471dce3ac478b851f16d640fc8df92cf06e23a7c730861719ea430c8878059041605fc1f69492805b00cc784802d006b1d2449b8ee6805b069c0198f091c22319463382a11d620be42c98cf5006a00b474f80510e8a3ccc5b58c611b160ac4773807500f2360c1a285071bba398464d815904161bf201ac1a705423ac417c859319ea00cc784872b05d200d46c1889324aa3c5c41580390a3e14c47738ef500ba1c62415c0331e12069c17c859319ea146477a857f28b23c6a01cc2a11d620be40d3859319ea224c92a8f1700663c2417480351b06450478887910fba1cac7088039050a286cb97897921c625c414f88131e360ed4415489380663c241748e110072069c03a807d1bba3b9c0988ef50a6241cc78d4593808a14e411b8e70806b0a8475882f9034e384478d91b919ea164c4b48d9924ba39846ee8cb90069164e0198f091c22164c28c88c51dea438c460459389e60be42838ee724b648b48df92131cc10a8678d88930096360c3fb8e9f00663c2416e82a10b2633d402d81a71c22319463389692de6366477a88ef1cc125a60198f090e56384401c88a5114e438c4be8087053a1dec1988f110fb646f2449c7f71d3e00cc78482dd0542164c67a805b1c2200e40d38c631126360c78d8741244e147c2988ee71dea3dbc0988d7f2de5224e3fb8e9f0b2633d478d80331e120b747088039034e1d0426c92270afe147c77a8ee7080a04c46ee4593a58e069a150c7f71d3e069c0198f09057e33d4022831105410afe27980331e120b7415b805b0a0e14647738ef51126012c2cc8d831182239c4788593057d23060d3829d2385224ea428f1111260ce45068d82912700cc78482dd1c2200e415b808711ce23c415f85990b27166cb9b43b98e0e1352150c4f3046e030c65580711dea13fc77341a791823b1444980331e120a8477388c11d8a24dc78081a719ea38440168c630e560ba44b48eb100b6164c1dc88a51146070c87188f104760a7c16083b507da114a4b4c0331e12069c67a82e90e560a8477388c11d8a24dc7088f010432146c016925b00fa0be4730823b24aa2b7479780591e2e14741b78ef5195e25fa49bc74b0e8e3ac478b807d12630be492a48c18066457c78442a19c223c040d38cf500663c2428d805d05423b1417588bf92625c2a150c0331e12384478081a719ea0a84449ce9f0fef014489842a1886201743a484db0432146c0168c630e560ba404c88a51146438c890829f09c6156c1da8e5507723ac417c841508a1069e78080331e12384402287f71d3e1cac44983bd1dce1d2442a8ec5062222fc49989371276230487188c711f625a40d38e61045649a422b8eb107da0b748f341a780720a140bf8067041e187c9268d6907da032422b8451016e0ed415081a70662036c12a81131b0525a6b938f1a917f00cc7848749008a156c7308e171b0e14d40b68ef51b923772449c04500663c2427985030a2a3b9c77a807102f23cf406047f780663c247808f390f0f031c78d459da2aa3ac21ded29d1e35080e28c859b1de9024e283976880ff16746c1403384061cdc708807f0a6e00cc0498cf51bd64bca049ce11040601fc0198ef51bba024c1de92f71eb51bf67918f16877b1cdc7a5409382ba00b402b82d706260c2417e8ec51d3e3ac445f83bd012622940ea90e31cc20a7c8d086fd1dce)))) (q (q (ReplayFast.packedGroup 6 0xfc04d802b1dae01bc0168e110c1a3c042a18c9f018600b43af823d0a8602ce8d48f1a813700ac76b806f005a3844507822d010b18347804039a59e3c5a016c75f051a3194633802d0c2e00e467a830300de565c02092ed1e0250ec2568e55030a08946ed92fd0836009c30d906b06561a9c24380d704be047201cc09b007239840158ed702723bd428680810ebe319463380851d8a48446ee8caf025e0b3c207840b12be3c440598f171e3e4afc9218c7a810b00ac76b87310a1a00c4172972d1e36229485f90e3182644747888331017900e609c8ef50ebe0a3463281851cae01e4a948ec516e20d640648e9f00723b9c8d08f01043a02140158ed70a1a00c402b815d21ba02646c188a3008e22cc92580268073319403c8b711d3e395c762875f2a5203240c2802b1dae04e477a850d0062020414684db00ba437479a8d831bba32bc0238039012e151c4528229294504e63af8f1b0e6a20343c2402d805a04e40d3c18310123c7a0c1d6c71e3504e60158ed7005a44e474f8ef5027250ec797805500de3b9c67a84fb09be24cc85f8c131e221ccc4008300827300b409c8cf504623c6c1ec8458827300b489c8e9f010a3bd4097c15d00563b5c28683711e2e00cc059c5612b6a1f7c05940399dea05740158ed70a1a060a016c75f00563b5c762802d19ea00e49088ddd025e3bd4657850d027203240c1ca95071651341b88b891e221f7c78b413980563b5c286805700623cbca948ee71cc2084491d412f9ed600e60168cf51d8a319427980391dce14ac293807d1e5e3c045b880c91d3e48440158ed71e3633d477a8ddd195e015c7ab913f114a0cc485f8c131e2202f67358f1e807313cc0158ed7005a33d40188ec50ebe136c02e80392d9650eca9482cf1bba3984a118211017a32bc91d40bd8a7a09043288ae715aa04a42ef8a7480734844762802d19ea032427980bd007103266328c6705ca3a7c0268ded2b9e0db41e49080817b00b467a805d09e63b1429e8f0109be24ec454944101373c6c93f8e9e807333d402e802b1dae00c46579235012d00b6146806f008250ec1ac802d245606146ed84f30a5e009c0ab81391dce03246ee80632442137a016c06f28761d7cacb84ad18ca365474f8e611c9e10a401684f30a8214bc77a8ee700ce00e2042d2111bb900e60158ed709be24cc85f95b50067257c788402d80820a34037875f2b2e0ebc013847d287612b46328c6723a2310c9c7402b805633d401c8f09005a4874758402d805a00e478491491e0200ac67a853b00663b9c15b80690eae02149158e611caa16145fc8a712e6e32ac11884e51d8a24ec1fa82c2810b00e4784802b00ff0c5467a403980663b9c0158cf5005a00e4279807f1d3e021404d8935116e02f46ee8063034e01b41128ddb141e055c6c180cb025e09b497e90d10c2e0fb40c18eb105ba4b4a0c1c0331dce1d2401c84f3017a37740158cf5010a00b40d38ddb02ae14d477a806d00fe3a7c1128a0f1b06032c911835900c61cac96790d90305069e0158cf5007214d401980bd034e363c75841a7806600ac67a80390a723c0472a8e61013624ec47d808500fe3a7c2798ee7005a0b7453992d31d8a0fb478d823107b211520c1cf170f561c6205ec07f1d3e00cc773802b19ea00e429a8ef5010a1cac016804f00d610140b68eb1017a376c96782311cc23c5c3d58768813702140158cf5007214d477a85391e0213cc0198ee70e9200b42ad8dc91cc237740b68dda810b00ac98f8cf480ff00e40158cf5005a3c6ca5082b507be49fc82d80bb037500ce01583bd19e900ae03f8f0901363a7c01588f71dcd00ae016807f1e12026c74f91391d8a319402780331cc2385475882df00b60a1c8a48f01043a0a2c0c98c63096e14140d38ddd1f0a004c6c180c90056021444589af25fe22944518619115a23c48f383f307de060c90d92670a66156477a815f01de03c4248831d08d1069e04d8e9f00fe3c24632802d009e00cc7308e151d621d5c8a48f010a0a44e476282df134e3c5c3ac83092db63dcc6c18ef5005604c2019c02d00fe3c248a48f0101363a7c89c8ec5043a020463281c3048200cc77389a11d622dc417b807506e500ce016807f1e121484019409b805a01fc7848737009e026c8c18ee6813700bc016807f1e12452478080810a0a026c16b82db05ca3ac476292110ebe395c6ee8f731cc232bc10985a512b9026e016807f1e124524780850500ba136c017809b1cc2395410996fc8137026c758802d00fe3c248a48f010a0a00bc0408e5700f23b1410e8f1b233614cc9088ddd195e257204dc02d00fe3c2439b804f01363bd42999226813700bc016807f1e12452478094650eae39840988ddd00e625ca03fc02d05420a7475881a71dce00e42798081005a132c15f8ef505aa3a7c03f827f00ea01e47628ddd195e39846e4913501350b5614e8eb1034e3b9c3a482e9005e04c46ee807500fd0afe01c84f3005a14c42bf857d1e02360c78882bf1d3e0ba4a1e820904261c9c73042bf8af615fc01c853109960a747588081005a013c03f827f002e01e412089a903710a7601c84f3005a1d2c17182bf0b26229445190e322421bf416a85310a3a15fc2be8f011dce360c788855b053a39846e78e9e85ab00e437e84cb057e00b42c382d51d3d161e77a86fd0b26) (q (ReplayFast.packedGroup 6 0x438c04390bf291201fc3d48f1080ff1f6c0168f0905ba1d2c0158ed70e521fcc4038f171dea51d49518d83138a3772019c02b1dae00f40168f0905ba1ca401983111d8a01fc499893b21c623ec14f843723cd01fe0168f0900d2498a019c06900563b5c0168f0900663bd40bc9263007a0b743a58933127624e487188fb12fa021c96b92e306620d643ed8398806700ac76b803d005a3c2416e872913162a540b9816d1b0637744f091d51b9100b60158ed7005a3ac40198cf500fe026c04e8e9f010a384404a8231017a482c0628cab00e205cc77a8ee71b0645548ea824a817b00b4758809d1d3e00cc67a80851c220254118809b00fe00ac76b85410a5e3bd47739155126624a485f8f1120f6092c2ac8d8302e6358204ac0851c22027474f809b006633d40168eb100563b5c76282d9017a3c0404a852f1dce473c8e08e60812b027474f802d1d623b1416c80851c22026c03f803319ea48ac04a40bd813a3a7c0168eb11d8a0b640198cf5010a3844020809b00fe150c8d680959eb23982042c02d1d62027474f809b00fe00cc67a802b1dae021476282d914da18344738f012242150c04a80ee810b00ac76b8085005a026c03f803319ea00ac76b854323323d34b8e92990f163bd43fc838b1002533cb9b858f177102760198cf50f0e0272059c2d31e2d02760198cf5013a3c047348e610a86026c0168eb11d8a10ac1fa8bcc813b02cc04e8e10816700ac3068ed6813b01fc85d409b813601fe019807e813713cc0198cf500563b5c04a8ee709ea373477a40958eba02ca019c02b1dae00cc76280950a2214347808f4d1de9025604a80331d8a3c6c18987351b11025604e8f1b005a3ac40198ec5012a44e474f83131e2e026c788879100563b5c3968751050e12d48fd871310261e144b7880d124e304c77a4095812a029e01580f11dad026e04a80331d8a00b4758802b1dae026c16d80a6813702540198ec500563b5c04d80a79d3e44e4078409b805a3ac478b80331d8a00ac76b80310e620c4c400809b1dea029c6c18f511bba166c0b88ee7073e0cc46f3911c814f0d4c7a7409b812a00b4758805b00563b5c3068e11100200cc76283130ea200c45fe8f531b0637741a9816b017a52041cc409580663b140168eb100b600ac76b80311e02025474f82db06263d3477a8bfd1b06026c78b8f531bba05ac04e8f4b1dce4aac49483591e2220041a98398813b1cd478d409b9e0200cc762802d1d62025474f8f4d1dea0c4c0158ed7014e1fe4788878b182614ac3218926812b00cc7628f010e720c347a58ee700663b141868739005a3ac402d802b1dae5b6c7a68d831dea057c6c48f1706f61f6c3ef87851e221c4c8898f1a806700b4758805b00563b5c01882df012a00cc47c88a71272511c04c8f01042239848d080ee812b025474f802b1dae13cc27d850d1dce3bd43ae947e806700b475882df00b600ac76b80310066249c49788a9288e026478082111cc24684321403380663b9c04a8e9f005a3ac416f805b00563b5c01880810136377406485991dea32bc04b809d1cc225840ea84c91c2215841848c971e2102760158ed700663b9c04a8e9f23423c0478d809d01e31834708409d861249fa04dc0331dce025474f802d1d620b7c0158ed70b4e3c5c3a88e671cc20c24b6d91a11b063c04b78860d1e22325c7084033812a3a7c145802d1d620b7c02d802b1dae00c44ad92d723ce39841ac83ed013624ec45494470066026404b8f011c2208240ab804d030a027420981fc813b025474f802d1d620b7c02d8081195e032429e8e90813700b42ce4095805a3ac416f805b00563b5c0188731012a46bc708809b114a228c85f90e32242455c14f8331076e0eec05e8ef5013a166c077d1551dcd027678d8735066200ac76b907b0ab24484478802d1d621cc414384b518c63774064809d1e220cd43ce85991dce1d5c96b915112de0d6c2ff8921102d03267588f172e6e3d8205ec02b1dae41ec2ac802d1d62016c0188bfd1826360c78880472472300c78b8f531bb9026e0168eb100b600ac76b8095235e384416f843100620204a23972d0132025c7808e61041206148d08ee701363bd46578f3500221eeca5186171266454204dc02d1d6200ac76b8731101a14f46f3829f076a3c6ca1590e0812b00ac76b84f309f614347738ef50eba20348708f1a805b0bf4016403389f65c2a016c02b1dae00b4708809b19ea00cc04a8e9f242220346ee8057017a3b147b191ae817b069c0194095812a026c67a92112db637740ac8d82812b00cc05e809b19ea00ac76b802d1c2200ec3af9211101a377402b8095114a438c0c18ec501924b0474f40c985ca29b204ac80d1ec60252019c02d1c2200ac76b809b19ea3bd428680c900663b1453e8e9f017a00ec90896db1bba360c02b80cb0ac6025445290bf115a132407787011add03269088cae8067026c67a8e571cc201640158ed70a1a02f40168e110076025445290bf1e3603246c194711d3e304c01940c980563b5c1258e9f07ae1f0a05ec09b19ea00b4708821704163b1472b8e60813700ac76b802d1c2200ec6328d9500de3a7ca1d83590136360c9088ddd0196373477a856302b64b3c78b80bd01e20ce4788944d09e614bc91e8ee6817b158c39888b1115e260c49596eb04963c44279944c8137) (ReplayFast.packedGroup 6 0x2ce16b803300563b5c0168f0901663a7c1748cf5217a4b3c296853f1e2e3b9c7328ef4816700cc05e82d700563b5c0168f090e52319405992551e2e1f7463080491b065bc42b3892b1302485419883ca817b00b47848ec50f564622059c2d7005a3c240158ed718ca319c00a800b00ea01bc03e8ddd19ea3b9c1758ec51e6602f41a683451b06326c05996f0817b3ccc15682b1078a1c1c384896d059e0cbc58d409b8e7e0d3c9ec82af001a002c1e783c5213225b4388832f16360b32042c02b1dae00b4784872900b25bdc60192651d3e011c5828e10806700cc67a802b1dae00b47848729013642fc05e8ee7010a03240978f1b034e3c44b788d8303aa1dec4be88a702723b1442a8e771e023c7c73086ef2c9d04e60158ed7005a3c240198cf51e36026c85f81a71e225bc46c181d50062522487181391d3e1ea48ab413980563b5c042803319ea3c6c04d90bf034e3c44b788d8303aa04e41828b8883ab00b478482d705d60ba476294711d3d04e609c80c8834f3c6c064802d1e1200ac76b803319ea00c404d90bf2912156478f880323e504be0168f090e8e474a064cf1f006633d40158ed7005a3c24018809b217e522477a85631b061d5478880c9010a1564394812f1e2e1d1c3bd897d114e5cc46ee81832dee3a7a0c1c02b1dae00dc78d40c9805a3c2416b80c8825f00ac76b803319ea00c404d90bf005a3c2477a8755224e3c42042c02d1e1200ac76b803319ea00c404d90bf025e3bd43f087551e2e0214788412f805a3c243ed80bd1dce00ac76b803319ea00c404d90bf29121564871859901e33c5c3ee80ef83063c4205ec02d1e1200ac76b803319ea00c404d90bf291215643948749017a3ac417184091e0203bc97187db025e03c477a412f80624b22078cf1f0dde4a9c2fd40ef8e9201744bb897d2242229c27192650c2e491a05ec02d1e121d240158ed7006633d4018809b217e52242ac80ef1d8a30941758f012e1e3c6c78f92e30fb647cc78896ff1dea1bbcb7880bd0bf503be0198cf500ba00b4784802b1dae00c404d90bf29121ca417c80f11e2e04bc77a87190ac61d54077412f81e23c5c17c802d1e1200ac76b803319ea00c404d90bf29121564871812f100e060e3df815d805a3c240158ed706620d3c74f82e922ad04be0168f0900563b5c04d90bf1e221f74b788d83025e04e64078f1e825f00b4784803319ea2e241748e9f28e23c6a078c2f9006633d402e802d1e1200ac76b8031013642fca44855918ca319c3b285d112620dc41678ddd002a002c205840f24c624ec45480f11dea1ff40978f112de2360c0bb91d7022d04be3ca91091e3503c60158ed7006200b478485630eaa5cc4077cd831e22032617492451d3d02f60bb8d82813700cc67a802d1e1200ac76b8933130e026c16b82eb05c60ba43ba87711d8a3ac474f80bd18ca319c7978f5506b20dc41a583cf1e2e4f1c3e887911e21026e47988a5006633d40158ed7005a3c2404d8f01081221547738f1b1d8a24dc02c92650c1a08241098e111cc20f6492d84531d620fb4160405980b60164758925b1cc1026e452802b1dae00cc67a80311e3e026c104809900b6016402e8eb11cc25d7c77340bd89c23b9a053c02d1e120d641b889111d6100d601680351e11026e4bc88a500563b5c0168f090e52026c3bd87490e8e3b9c05e8f16813722940168f090ede029c77380bd1e2e1f8404d40bd80563b5c0198cf5006200b478485a71bba5cc492440a7926600ac76b803309c233d204dc4011de900de85f90e320f6455c2ac833118e500ce04d802d1e1200cc758802b1dae4b3c1d38f171b0600dc64c8f1128de3c7a04dc09b1dce00cc758802d1e1200ac76b82d701923a7c1738ec5259e0e9c78b8d83014e3c0411b9299195602f2053c0331d6200b478480c91d3e0b9c7628dd5014d032604d8ee700663ac417a8043005a3c240158ed7259e0e9c4ca81791e2e360c05ecddd1dea1f84b8b409b80663ac48df957100de0a340158ed705f60e9c79795df00a23c0404d80f0813b0ebc9f7409b808248ac01381890c9d01461d382fb1e5e577c1b68359245a0fb43b592a11bba46fc30b806f051a00b47848c830c7a3844730817f00be01447629439041a0ebc0ec8027118a010c871910f1d3d01461d38d83019600ac76b8037096a31948a991db1d3e055c142888c806700b478480331d3e014417080958f0e3b12028c0331d3e014403fd4a71e2101460198e9f005a3c243a5802b1dae1ca4028877b12f242fcb788d8300fe3b9c18381731e5101fe0158ed7005a3c243a587290dfe01460198e9f008600b4784802b1dae1f8c77a8307137605e46558ee70182014485f96f11b060d343be969d15320ab2028c0691266498a019c02d1e121d2c0158ed705ba00cc773807f12f24b8c0288f110fc61f7492c4051805a3c2416e805116f102168938f1e80a300b4784874b05ba00cc773807f12f23c6c39d802b1dae4b8c3ed88f306223cf47628f0114e6398431e822d2d8601443468711007e23943dc407f80563b5c01e802d1e120b7485f90e32912021c2ac833100fe02143df8f10810b01fc0168f0905ba00ac76b8729007a438c14f8087217e52243a58287010212d43aa87a70ace1e8c77a8601074a205c0bc88bd02ce2aea03fc02d1e120b740158ed7007a))) (q (ReplayFast.packedGroup 6 0x2144e6870f00220064011872113ba025c35d809b0cae021c50489a9097a1264a6d88252a5a25d4679808b043e285c2238a36810f026c04b86bb010a01644e686d1010e1bdc40586bb0cae277438b870f00220a3c00c8721003e029c01b88251492210cab58837145a32f424c8c89093e3062053c9dd0e2e1c3c00880190e4202fc51e808d014e50b44128a37108a20e46ad40a7947a1c5c00c8721149213c442188371a8a354c27f8d388137025c0428059139a1aec4ee809b0be600dc95a8a492a82282204dc9dd0022006405f8a3d011a19f46754097810a273402c809b012e27d44ee870f0022008c3908827145a06dc0cc8e0e813727d406c95c0812f27d4147828b012e038c0728a211486125c3da8356812f1c3c39088251b0102164e687170e1e004400c872105220a2c00f808527f227d404380970d0a1a044129227147a13c452b8497022628840718db31b7a13d46db4097810a4fe44fa8495256626d444e89cb13ea2734a558a42810f178402c4085810a28b4504848f010e1a045248095a6765b3a043c9cd0e1e1c844138a2d012e123c02c80951396021c0c988691362253c8478a490d9a4d4c40786f4812b272c04a40978d721aec04ad413148627d40728d80810b1c3c390882700b2273404a80850d721aec2389413145a27d452181a501ca359204ad34b0cae1a045168a37149210dc363830e810f1aec008801f04ce1c7495740858da25ca440786f280ff070ca8e405b822659fa02cc87b181d015e342855e803712640d8801b27b50146831905f07a24e0ca68403d8d56202c52040399bbe1f046c240378cfe464a01ac83726da19a4b0c40338842106c243402d80be032c446402b80563b5c0168f09006613cc27c850b0a26143c7738ef519ea3c0401a80511376243a01ac02d1e1200ac76b80330a2633d42858ef509f23b9c01a89bb1d3d00d601a8ec5006613cc0158ed7005a3c242858ef509f23b9c097850f1e02144c67a8037045a08cc7308e11221e239c4788e6700a23ac201bc0351d8a00cc279802b1dae00b4784850b1dea13e4773812f0a2633d4038850f1e0201440bc8eb1246202fc708800f221e239c4788e671cc218f42cd9206806b00b4784802b1dae00cc2898cf50a163bd42878f0109e608dcbb2403380563b5c0168f09006e33d4018803d1dea00cc45290bf29125bfc4f085591e22360c78f8353100a1efa019c0351d8a00b40158037006600f42a48ef51dae33d4018807f1e121ca4b988e771bba398402b805b1d620a343b5836f2a5200e41788f171d3e1d1c1ed87e10ac61dec6c189791f0a438c8878e1080af00b4019802b006e00f42a4854d19ea00d47628ed71e1239dc730863d006201fc77a97311bba0264b798209042e360c3dd8f0c806b00b4019802b006e00f42a48ef51dae33d4018807f1e1200d402c805712f225f485f88a729125bfc4f080970ab23c446c185c1010a32ba02bc03719ea00b4019802b007a152402c80351dea3b5c03f8f0925c61f6c3f087e31e2e3c4402b88a51146438c478815d014e060c1cb83051d3d015e0168033005600dc01e85491dae33d4018807f012e169c657403d806e33d403f803300563b5c0168f090bb600f445188f122425c3477385250b32166c2738f011e2e377480f8eb110aa19b432e8ec505f22e3201ec03719ea01fc019802d1e1200ac76b803d0a4a166c27384eb1e02377402b860d24ca38441048213258a398201ec0330bbe17740158ed7006e33d4018807f005a3c24773805d0e9249949318933127624e485f90e311f625f4a4492e3007a377492e8d83012a029c04d87a3010e3a7c1a68399060a0bc47628eb1087a478204dc0330bba174c01b80ef19e902560168f091dce1d2403f802b1dae00dc67a805d24c624e44be92e31266438c01985dd0ba603c201ec03719ea00cc2e990e300fe00b4784802b1dae4b8c2ee859f01e100ee38690688073015c929403780fe00ac76b802d1e121ca401b8f11012a3bd43f185610072271c2d8803b007a360c70885831d3d00e60168f090e961d1c01c8eb0812b01fc019802d1e1200ac76b853f02f214a47808ee71e7a21547628f1b1e3e031c407839f1d3e0cc46e39074806f529c74f80371e2e3c6c3f9879500563b5c03f873b21561ee41988559125900de0158ed7294e3a7c01e807f006600b478487290e8e00dc736877b0ab225e44bb90e3224226148ab8331012a3bd42d88d83007e05cc4e2877d022e377400f920925463b9c758852d0ed60becacb8b611e020b44256860d06b23c6c70887d10e7608c4619878f0e462074214409580fe00cc0168f0900563b5c29f85291e023b9c86b8202806f00b4784802b1dae529c74f807f00661f8477a853f0a523c0477390d71e3637749048037126501fe019802d1e1200ac04a8f1101663c5c04d8cf500fe1f8477a853f2179026e05e8eb105ae00b47848c6518ce0bac1748ec501363a7a03fc0951e2202f4758803305ae00b4784802b1dae01bc03f8e9f05ce3b1485e852d0a7e08dc7738ef512ea360c1259717124e3774890836f24c643640338e6080ff025403f40bd805a02f478440b3805a3c240598eb1017b0b8c16e8cf5294e3a7a059c2d7005a3c246328c67017a026c9678e9f05d233d204ac02d1e1202cc75882e305ba0b8467a80951d3d) (q (ReplayFast.packedGroup 6 0x9a2c2c1b107564f6c15a81eb013e08ea209c87310ea20c43e284128027052400943d987b2073a292c49b26bd14860da821087b31b0c1ec44bb8c0e07c40d693108973077c0f482b4896f378425ac13d026e009a13dc4b1028e09ea162c2c5073d11a609e9422880f12bc55b43df93de42b21edc07125c10f661ec86dc839f073c52843d987be25921e5c2b9080d073e1ec83db097612dc51f8a4b0cb6073c4ef86c70796282c9a58a39094a20fc29243cb895614820e7c3d91496073c4fb8245033612d41ed8a3f0cb612ec308894b097612e4363891a839f0f6452583db147e196c25a84bb0b0a073c4aa894d0c21073e1ec8a4b0d8e0f6c51f865b097612dc1e586291416070c0e786d108d1161635d8193033e536c517452187b2292c1ed8521147d11a65298a3887e7329465343df929a0f7a1ecc5850d02195c1ed84b5097628fc4ef83d90c1e253c4d8869914aa11a44e785bb07e629144fb96492b7e288a234c5850cae12ec25a860f129e26c44a888d907b21a044ef8469148a441c511936b13ee066c24a958d04ad11a62c28657097612d4307894f13621a9c23489f68d4f591c24488688d330f6c51f85b90b8e29144e792b310d227dc244964687b3161432b869907b2282a34cc585285a28e412786cd096e20e4015949d0c7e18cc6258edb261e1ba42cb86b68c8718fc01545858d9a161452a937307b628fc35d864313ed1a3635c85ed0de516163ed83db147e1dcc33884b5096e1612321c67108d1186e43d882c8c33012c8db460184064c3a2d8c0010d6d16962358d068a43199c290459d8936235c07c826702160ada2c9c08d1a7904be1f6812e8b17211c015458789a6134400596988b0b3b3477c91f71db9160e0228071017d15f63b987e9277915ee0d4828a8ab719c4775453b8cfe4e1a294c6bb0936235c00382668a4f0c4c188854c825f211c0974521897612dc290452592b24db2290c83726da1b1c4ac451d89ce5a84a7995830c0a181c3fa961f04be133c10844e38d3a5a82270c9192bdd12f634e91d887e712d425d83f288e323441fb43f387e65362234c4b5097644bc95944558da21aec37b43db88aa292c36383db1416176c25d84b908d227dc122891b13564aca234c8370d8e12ec25b92b50cae43143138a2912ae26fc6f744558bb6139c01b85db07b6282c33f92b513ee1a7453195af13bd106e1f7811f04ea4d1c47188311386576420d44218be600da20dc5db0827139c8fc8c2a88171aec37943db87b2091c1ed85f30d9612ec25c865d1236292c4d5803725661aec4fb43db87b6272c36784130bea1b2c1ed8247097612e437986bb1236102c4d58a55080227da209c3db0abe1aec3658247096a12ec25c891b119e24f44d5840b0826272450285c126fd104e24a83f729ce274a205c9fd092a12ec25c891b1a09102635c90ce880b02dc0bd44018f3e51aa1ecc2470d960f621f9d33511a50fbe273939c87bf12d425d860e87b71b2c32b824707b312d425d84b9266a1a621e5c4bb096e073431443c99f76355416f8f88877b0ef47f684fb20210ef628985071fa50eee26d83a78baa483a1ccc66f215a4e944da86911286583a1bdc43d086e2baa1b9ceb51d7a13e475b40f180ee46d2053c0a701e10d6e0d482b4866b011429d92f4865f011cb0181b883eb1b440fa906886531d5c3b08c5280271b5c2a886bd04220c3423d847320d2004c133430d849a424c35b43058baa20a2181c32b01ad0c061f392f904850bde24d826885eb1b3c2ea927085e337fc16ac2d5033e069456142d59656066c57642d382ea00fc035915d034e5d8a167c1692a0d001e0038f848587001c9be42c1800e41b215fc0071a110ade003911e856b001c95e40f7800e03da009c00700250ab600395ec8543001c64a429d800e0ca2148c00719150a3e0038c86851b001c64241f5800e07d2145c00718f10a1e0038c7484ff001c638425f800e1f4a125c00718b5087e0038c568423001c2094147800e051a101c007188d07f600387ac83ab001c61b41b7800e30c20d3c007189d06660038c168307001c3914027800e009a0aec26304ca11ac09cc69b20d104be41d802a82271264b2340f1a99e35ca077cdab1f5615947de40dfa81e2af481585131a8d001e0038c0e8193041c35e86d702863d22063c66d11b5001e003887a817b176408395848167417c9f040a7a85e533cba1403d85b23e22011c441105d00467dd8f7f05ba3d0a003c0070716289c00880a7000e0a341458eb31d42284c16e8f190ff23c2a008c0a7007a001c2f2839107260e2c3fd880510164a7c0598173296a28540088a2113ea03b452140118022008c134826508d612644d4828d05220a2c1128231084a037c98140b3901627cc053c0070726285a01ec007072600f450b409b8926441c3d49180812f3bf44758f3105c63db201ec00702da0a34145803c810b1b0c00f405b8dae485a02cd063194d007e2e496e2803720e40154019a69a42b2003c085012e01644e6828d002200641458eb31d42001c50b8a410b160b7477b8f0b0b7e1fe44008abf154a290c8b293b0800f025c0428059139a0e241c78a271442001c51b801f00b628b400d969313b9016e2508493063a31a41d0891726d1007e5108011003e016c4fa4085810a293a04bc08510f9021e41b802a810b) (ReplayFast.packedGroup 6 0xc741fe89aa803f1a14204401b803e006c0128055167a43141f98b5a80ab0094041801f003643145ad86cb2c2e093435c86cf0aa2272c416868510f6038400087d7282a26ac35b82f502a2087c82f8641237e06a40c7818d2662099c9928bd0804b006c5578be7004a2cf435f94eb173e0e145f7402597ce020c00f8aaf0d7601545f7937527f22f9c34287c317c2131c2dd8795004901569fc8bc7091e1aec0d3401b9766007c0418aaf00aa2cf400d8b5b00b254145f3847111b9006e9a5801b17a1015602a801f01064fe435d8aaf0d9e178437986850f862f8477985bb17ce1c84066405580aa007c5578bb317de2cf43e584950616159a0d3d4e90ee6015c5f040558736007c04193f90d760824198870520b6069c17b87c300aa3c741ce9615069a0b5c0518f0f1d3a33cc397802f223a23b4453809909e6134c76a85110a1a3bfc3778ef28ecb13342c7470589365892301c7b71049049e418865713f102163018704803f1eac5578bed003e1d945cf8493024e02123b2c7ab070a007a042c76516b5007e5f68aaf17de007c0428bed155e2fbc2e4905b0fa5007e5f68aaf17de17245f390c50f3e2d6c36294dd003e259c5cf889b26ca0e045be4803a4e61b7a400c6c50e391eae5578bed17661eac0638b5a8ffb258c8d947ab8f56020c55787fd173e1c84a8d8b3c8ffb416c59e84950f762fb2390c6d72c2e1af400992ef0e423d22063c4a70252031a3fbc4950ec91fa61758d0e8fa728d459e47d1868a0d2c24347ab8f56020a3e0d52b23d91eee36187188f572abc5f68bb317ce16fc3d587ad16b51eae5578bed17661eec3d58b3c8f774fc45cf85bf0cda1b844b2896720ca22ec8568bc727b654dc06c80f902c60a1c08f92ee8f5b1b1444f91ec8f570fdc46889652d591e960628cf88f3b006c57b476f8322009a2cec6bb0b39073e43d918e805b073c0164009839e00223a3c1cf11091c160e7891c8c07073c448456f839e22222aec49b03e9020e0418afe88bf0ae46b14321ab5a51aa182d467270a2392053c0a7285d09660009146833b03942dd867304b1016602c950482830234add4123833647ba041c0832b5e2cf2090c2131cc503861c295bf173d020e07083050106048c066d649173e124c5ad8ca51a09020e182812301c2020c0e78aaf16b617843658be7048e1b3c3eb8385173e441c3d480e7135626cc831905f120225041e8836b27be53440e281c9023e04843a685af0a9e15bc48d833f13322054190814081070384091830517ce17840e78aaf17662d6c0948247148e1b2ca82934711ba23844718833106a253483289c3215a4f7c3e6870510d2219422f87a50aba15842b2891d1232033404181cf0cea1854301819d1121020e45d812901060582382c1cf178e4fc45cf8a470e8e2df41518e9310ca1e94382430581c2048c3b7879d17de2d6c2ea87ab255a0c123d5c79b0f42561c5cf43058baa1b3c856886b178e124ca0d8b9f02225464ac391a711ca0a349c2815109d60c123cecbef17ce1e7c55785c101c21e7477791f31de51e762ed879c8f4f545408b884b25c91e765f08be70ce6131c3bd8795a4f24404957477b9db21bbc766476f97de2d6c55790611765048e86280e1155e2ecc09186d10ede2e7c24993f117ce17b4346877b0aa21a2c993858d1072004c95d8bd08f1f1f0c779477b887a110c5e88bc70ee312640fa476f8d76126c13381f503262f442f092b50cae1d5641c843d276e0c3c307d5a71339048e0708bb3155e2fbc0918b9f27e2159e30d8be682cb43d447241238d76416c17b8be701b257e2070c76f15fe2abc3b8875501c2048c093d559070a2f9c5cf85bf220e1ea407389b3136a25044a189e70ad9048e5f78123010b02145cf412397de1b0c2e481230dbe2594832879f10c9048e82d8be681c32abc3bd8bb30ee22abc361871d039e12a43618b9f2c922f9cb56896320be21cc2df90d50f9e1f344b388bb12ca41944a68a470f1e05940b38123024e0384b3788650f4a159c30788150c064e823c7c08b071e2df23c3c1472bc91df62ab8dc48ef72eccb9c8bee8ee32bfc59e86c329b223444b2966f0db91dbe5868aaf0d1219d4092913a8ed3123ca2847558eaa2fb23b2c6c50e311d56557875516b61b0c57f876510fe2fbc6358c6d0b92007c36f8b9f12c62594831906522162f441bc90ad178d1d963b28385173d1d9657f876193ca5afc4b24755955e2d6c5d984ab025259bc46d474b8cda50823a3c129094e022c66d47458d861c7239fca0713c91cee33a931b25651cb615c8f908e531f0c7ba41f58d76341c1338047095e07d406792b8827354dc83f93db03621a7407c8287027211d40c8828a8e4f21a4850939e8e47125c15183a914311c8607d82868e3b124c38cc869216e46ca38bd3e117f626f21ffc4ab048e418c82f83ff122d06861d484472391017e1e8805f06d5006e423801a80bf073c02f92a5213a05344da817f034222740ec825d2616231220fc2b5083d1c463a084d08e1f195c34c470d8f3652d2384c6d70286176490b470189ce15442e9837687b3034401341cf87b2073a37fc6bd0bd609342a886d32992163435b813b027e181c01342838daa080c14146fd99f20e446c846a789de196a34cd419292d196e07d810d004d0f6633683d88c23033c11d9561007e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b0c33686dd12c6417c15187010f8a4f7c87784a9169d0a8e5d78b390f822d5a0bfc0c7285a05fc2e281d70e021f14336829b906a43ba0ebc66d2cf905fe07e96690bae3bda063c17f03ae16fc5d880c716b1075e041817f0cda0eb20bfc0fd2cd21f4ca16817f1dee16fcb8a8bce82ff09b430b86d90bba19b4781868f0412509c0f382910b3e166c7318e131e323ba40bf80670e9e075a07ec2a301fa19b4b3487d30db255e4635905d06f22a8a07ec2a3064a59a43e98083218a1b0c14d866d1e061b744b1896511a203f42e4888d0d0623ca07ed0630aa231ac36c95790da63bdc47785d306d6505c347811f243213bc1d585810ace03f214dc7d305461b6404190c52af259a463583790c2e127c45296751dee13cc273896312ca3ba483188d106fa24cc49d90e311521df4341853f0a7a14c414d82c919ee3c2c76c8457118a0f42151c08305465cfc54042a3acd2020c3368f0305460eb42e4888d16821a0cad78b02875b1b844b1906311de47b451a8b24854759a4151866d1e06020c3e986d9075a1a3c47b87010b921f145308bb691ef1b844b288d111e65b9459294d915c923ce5a094d9160523c62de96e491df28d458a48ed85722dea475d60f21725362474cbcf098e2f32164cb1515a20b245ac488d8b9217145f2472b8a8a01142a54567892e421a1d6d427075a11341ce42a3901e1b64151868311190a8e3e9880f0db2251445284f323763ba42b3893321c60e7414dc3b506620b5c1518ea10536455c3958ed90a6e3c2a2aac4d10e821552470c6912365234e10193ee918f1d7432846038e020dd4a6443ad8292053c24b83ab0522009c154810f2a720f84a7283ad0c05231673b8ec6918713e477448c18aa2175c2d448bfa85a114c1bd8ec6917b50b459948b39db63bb427c85071d96011467448b1a0c6417c457c36b2aca4f7a337c66f15a522b681587dd205d229636c88a486fb137c8aa84dd00c63acc3a78ddf06fa3c62453c5a123d5229655a95a4913f227c45284f9213d229676f851319cd227e7648ecf0a0e339244ec5072071224e12895c691230114027823a911b2ad42fd89451ded159e30b84dd09be1d4c0338566911719bc56b4553a2c601141b940fd8aa603f401348898e6e1362088c1112a312216872873719f121d624d826682231af408885512965210e1bd84531d71201e0fd81f3004d15f621e8b548acf00ac31f8e6286f70dec57a8443177d127e2e485bf17d509c621e8b728107127c13886d910fa020c336857d284e1b0c36e896320c6417c54394d127be0f4441887c5038610a4afb84492e9a0ea421585671e5e49da2bec66d0db221f4942449f810609c4126849e8a431a7470e449f8db221f424f95790a420de4afb4521893e4c7433686c30dba2a1c4b1905f20c6210c41884e707a24f7c0e18806893f19b4214d05d154509c6138811f0db221f421495f684e319b436c887d250a139c138880e8853020c336849f085109c608f80830cae09c42be84298d861b744b1906306d62a1a138d6a7101e1b6443e95f7023e195c041842904e2042c07c84f30db221f424d86170a42099c43a869d0d365472138c0830386209413848759086051c43a4521800e0a347748e6300d601d467b8eb30eae45444c9893b1d8e22a41ea883d1d4110a629087d285f310bc17c84288a43126c13180830cae047c17b869d0d36148443a88310caa070c138c271150d21d636186dd12c64d142558a868a4306b42904843ad922a722a9c553004d1fa63f483c88fe31fc452d93b91f9120d625496c4904b03e4412482b8422181c8a396a08733067c1cc48279f36347427d8f9e877b0ef4a254553982a154a412c10b040520762e2965c902f1a7c06b4815a3761a62409d1470ca920260f6974c8adb07ac2b641d981f20762041c809010612ac36c866d298243bc79088db10621f140e1811f24ee46ec407d6690ef9202604186c50db21c143e9907f07564f6c43e869b0d3e03e401384ef0efa505c32b94ca900f1f1493b47d38db21eda093c0712c11020e041812715a219ec82d8b590b7e126c36c887d086a3bdc781890b16bd1ede43e95f68107049ca16905b03ee1b6443e84530f86020a3d5c4772a7a30520a3c6d5096241ac83481f1028d1df63368f02824f15f43be86c320b62d645a885bf0e32116c093477da0b61df224fd425093e509c0f386d50e0a12ec83f81b127b61a7407c8611004e195c03b951d29811df65ac90ad216e5ab221ac66d086915b60f08026886b16f43cf8865136226cc4da894f1282250c36d86930d2215b49df93b4861f10f418741278da61b0c382907f07564f6c34e80f9004e07ac2778655024e5a821e0c435078118ae2ee841283ef12eca9b827f042207dc1018c150ef915f6382857ba84a11d4a1381e702920a2c2bd93ee81071b0c0418bcf177e16fc86340838d8658749cf80831789159e24d93948a3b177428e4471a73e43b4b6841bd802e002c0de43fd80825c22185c7cb0af90b1631593b0852f005c27842958cda4d520ecc10b004d021614a8297010900260ec88c70011087e16295c4834f20e45e8418f90722f720c6c9cb17cd038641c8b76819b12c4192849b0e0a00ec13d8147050e41f4835403b83ba06a401d40838b7e593202cd1ed20c6258c36289fe80ab011412140258f96) (ReplayFast.packedGroup 6 0x537436e85b50b6e195c584814507dd18ae2fd870f010612ac23885bf0c5629aa238c6c508e11c3e36286d9102a16d438787fc902b1b1436c88f30dbd18ae2df862a8bf721dc2fd89e5111517ee2fd896520ca225404188be8bf721dc44a89630db217ec387d05f29a220c49ef87c520c60dac08f83d1038620522fdc70f0bf522feb3c89110d8616fc45f4877912a020c43b890a926f12b48a7490b8db221f477b867b12163c0a498ca7901da2a12494ca7f01ce2c8247dc55705412256b738965125222544989065220e23ec5a44931925203f41c58b5e925324a44f2892b92c61b64441866d00fe46ec78149298d8a24a4b0748f391e6258a494c9630db223ce82f94d110624f7c3e2906307a2070c1b5811f0bca205640a807e912b24844798929112a222e361888a912b259446888949253248436c88f3110227943df8f1312521ea4591492992ca419446894d308022e8a490c38301f9222ea6e888b0db9244688396bc91e70e2c07e48bfa8022d22417d751087e20ba454d31b215919ae25093e48787067c1e140198cd6006213bc6d309ce30acaaf916504ed21be21d83ca84ef1ab408f82771025207636189d110dd200ea6980ed2b711f6624882228c571b0c24991070f5226acb55905f0cae18acb4547ad81ce2c42387c4e700fd19de2ef95e08cdf19dc337407fa0be418c369941707a25344356807e8d3316f42df8a7686fb30541be441f801e107a169c2d32355071e03381c6857f471c15f412f8c2e04ba32fc65f2ad5024e174809280af1aec02b46798106006a31ac52325bd160e2918582859f01ac16742ef8d9a18d20e3c757038d09d61048ad882831f2c3d640fd828216d407e827505de2ec45ac8afd17be19e425386d911b63c8408f81c30f5a5b243e288310d310bbe13a814101fa20742db8b5705de2aaa24fc6c5137a23744b294d127be0f441b586dd10621f140e1811f0e1d0bbe2db8afb0b7a2f944f2896520ca441c1c88b9a84eb050407e881d04ea2bf45568bdf0cf2050c98e893684eb050407e881d0b6e2aac0a1931d179a5a4c57d40fd828216d407e88030d8609d433682ef0dba2d64139896285df16fc36185b50cda1b744b1896520ca09cc543910707222d2213ac275093e0bba13ac5bd17622d6433d87d881fb03f40a086d910fa22fc04186c304ea21dc38e8b9c90ef16fc92f8a9a84eb2bf42df8a6e81fb09d407e95af167503f613a81410b6a03f4361866d0dba258c14d8273895609ca14dd5af162903f60a085bf0536050c07e429b8cda05042da931d2abe1f1414d427582822bf456085bf14de16d485289bd1006050c98e939f15e909ce27386d320c6417c13a8273023e070caaf92c30f8a21dc32a480395ca2b44254866d11b643bc08f88a88f5b19ec87742ef96be2acc5db84a70cf651a479088db17aa070c08f82ee828305043618bb10dbe259483288031726020c432879f07670e445db41418d861b6436f896320c6050425394af0f5a09cc08f81c310fa4354a5f87c506ba20c4bab927712220ecc04188f2876717941d98f829223139c00084ef2dca1b6443e86c30dbe259483289311566200c8568929124231ac759838d25150ece1c98f2e85df139c2ef82ef076505060a086c316b25b945af880316920e4404148f392562ab241ac5df2abd05060a08bb1106a020c54e8b9311e61a4e40191070f521a4c98c483582864c745d68835122124be2f2929e88e32bf44018ae0828324bca168141154611c4537492f8db2050c98e887d09524354a5f87c5123624bc2f28df30b5a430c1ae8f82926f41745e74931adca2faa497c67b20ba5b945ea492dad622cca495c803153522fe48788be92535b945d14921adca2f2a48ec77515b5243e36a84bb121e03fc07984b5040609f2487c6d50976058c25b8203096a205a47dc49b0869075e2ef8c2a82c712640da82628283020c47c88fb121e039c41a96ad297e43544b387c51176058c08f891b0282075c2ee955e923720e457a4911907252fa487cbcf08e22bf247dcae12d262e5a47cc083073523de57e93f115c923ce5c980e7176123be3e58bb0902f41ac23b88171e911a663478698857f45d415f48c5891e462a3e0d0c30f825a82461c75d0c95167e9f4859e91531f14aaf48a59f6640da446c2cd0da63cbc93a84150ca9167e98e93510b3d1fa63e58a608fb31f2cb5747c1a18645aa3cbcd471cfa082c71e478dac9651822b3c5670ca11df6785870199ee0b8c75942c98ada0b22373cd031aa91b8634d91cc8ba7152c2a3873722491716385878c8b3f4c74ac482828b034b3cad945678c0a21121e4c32701ad0ece36983770b5a4b0c32a884107650dde2739294813b07cc04e41f18da641a40f8821085cf13b43ac837685c34c0c16cc2d905c23caa16cce9705b23aaa01ec04522c10046008803d05c20b9c798421b87921fa468e82e31efd00f601e8f6c840b08146648ce3043633aa0edc70703b514fe3738edc8a7b430c8b68650859b430c9f49379059a4fccac54531a70a4452214c63d25290ece3cb87d8875b1acc615800086fb009c0ec80d685931a0c8ec42a38a36143c69040c783e20eca041c0c70cda020c54082a3150e1b14b9e42a3818e03f6336942d0851031e07e8385018d05fe4618f0a818f03f4b348083018e175c0bf8ef70b8a)) (q (ReplayFast.packedGroup 6 0xc74245879b067a24044d9879b10cd113e436833c80df274c6808f6905c63cb2008cbc9002201bc1c38b7e80df26ec0088b7f071a1e644f0848f13ce21ac4d58ba1176a2fc44648bd28023113c00883831741004616b89bb072e00441a795a305ae12dc037887f13723ef2008c9bb2b460b5c25b806f10fe26e47de89b905ae12dc10481db002126e616b89b893cf123c43589ab20be2ed45f8958f2bfd2786247886b1356417c5da8bf127c22d72227c9bb06621e643df82d7096e21fc104806f1f7a113c4f08f7105262f224f0c2d7261a39d463b8e4d208e356410582e31d0a10547c549bb87262dfc1c8838b17922e841498ba113762fa24e4c2a3139101d679782d100ea16b24efc46d26492776236819093b7003c005820693a7274c16e82e91a19274e7c382db1aa10a8e4e982a31241274e28485150a2e34924e8c31308b1273e77d8cef0432382a109ce071bee084c66449cd9a7e54842818d2e93935b0469e49c7809e1352037c06f16fd271603d81fe93772ed418e809a937312dc1048458887f0e341c987be80df10fc5e4401191062dfcafa8c7d1e863eec00882e905a201bc68e49b7830a452a4d7c21919c126860998424933b04748344997a4ce029a139c6cb04e511f623b847d089610924cad427075612d24c9c0a9050d262e11c8987816a09824c2c5ff0cba189a4c1d17d2bd126063388be292ff12444bf48af8da622ba4bac49127cd00d6222877500692286334897488bb1174450497f839610f44eb42bf82861b5c2ec9217057e20a2404c831101125de22682388dff041c2a885d90dfe52ca141c557050525d641b93391bdd25c64238bdb005525a65ec81d317e904de09b80b5035608e225bc4b717d10b2e22482ca896f00245f884b729ce26ac82f896916ba25c4b138bb5252200845f6933317a525a65f88009096e1b2cb138969176912de247849509262f2459f94cd17410df608284b5096e078c1be4969870625a24b9c13f004d25c6363963317d920eea61947708ee07740f1828703aa4e3a1e5c83b079524560b58177253d0f2e21d81d31a1624541e5496f889a41624b6c09f004d0b2e1d482ca92d31e643df945a92c304fcb09495f823e50c411d41ab835606cc01344058bbe1012193c327271d19de341867692bb2e840768b3e92b717fc32e90f89237176c48d49598d8e20dc9d590b510d125562478094927b1b1c41b93fb275524be7459371265d246e2739165006d23de3c59046908756f49b64363a8ee050c6fc929f25c24a52101c5f908aa1aec36894c328ee050cb16846b1e92099c07f80f3030a080c1b187fb0b59190ea85910689c319fc2a243ffa6da26e449e431b823605ea10fc7cb271104be07885ae81d320dc571400981d200241c28afd160203a40048391063629bc57285e10952087c5688a6f15820ffc24d8afb03ea16ec57a812f10850ffe56086bb0936099c01b81932736006a18dc39114de2b9425381290d9654149a388e3106e270c00d85e107fe2bec2dd838f06362b6a1ffc67f08250c6e047933e80132c04074800915fa2b841c58a6f01ce124c3d491070bc226ac4d988bb12020d0482f8a6f08ca4db400d838915b6337c57d892f25b62b420c0c31b126d04b624c94db035a0ad413440eb8bfe1382004c00915c223dc537400995fa03a458085f900122b9457084a9220e1afc4d58ac120be4ad49b68aff285a51dc48d864280132b9457084930f520c744ed8ad1048e129c88389ab1366418c82f83ff122e24041e8836b26da0d040c0812d025603ac00449519e5e047ca39494b8b5e16b42ab84eb051924f632e95ea9277463c37a85970c71200e2488802825f04bc0fb801a925f1b2c82f827326da006a495c5db0cfe55a2490cfd72036144469f491dad02130ca7847e79582069457543818a9a1d742a3402380465d4217bcf9b1b56158c7d5421f93220fda0e8c4572a6103a658180e903a22c0457e8a6f0f3e087c1c08ad105ee2b8486288f685ef1aec2ce82f70fce2b921c0cafd0f3e0e044d588648703417c48d94d0843f29bc57e821f15a212bc0fa92b909362b840a988f6843f29bc8308ae5095a0e045709107133226ac18d821e87031e7c53785c120c22b941c0891d26c5074658180e916022bf49b5879f0f7e21ec78940e981d22c0c49081d115f924865808afd1582100435f89ab15c2417c4908ad1265a50b4572958f15fd248682f838327c22b92074cafd12422c0c0748ac115ea10044d5905f16024cb49de8ae481d32bf407489219606074653794eb158103a65688af502ae1b2c581879f13b62b0420084952aa626acb1380e920c60f441b581d1005924460b184b49217066c0cf8b2c8dbf1b0c46788d111b2417c4b289b727be564c36f48f3954e038c5cc46658cca20dc5a248bf9736534c59c48b5828624ba44ac4c71c59222e223955090ef116ca5542958db20a5240ac4db0c5d0cae19589368ffb041424d953705ee098c23486a1035a305419d4761900a029a387c38516491a661c38b428c571b6407e867b10fa4d522fdc847010d15be255947c87df20dcb6440fd87de2bf407e90c507de2d642b78761173915be30b89210cf1017e84e89ab20c6017a1f7c0fd218a17ec1f78ad088e315bc45a43ef8bf618ac1f78699010611c21f7c5fb0c5624ac36280fd0dbe) (q (ReplayFast.packedGroup 6 0x20e041963f150d0a6e330829b04961b1435386dbae762cf2353c01b0cda592405e8b9f0f36594a332c31d278514c635e80bd020e14c2330c29b04961b4c36291b30ca722c44b1429b8496016c14d45ab872219e2064c68301910a6e14d973f16290a6e54c8ad105361b0c38c84932c922d22266c5d7276111863158b0e87e318ac56a40c98bb203221d9c7cb144909aeb2590e084970ecc02d824b04d61b141f8973b16810fee09d85aa8193139c05b94c90a8e04fc09d80c887e319b43f480648767016c0328b5f04fb19b43f4426b84d609f408994cd074718ac57f427f8da617649f6426b84fe09ac362830f8e3a2e7a135c3a3093203f413585d9061d09fe5ad827f04fb533413e43a3875606c49ed80ff01e60ad42b6809f12ee0e5a13fc66d04fd0c3e35e86ff017a2e9c1d6427f96be2d243d0965284fb044c07e424b91f2006a032c065175107961d4849903624f6c25c898a8193133401340658cda016c0648b4f0d8a1b744b2906503ca06c403294cd2a3219e454e8461176109168ad89632d9904e60c9817c8193016c09c80c883cb4acc5924139848a2b945a789e512ca419403281092b5e2c9443286bd0e1901965a786c52c6e1c6202dc05b03ca01945d48137175a04e4361939f2c66270c5d989430cc61b6c12583b2827304dc5d68b93273e26f483291070271092e2de813986662ec2032c05b03ca2ea43618a9d04962ec42df80650106006c33186db12c6259482f88d102724db443b8b2480cb1b0c54e824b176216fc5c9941f00ca2c92125ca992e7e2c92122c62b15c907960f2805b17522b9431586c315ca044c4758b2483cb016c064c0c915ca199400d40c981061d145c9405b8496091402d8bcb2e821b0c4e18943019207945ca827d178a16f4b19814310761b6c5e381010cc210145e1427d848a0ccc06441e5895207941998bc4849709141c882450192016c5ca81e3165212441998bc501da58cc5e388371bde26f44688257032658bc1c98bbf108e2db4228961b18a1032602d86c315d618ac12280c911d62ca2122c245051619e20a0c4a90281091602d918b0f7503aeadf8ae080b7016c07581370db2092c4409633108e069c36184a910e6270c4a189bf12ae51dc0e194c308d611d4199963302861b6433690430db61a1c114822f045a16d420283e10746499cb6d8245102a1522125c1372c6651dc1c981c3034e12a43618873137e244c4ab908917a221bc5be41a7906e069a122c4a917de2f9c0f28b9e81d7016c254826f049612a4361830f048a2a6c248831d04fe006c41b86631bde26f44df89c3111e255c4a186db0b6a1b5c83b884715460e5422686d70bfe4ff4075862703860fc41fd854f09b609f4ab98f7c84ff2a6c18e84a90756079ca129427285a09fc23a846b023e2a8c381939f15264f144e0424b8952092c137c2470cf1092e254826f061e12a41d581e7072a113432984af28523d941258291106202bc9dd94c08ca71b0cb8a874b172d0c3e1878a810ca6020c59e8def1386250c41b86630d861b6443e86db0b6a17245a086d7071e41dc58e95811666211c396465396461b5c249872720ee2cca187c13900cb06c4a6d869b20ee019415fc5fb0035019624c94250af611d4381839480b75cfc032805b1582044c57e890f15fe0c3c15f8ae0861f044c57e86d9121e572457f83910ffa2c0c57a87cb0b7a20fc40e42bfa20e26acb16905f083d016e31581130d8619ec1878b412e8226f44e190651286421436d8b230b6a04240a186d7057e016c414817b1c3645d4329430f82260e445918493061e570c59e430f8cf61b0c18788bc80cb5cfc03240db887a216a032c0db158229bc36184a900ca006c3318def1386250c9cd86db032616fca6d86bd15f90fbe82d8ae081b7036c1f7452583264e6a06dc0db00cb020c03243ef8cf65a4c1f78b33285a2cf2230c5bf08c1036e00d84a901b648da20fd33315e90efe24887ba80b7050c02d428b8cc60fba0f1c1430dae530ca3b846b03ba078c15a841f102e0a2a1bec52524de1c140d4869f06f90e96a61847728ee53149c7899283cb1b0c3e587a3131d04de25783a9285211240f28fc708d204da0c7c837031d04f62f5813d096a03dc3b243a3892e530c41d84752d6d0cceb1981430dae51dc0ee81e306650cf64ca81b3132a079c054823a8667176441480f7242e10149704323807e45ea137c01b048f5b3406dd5f312c5019607e941b097603f4108839b0bae553c3f986bd0daa154410894ad0d4e16aa012c0a904621dba008c065028600440328025071a2dfc1c1833d10fe176436b8829057e386c90b8f2f2406365c8ba8653012d009619e8bf1179201945d08011091e0324862962d167e2ed45e980252145019603280111792416cb06406597922e84032838716fe0cf41df8bf080cb004419e8bc916ba123c5d08bb517e2091c2538333072e1e84526886710da047c0328b3f017a432c43f8f1c80cb129c18e87a1048e123c851955301b61ca44d589b311ba242448b890104de45fc1af8323074a0e8c64980650f920212436c5d902f60c44aba486781b2041caa98b3e8e53419488c44b78ca605ea1dbc5d9271e25cc0bd4333863a1e8422783b706664f4a245c6bd0dfd0cf65e4838b002217c41c9839117422ed45bf8293067a260c43e8728867b) (ReplayFast.packedGroup 6 0x25449ef405980b2032200cc1dd0706006202cc00f02090066175824b00320194122805904fa2f2a125c2eb03ba0064032825b0516092a12dc25b16a100661f8801886fb20ec08083a485d70e440ee401983ba0e4400c42c981ea25ca082c607059100660ee82eb06fa0414a66849b04c6416c3828193035210d436280190bd22f2a00cc6c507ba1da400c43dd8d8a07745e2879f01ea16f4a6e802712ce04fc44d8405071a2f0c3f5877716d90bae17586e7162a1b145a0876916760f7459297410fd25b944e186590b86238c9fa85b68dbb20e459942eb96521b9c58a86c5168212ac36f86dd167653744b1905f05d51b7e36f8b288dcf07741c18b25168223c41998b3a8dbf091c02c43dd8706077200cc6c50db20f7400c8be717be1a0c44187c30cda410221acb59086a2d7a00cc5c300311b760ee905b16820e0c5928b29049619643f440eb82ae03aa1d1c0fd07450a6e0d8829a8ccb128433242a38cae0a8a36dd5230fa109fe3368b0683cb53340f24137827e09fa010c021026d1b060328baa8cef08240744327876a19da02cc3b500b103d607a83268c570824315432989f60ca2352c24f10551a4e369881284bb0b5c37e425b8706016a02fd57f00bd068e97685ac832f01e487e402d8d8a4d5ca95849504b64e4c36f836b07a2065c0d1802d04b9159e36985668d132dd4015467b92522cd2331c9db047118460c282068bd3123c38c458583da41e2298c58521590ede856912d0c29041eb23846f246606a4b0b81070bb24e3c1db82c10a6116fe0ef80268b6f2ce4a648b3c898306fc128926c894724b45e74461ab562a8a20ed55900b5077604187d282bb003c0d7861102b900eeb0b803b03ba1e1c143403b896209ec83481a900761a944ee43f1891a23444b2866d11c243e21eec65918b90efe4ed96b5219a046a195c99f2b7d0bae9c096cf29a22ccc4048b3c81070ed4041867685371264226829b2a4605f214dc44d09320ea4aed832b2aba1f1c0134083853603a41758083077e4ebc83f408381060e241df41e5889207921dfc66d07e20efc1ee83f18d8a03a436e896312ca418c82f9065095653041e8883103865d34842933117a90f7607484ab2d662024a6043bf848a2e7a175d0c505d62d2417587f716450bae8628801077e2c52041c66d05361b1436e896520ca258c82f80e901060bac1ee95bf27022e5a1eec1b109320ea4224826085d70a6c36286dd12ca4194adf92b316450a6e36190c50e3a2d2214ac7ad162e2d2a041c66d05d603a414a84490db20f7436283f115321b744b290652c6a21f467b8f030d060a6c04796a901050fc61ee86c501d20a54224905d19f50f7607490c507ba4f6c54c80d916922a1c5ac85bf0d250f7686286c307b90bae074829500361124862866305d50f765a4967b150d0bae36082eb0dba258c4b2906320ca128cadf8b9685d71b744b2906508c10a5614a880e85cb0b943738d1c85cb0b94ab38f4285cb0b946818f6c852b431432b829505d50d9eb3b878885d703a436c887d19ee3b1cb2082eb0472070c2558f2085d71b1407481b30dba2594832963505d60b947858ded1d410cae129832a852b1b6443e8ec719ee55e4074865706b20a540f686c30d0e1b74279896520ca58d416f836705ca3acc7858ea106de0dc48d095111bbe3c64774972b1b090a5663580e904720a541ee8f1c8537258c82f939f17990a561d4841d2e9909de9998bce81d7039447940e981d20ed433b838501d2125c1da8677064a1b6443c80eb0cf255e43868c6b126d03ae07483b5070619da074c0eb0c561b6c07e866d01d103ae33680ea81d30a6c36186dd12ca12ac83294c12b7e03a2075c2770db60a6c36286dd12ca419407542778cf613044f2896320c612aca60883121de1b6443e83f10db231acabc87c50d8a4a1414a85e904ed130636186dd12ca419436d8461ab7e2d2212dc49504b50fc636d84c101fa18ac1f886c10b6d0fc631580fd07e22c2c2308ae30d8a27521b6c70d0f390d9e63582eb05c60ba47638eb31d420db41b34603823a4e32261ca330a860b82260c6d909821a2433689451e0513061da86770db2180c347866d10f23c0a25fd681123a130c26084be8e8b499cb38472d8a02400a1b3c367187d1b5e36b94948e53010c7bd472780f24802386c6170bf51c0e73e8fab041a38f237fc72b1195159e2b3864c8db70ed486286768d4f0a34131467780b20a2c0324661a0b62c522dbc6d916062b8484289b51286572436e45ab8f02152a2c2d065093d15c63cf936484b71b7c12d430f83fa52b215ac0a912d90a6e3a28aca80b3016402d8b5b05360e8c36286db003653341874083893203f40d8826307562ab43368585299a0ad43418b9d013e07ac5ef95bf047226c4218844d1132217c3bc8b7a80b30a6c0328083049615c436280fd0d4e16ac33686c500b2198425388db1e421b7408f81c312ca19dc4689065117e441c2db8a3516451a9eb9d8b3a8ae303f42b880590d4e533433c46a78362129c36283ab0cc241fc2c293db0d3a195c15a88db013e07ac08f8239089a2234b0946618e3a2a6a2b8c6c50cda1c64b218493155a53345ce408380b60a6c5ac80fd00ca020c2b88b1516b219b495989b1129e125451a871914ba4cf22b8c585299a4f6c3418b4901b22d5c2db84c70ae1)))) (q (q (ReplayFast.packedGroup 6 0x1c7632988830436025c3ba83d720991c66286943e8e1b378cb9747098b8a489a091c6c9039a048a00cc01912d1002600c80088e0b00644ae46fd80322ffa373c01917211b7e00c879886cb00641b246d9803254d236bc0192a75173600c85cc8d8b006457446c380322ac2360c01917a519ee00c8bec8cf300645b1467780322d72337c019160119b600c8be88cb300645f1465380322fc2315c01915e117ae00c8af88bd3006456345d780322d322e5c0191741172600c8ade8b8700645bf45bd80322cfa2dbc0191661162600c85ca8af700645de456f80322c9a2acc019176914ce35d97488a632244269452590a2308a264c5c52151106e365841a89431164ba8849f84ea37fa247cfad05ba3de2245ce051c1213fc70144418432384a214ccf70416384a090ccf702423c0a067c0cf02d257ea1d0c6bb20fe015a1b1c6cd28ee050c21486f6866f1b442f1836322790c9e880804f06090c3633f86cd081109ae2fa82498d0a4e1a009d2b50e421a2c39085510d761634009930f05021b5c03d92c504cd073e186940b08d6249410841838bb6073a098c86110c6060a071c0e31632039c58f40e381c603945b340eb82ae03aa04cc07109e101762d191ea800f338c746802f05ae3a8c18c8757000e3ad402e8dcb0262026202ece8d19c6017404cceb9101a14cc135405d8032047c3ab802f188214048aa913725564784499893502ae057c25090e3123e35c402580cf04923afc397911d053e0cc418e83370742212c45585590fbe172a003c75709f6001cb83907a800f0b5c1938dcb0eae5c1427d873100ba00bc45188e7107a02648ab829f01ce0cc40cf8d71000e37fa193c4fb0e62017401783270992156422088a311ce20f404c925d22ae0a7c0ab82091ae20cc40cf96951bfe011c4a3444189f61622193c7572e0d001e02384fb2dea001c2ac8e5320f60c9c0e3892684d709ac761443589f6379c8ab44138d76536a1ffc019167e2fb400c895b17910f7e3bb9362875b3954ae9802a8023006400843998076006ca1383ad28490cae788884f20750b2e4528fb31f6e214c82541b19dfe06c478342a38f462d6214dd307085506c6427802a828300644c040cd93920a8c06689210a1a3f82066c5192d11020e3b9912280af1edc35d803b00361a049ba87b70d7600ec00d86cd0d02511201dc1b1218a00ec9fc805703620e6414d82ca80af00ec9fc849903620c940668141073100ee02b905b036200ec0418b5123160252123c6851401015e02b81b101062f145ca90c5108612ac5a8405780ae020c12386bb0362167424d826703262f145a88bc3098e12ac1ff405780ae091a041c0830e19032630b858a810706c4123934b0d76255441b848f01922d24041865d12b2064c19581c304ce10c4220846d29aa2d0a123c019048e2f22194c83709564f32123c1b100322554acd41b1848e06c49fc8ba90652185c0d8934b0bf50ca60d882470d764fe45a884a726da26f483283292b7e2e52194c49b0a4a099a187d50b10d106c600c824703621b040928a9e836306c400c83288363091c187824707e212640d884491d7605f412383f1048e5a141ef4125803204921f8c01917910f7e00c8ba1156254fc5e4430f861e0e6600c812515164cac554430f80322f049958b52848f091c1878398875b11aca8643998032091c194c6172b5625c2193c2db06510c3e9a5870c84df0064848424792aa2d3c254934126d9091600c8bda81d31e843cf8b9c8193126c1338193010717fc32e93a480cb206c305402d88d641a200cc02d218a1f4c041802d070a03243e980e90032091c0328a8716aa09145af40c98fa603240744247805a1f4c0418325092e1b6443f8c6b18da24da122c4a5107e1724a5f41dd8aa245ba02dc24d0fae016a0a0c24d036211240be9523126d0326122806480b71b4caa7815100b501960ee80190cf1016e46085d70d7a15441d6889309da1adc32d8605061d00b6016805b0cda225a016c26f003200b4064843500c90326064802d064e0e645a840c9805a09bc1938019159e12a436180c907e242b444b8ad51356195c337905f0bd6104a016c26f005a122c00c8ae4805b09bc0a0802d0d8a23aa016c019064e032401682472bce2bbc9ab952b115d00b600c832702ae579c57989d900590506137832707be05042b786c50192127c39f85b7165d127e06480bd2c921e6c1cc918b1841050613783df064e1cfc0a08bca87bf0c9c1ef8247093e00641938aea893f03242ec8019091e14c406485d9003202f43cd886b20ca127c57f43df87be006457543df8192176400c848f07be15ec298c531158915ee06485d9003202f43cd886b20ca127c36c8bef2b921fa221ac399159909be137857b086916deb0786d30ca509be254826f03b915ee1ef806489170e6403244358cf2077220ec48b24650436086801287e30f7c56743dd8ebe10aa0aed4270af6079c0ae43a5906e2cda139c8cf0bba09ca1d1c06d03fd03ae075867a85d746149868264852750ac8d4428b83361f9a13ec1a51c0d096e4ed889084972e5c5b98293177d077e0ef92d4848f091c1ef824b0cee55045a8424b81920f7c20e4247803203a41ef8aea81fb1fec38440c98032032425582470745032600c80c90c562b42064c01901fa18acb16836c80a3418c82f805106d6) (q (ReplayFast.packedGroup 6 0x1b5c161821301be0e441c6834707aa1e2c02985c2868f1e2c02c88830dce3eea172c3e90752115a161c20f040a0b0c10942c98f160332161c49701060e341619523069a0d1415483c505ca05ec16482511e76121a172c0df07220e342f183b10bc60e4444142c381be0e441c682c30bc6087a161c0df07220e3416186f907610b0e24b80df01060e441c680010f16115c93488830d560ea420889cb07d60fa42aa86a323e603348eb80a71705084e041838d00224dac10940df81060e3406f801126d6272c004821383761164102420f8426083c10582191cb1083e675820f19ad037e24b85df01060e441c683830586220c08082e502f6037c67b8f031d8e0d1c70982190cdd0d1e1ea8a410b850b9604181010722220c1c68347069a3b1c44184570b862904635957916350b0e2ef81e187224e1a041c391010609ac00c410787662d6a06fcf2f2d96152a041c0df020e0e441c681e10032272c5f58be51702131c3c580830ce23f8490d84d32202134467e800b1122090c38384152931078600c80df020e0e441c6936b0586272c2f182e5163a078459d42e593961b6c3b982e48db72dec3bb878b019a19c42aa87c3206d1b5e9ae8365872221ea161d36b01be041c1c183371396178c5ab8baf16722f7c16184a70f3e26ac508955320c603640c9895f02f5037e1c8887b01bd0b962dc879f06c9037e00c86850d020e441c68383105a037c5f28baf16f22f845ef87750f3e1f2c17240df803220b400c8685071a0e4408380df0f1615543e180832099037e342878b0bc6037a369c7f10da6143427a8d328da734942808fcc8d0f413c82487e320611a0e0d3802a87932d5c5a785b914b1041e00c816d02e605e41c8887b0df208dc119822d0cf20f24afb8497020d19e634f92d88ba71a7c982456d8a424d4a019c0332791041e054809f056a324408344cf8e0e2e92259d3f90226002222ec19f17950cde1ad87db066e1172240c09f015208b4119817302da0662233c04b26411176b1694c3003251dc199963308ea11ac43f86df0f7e004422e903d0902119c22686e711ed12060d9949f09a635642888ff088cf261c121445d845208bc11683e11ab243947f8851309f6411c8d09012866f58cc3ed833686b719643ed887b06c60cda161cbdf08022ce20d7c2c30da21aec1ad81af096a3d2220dc7730eea2e12202c87b06c7178c1b186f887ff10f41ff433d8d020cf21ffc839094a036c993845d13350f7e33f85db08350f2e015883700350df6248890306810d96833946a832f573c0cb8a32858b175435c82c528cd0b96aee8948851f066c233415999de35f40ac8dd6848b1ae49d84227985e30141058c3484371204a9183e083ab4c6c43241b7901633e2080c66f00b3110c1f88059017b0494361405984120d94b1682090dae0e4c33b887d08860fc410486d706ca194c02c81a1041a15649f087cb137a23448328f1929ae16f41c685cb174e441c05e866c80b3110c33b865307e20684aad87cb0ab1014e43f8cf725263a8200cc39101ea016400c81b70022040444185df06fa125c1c1838d03aa089c0d582390486014c10d92672af6599210dc5491e5e086c2e140538356125c29b95e300a61e14648964b07c9089e1c88019036e040444185df07060e3409f84eb080a16b41a685c322e60b92080c3911106089a029c10100a5089e1c8838d076106de05b80b5036e087e44183b083d710ec36041e18b721e7c1ef41b7816e02d404f80f5036e07541ff828f092e00640548c9107ca1d0c2f286872c9613c43c497230cb1075607a81d507960ad20eac01903aa09041c6839111061a0a0eac01900b203d42b6810100220e440d99539055247cca7240198722006204ed64b2351025e2ac82b90d810066008838d070611244418019012e56047a685df043d025e0088883071a006411b81d5013a11242e181eb012d07561c683830022112400c81d5045e51dc11b834d05520f140bd82c904a2091200cc011110611241c1838d013a03d400c822b044e4f240ea837d13b6170c0f0813f05923244128877d110607ac122c4b30db507ae63782451eee3e4416d8d5c83c3220c0088497071a03d40bd834d0762025c26787370e6a151c1f4807b1921075644181e080330044441838d01ea075400c81e18bbe0ec20eac13f02da075200cc883071a006405b83b080330044224838d06fa220c04e80f5003207ac267873703c2151a267c785224a1eba0f5c0190a96078627581d5835608ea00cc78b0dce40ac81c8e831aaa145c00c8678813b03d404e856d03c207ac0ea822f04561b4c02c8011071a0e4402988830762177c27384cf0e56174c82b87b90f0a592ca80409d81ea0274008838d07220e0c22482cd11061a0c11d896103551a0e34183b18f16087e3738f0a813b02dc05a80f5056a027c905809d0c0e1b4c11b864f27de0ec4b5084ed108900961158024820f549cb2a40598666041c1c183910ab2016433b85bd0f36125410f405987221c740a280590ab11c762ec810901ea163c9c5882902f60ad431a83cb8756004202cc13f0bb204242c780f5002205b40d58059089208e487494e480b304fc07a8011035605b42ec838d0b860d64084858f066619dc36093e90e3a357c02c83cb0cf51c7624b85c306ae59643a0964b0f0a1c7210fc21f0ca5) (ReplayFast.packedGroup 6 0x13cc2738781202e413403392d30e921c347c782f31ee9079e43e87b282bb02f40ab83c0820b0414340849c820b4a440f3849d2696509c0a7853d0292509423a815d139610e4b19810504764fbc0678211058202bc275843705720a443388ea885234e4414842b996f22aac5d794b90572366c3068d9c886f10dc5bc8aab175e52e422f44378ce2387c44a829191da2ec2082c1e7093a4d2ca13815d139610e4b198193052204144958241086210dc108804709d64dec5948aa117862f1407284c7098513ae5e78bcd11d22ccc55180e5098719c46d74437893a4d2ca13829103ce04141208431087224ac0c9815d139658cc36a8dd921fe581440c84c326f613aa082c49d284e0524148942508f605744e5934b087258cc0f386d5019e08c402086a50422148408290ff1032130c761843709d72a845e18bc50b76156a261cbcf11d22ccc55180e51b6512763db9633017910e60f38891284e05241088105285a1c246ec43c590fa4ea211fd10109a6011411f43c18d86050c98e86c12c6619bc1e2890f07810f163619633020219bc2de849502864c74a8b86c087830f041f8439180a6172c00883910b7a044c487962d0cda19ec32186c08723014c2e58493218a156485189ab2c5a2324360438d888e278a1c1cb3b16721dd424e42b39f6a3e8c2b28da483c33a0c6aa820b1c9507460cb84ff1a91065e07a81090a2a13f469941098a32145c39640f5939a548428d85051ff103be34e8de881bf11644179752810700dc91340538106014c2f1819701be002408486b92601037e0cb81e1071a020c22c80530bc603bc07a80df07220e0c0e8816d0b0210e48ba85ac83a307440f0805326d6020c1c684a1037620bc0cb870708b20e0cba995291f8107460f0805326d6020c1c684a1037620bc0cb870708b2037c1c883830f16150c39c97532a5228ca0cbc1e1071a020c22c805326d603bc07a80df07220e0c0e8878b0a6e150c3c2945f0cfe50443ad8009085612848ce819683a307841c6808300a6178c9b580ef01ea037c1c1815703a2130c159854907890ace1c6808303c2014c261941100120e0c06f80f501de4dac0e88f2f105e11640dd84a12ea633e431e919d056512860dd84a089870e0c1c683910106037c07a80ef00a64dac0f081d10c36116400484d1105e19fc0dd84d9233a5d4a0e8c4590bc605cc0b6858108720e9c0e880450a72135221cc52d252e01c421580c30c7a46720e8c8e5001220bc22c85e302ae3ad47518eb706e635c40e88eb8878b06ec21182d51c0238246648e0300625c343a4913712660ba485f8dfb2912357c1e244238da61fc452d95d087b739741ed8cee881f13bc275868a880b50cc11343db8416382a1b2ce5b041638220f0c36503c10ec674e834f8e623b520f0c053072220b40f091f31e390786029882d07220e341c181e117d6178c7898ef70fbe1f8cb1441e180a620b42f1918f01be3c4c77b85610aca3b646c285550a3e05ac94a4123999a33442858cd280a7078407780110752020c1c8838d0706220c08083b12af231ac76385df02460d3c2078cff23ae05ecb658052869f0e441c6888303c2004406f815707622904759870109e6177c1a6834f05563c2c77b8d851e263d2c2b285cd1dd1078606f8391071a0e0c0ab817902e605b42c0888307623bdc7598d8509e614b429c8ee91db207462b185cc81df03bc1c6808303c103be0e88083001203d41c680ef168651a45b942d9908e00ac070c83701c1072e0b6929507b64a7a077c38d0722020c06f81d10396178c1c1958105b2002422280ef08ae1a2c26183c5869a0d3c4cb40ef8cfe1e2c22b82e1069a0d3c07742d9871a037c16c83470106115c1c185e32b020b842f182d901be0e3404181d103960e0cac0845702e60d1c1e28539294e029a1e2c2e1294e439405343478a864bea16cc38d0106115c1c185e32b0228cc1c680df03a20e0c2f195810106115c16c81cb069a0d3c05343219f2e3e942b18da685b30b649338cf883a30c840e8838d07061764ac080830d8a172442685ea83a3074409183218722186a166d1eb2cad07461c683830bb2560408480df01060b340e842d98a6e4bea0e8c2d908720e341c185d92b02416c07a80df0cae020c19081d10add0c8621c8677092a27aa16cc38d07061764ac0810901be020c36082cd905a2394a338457069e28cc170853925f5072e5e782d906420e341c182cd0106002416181cb03a215ea0e5c0df01ea0b64190838d07060b3404183910cfe115c3c58b5900120b0c0e58e53233e3f02190c38d16f50b6604180f50402020c00480f5071a0e0c3368b7b17622f3c5ac85e303960ae4ac08e5085872dec21c8bce81eb03d4109d62d034503d607a8083071a58b40f0c45707221b64aba41a3908e1a0a07ac3910809037e06f80f502f2078207ac0df07220e341c180f52c5a21fca7b85590b86216436040f58706048c07a855882470e342e140f581be05e40b9816d002203d410983910ca616f433b81230cda1e7c1904123894e05e40b9816d002203d42de82130346048c33d41a382f205cc0b6801101ea16f424a821301020e3461c94c9259e068c6af865905b2108a07ac49701ea49bc131828d00e24a52109c0830cdd068e2a88213292e068a109cbf91572163a06fc08301be00244e5866e81bf))) (q (ReplayFast.packedGroup 6 0x32e7068e031b86269c6fe4063801213440c5403980ce0bd403480d301d630f42d685e325de17842ed800b095e12c4082800904da185c31f86ef007200ac0a7808d1bbe3c647748cf70e9a018c1a484e51b0a24d406588b7026a377c78c8cf706ba031417d8eb2829f00a4b1c8ddf1e323ba4763874d00c628ac22984e505ae0ed415289331d42438c87882988293341c412951280731bbc0a48041008e00e45554149aeb209fa075c0d30052002c03484af096211ec2358475020a019c17a80090daa050c13c891b01d605240a791650b52099c3568655294a1714268815d135a07c416b819d1bfe37dc7018e011bfa114c0e383b5054a239c6fd8731053d06760ce82d483e3031422b9752833b0a94ae583e882bb0bd48b28267028600240ae82f500124594133819d2b96171426881f10b760844211848b0e52242a108d1651016463a0f8c08d116633a418a8bba833b132414888b282bb20c4b1c966b1501053e0338143020a1b5412785970dd21adc31982f30dde1ba4004802b029e58e47318ec71c26082c94c8cf6829f099c2f085b500120b0436e819d17d60c2c5e7414981d6019c034891b04f2041417a800929e6083cbb2821481d7019c034891b04f2050c069800b095e12c417a8041009e013407594f30a7a019c2f08651020a002426486ab07360cc433a83c481d7019c034846b01a6011c683804f0082246c13c8143001612bc25886d50c2e03ac2d486ad0caa52940a440eb80ce01a4069804f0082246c0a184af08f6041417a86d5049e165c37486b70c660bcc377800901d658e41de8f4d104d03ae518800881a701a423a814f01d6034a0a7c0670daa16cc2ab860081d701a425781050daa09e410886070caa053c25d881901d5053e36a806904f208443038655095e019cb50814f0962529448d82f5220204140a180bf0c2e45740a4ccd902921bbc43d821d10161f6c0ae8ea51db63b8c76f8ce71d9235d43a894f482bb1f6c26f89351272247c4be815d1de23b2c7538ce91dda1d3c17192e282bb1f6c3b085888293171417a83e321520ef413f406980d207c403486d5050616ca069c14911a60842063c28b033e2ca2034c0c7020a019c17a86d50c2e50b4a6190691236034c8b2918f22ce18fc43d806909321f0c075c45306f63b0a034c657038600a4244800905a6125c0ae8069023200ac6bb883901d50576b1c88cd06a901a624b83b5001200ac0ae8a2b07a60f3c934806882bb44a49fb811905e205746ba84f51ae50bc6405837285a700240dd845306f60bc41d883c11d71034e1278067018e11cc36a90692572165c17f85e101a60b4c43d871485a7019c2f0891b29860bd413f40d38016093c03380c708e61b5483492b90b2e0bfc2f0891b2986041417a80d32eba0d2402292af05a5034e1278067018e11cc36a90692572165c17f891b05ea034c9ff806681a75b8486d80d319ed0b4e00482d304ff2aac5ef8be529d62ce2069c0d32012146c80840d38a0a2272063c06701a6178496680c70906041417a8009049e4ae42cb82ff10f619d478141e78f86383a0c5c67d0a7d034e96681f9018e120c082806705ea002436a85ad22ca16a482b81430292054c2e980d30316246c0f3863f069e0f34062859f07fe10d421191012436155413f8275091510d61a2827f0d110ffe0828456879b031c96686d520ae16b4241916503ce054c069838f10f50d3e17a85ad0286054c069800910164bec1a29211062a0c4c0039639069e26b21e3c3ff16650d561ff8a7e869f0a440468ce885731a1c45687df0fc2411a063c0c72d1a019c2ed8000818f019c17a86d529864ae483481490316031a0f3c0670daa093c49d418b8d7614a4a8940c780ce4ae436a906903e2047c48d953d298650b41278487020a0bd400486170572062c8b29167231e18fc43d87db018e079c4d68eb900563b0475b8eb50e9a1374499893521c6247c2c485630ac235c475f8119019e0d543ff83311d1a461c8ab40c789a244a438580c683cf21ec0f380430439079e43d821d06924a0c1a78081001258e40ae81e6869f21ec4058552843b202c211418b80ce4ae436a9069049e17842cb82ff069e093c03386d520d24ae42cb82ff0bc20ae40f8891b2a7a530ca1690c5090e041417a80090316529410e80c50f1608141e690a6843b44a4152821d2b960f9a10ec2d700120f34917839b06620f1410e8007800e3ada10ec21d19e50f1676e8ceb1d2a3b3421a8ea88573093c15c8486869f21ec1e242ff8dd218e215cc067257207c4014891b0daa54f4834942d218a0bd40828617086e17848b2845708a64dd416b82a5076a0f1c31f802b00d2434c72b82ff0e0e134444f82b880d33c5477282d71d3a1d34757806909ca24cc871829f0e4a13441a7443790f610da21ccea9135e37f221bd42d020a573422943e38bc245948c843c5a51a1bd21e0c5bb011a242c7118ccb09ea011471043b18f8606ec5338e2685e74fdc01542d385e62acc5f5867d168203941f182d31af10bce33e87731df237341f142c1964a06745d842b987623a74772829f0ea6173c47342918b76171c5f5427f85ae1e920f3c1611172234421e84a282bb10f40758aa2818f07e40634067878209bc082810102ba21f43e183c508a611641f681f91d12019c347827f03cd019e16b87db0c2e) (q (ReplayFast.packedGroup 6 0x5d21f8c019046e08ac1f843fb87f6100c2388ec887f73b741e78ecc87e34dd429088312be20dde2f082ed8df21fec94d426f804a006411b80b704de09cc2f9827d80364e645408837268e047c0948b250fae4a6a139c237003221ec881426f803208ac11b84bd0abd087e2e085708333157c2ed837683231b346c9852301de19320bac6cf07f505be970813b14390506b2a92d508a102a61ce8397168d009600c83a104621aec133846d255e08dc0ba80f301de0092021c231046e08ac00c80970da241a4258847708d6010c01f8329072a178494186f8812f1b448348475261e02a40b784b501de064200cc0192b56006422483f10032112404b80b700ae16f433b814112b6006a0a0c449016e015c2de86c304de09cc24640978032112404b8057046e08c41f885bd028209f20a4c0eb1775025e0a4801989161b0c00c848b0d86025c05b838b043d025e24586c3013e02a405b85c3045608c421880810d82172c2ac8097073a0bb447e89070cca047c0cc957d0ced06660b9819889170494228405f8a22017a243c77700bd120e289805e88e3143c02f408f811e017a22fc5bb00bd116e338805e88a7171c02f444f8a1a017a21cc50b00bd0226044805e886f145c02f44358cce017a213c50700bd108e282805e8807140c02f43ff8a02017a1f4c4ff00bd0f4e27e805e87a313ec02f43cf89f2017a1e6c4f700bd0f1627a805e8783146c02f43bd8a32017a1d6c51500bd0e763bc805e872f1dcc02f42d58cba0b521bcc6810ad9072e0bc81ca802717540094373818e1f9a1b1c53721b50d6e285840286ab1264353403180621c62191c209105d06be0d481ae80c705a4191406180c2018a1a9c229136d0d1e18a834680cf0d8c033434f82ae0e8219fc15700ad086e239821a86771aec957804113510cce39b89c68663142402f4329872e014c1ce431f8ce6017a16fc7bf1f6e41146a88f8705be01a2187c0f5021619fc268430b80e65012179d7470f050bc61d6871e85df082402f80c50b7619cc2c9408d811a017a16ad39b211a116c4a7936681071bec04142c980ba13c20d2cb1d034a2db2160c243040a0022141c05f0c9642a425f426d847609b2138c00f002e030a101c76b0ebe042a066c0cd0a9a017a032d14700ba01920ffc2c900bd07c62dc805e83a355045a141cf888a2e020e3c4ab11bd06762b295548247017c09191b5084d0606005800f13f607fa0bfc05f02fe3b62063c209018d05360a6844508762bd20a6c27115b504aeb1c8a6e8123024402f40f58a9603d402f41118642367c2b08da082171524211805e820712fc02f40f9898e017a073c62f0d2218b206dc6c7106e19a49e6407f8d920ca202fc07f1672125406d8be100be2d5c32c830f25662f344d8934b129e502457d40db80be2d5c03f8b392b5e041457d405f80be2aac32c807f16721b2c0738be10d9a0004ad792b32bce546c57d89ab17862e6c340906320be537ca8293310d620b045d7405f81b6017c0e340db80be2f3425281570cb201fc59c80db16ae0a0c2fc93f7256626ac82f88710f8a51dc0a1929f26ea18f401c40db80be036c5e6405f9476196403f8b392c5a2d5c02f8bc301f22f840e8814d15f6064c340956e81f358b45ab80e780fe4e6459c40db80fe067459c407f8cb201fc2ea81111736073c96e8b56810b078c101407f81ce196403f90af074200245ef80850036210caa08b9b16ae15740e3408597be0b545f2865900fe2aac1d0800901ce2ebc85793f11736126c00085e10d76093446b937504ce042c07c86570326036c5e6855d100e2d5ca82812911ba4d1c4a690651062184c30a88650bfa15843498dd080ff039c5d782d517ca2f7c51d86590d764dac2fc8b9b063a42bc88384930f52210c4d58be120c6417c9a9800904062d5c9c4807f07a20daca6887cf0f9a113c27781c9038a04ac4198085025a2f0a073c2d517ca0e2c862865905aa2f945ef8aab070a2e6c07383a1049a1ea4883800103e226cc1c4890116f2040c5e189990932060216ac2d50cb10b8e222892285ab00143ed8bdf0f3e3c4c3df835311ad0b4e223872285830de45e642a5873a16741cf41cf8002073a017c33f068200bc18f847085331a049c34295905a00220e7c5d5039d036e21e883901b6183c9e64291a09a41544279040839f4ad436786bb049a0a442a881cf00250a462a885d505de004a145c24f28ee154419986390d150a0e5f2835b155509fe34e8bf284f30a544988a888247048c13c8e2b0a3238ba13cc5130a1a38e2136c20f0011087610e85e9034a18aa10ec19f033616da10cc61f1dc9085690d96ba84234dac1d041f195f62f34a348b5683a356bc59c41c78b1620dc5eb405f9892017a0ced3572701065e35d92af04ce0d24035828083171c14336415d8926172a0a7c105003505262248010826b12bc19d906903de1eaa084c65d279d009604f802481eb03d40cb810903a234c2075c70b2eb5034ea15923e81971ae42a889e880d301a43d0879f16cd01a65f587a916d1018e3a8926a8073019c17a806908d6034c00680eb187a16b42f192ef029217842ed963b0daa16cc25784b108ea041401c91f90f8217142648063001204d4065804d0d5619d477040cb8872081422b82d71dc2032c10c8cc6826b0314bae804305ae032c16a976507c1) (ReplayFast.packedGroup 6 0x8740ac86ef09ca363467b415989ca363493c9491041208742f185e114ce117427585990b3605643ee8cf089d73634675840319cd1396104821d011a178c533418b8316353a26fd039077a408a26ec4dd1fca408c2278d4c89bb13747ef84371a591376198805f1a8d132623590f6888303e4768420f89861ae41d580090992083c22086ed0dd61374873910124f2363489489cf0862111c18f82731dd615946bc44dd863e3b32220c20f09861ae41d5800908821ba418f8f0288831374261441986ea597a107c4c30d720eac00484c92b5e1272090c4f309be130c35c83ab0012132409086ed09ca13ac26891011b1a44a43a0820f083206c2090c6f902f2048476c8f0319ee26dc22044f3898613142f184eb89be130c37c817709cb202c43d44df89861bac37484df1dee138421c816d1e1647c40e644e19dee113c67b44df89861bac37484dd8d723b6477b90db1b1a3c2c1de8cf688fb3b6477b83c51dd111b676c8f0b08723bda1d5c4c30d721a0422483ab03da08fc2368241016a0ad49ae813b143a4aa40bb446d89861a040f6869d0d36193c35c84490c9a1324120948b00e206ac23e93ea82ef0504376846d02ed11f60f684490d02522c0d98241106208fc9a58315260e11f426e838f10f6050226ec11927ba047c9a3811904f2116c6bc44b5896a137476783c51dbd137621c83e91d91132635d80110d7602f2263d19508324762261c011017912fe22483a90472262c05a846b134112f623883cd201512ee33a8754896b3b6c76583cf1dd912c643d84b084f71b3c12790c5028609ec97744b1852a194a13dc5d5242e032c4e591c72289051e1c2827b028e35b2253cad125ba2b8224fc1bb093d081633f8204894719fc0cc427396f609cc59d449d81f22cea246c0f919c911a675b8eb907fe338a232cd5508e234b220dcd4d1aaa100c69d43fb99ce0f3467243f99b5a36ec2388db887e3592c16543eb805615ac42988511df10e4601d801a86fb1bbc6aa43419dda120c765433f86820cfa1b0cd37078a350a19fcce519da0f3c6734125824a0cfa1afc39d19d90d76367835d25c24c5a1aec6cf10524c548a143598d0242ca02ac26f009e01521a0c3411d9e0f4476f4341884e120c76442f18bf21e2a030c79100c21d441ae898c85bb02ec00c427f84fe1c6a13ed1bf085505de767827d1df105c600886bb0da205dc0b88f48849300443ed8249066d0a3e6a8902707fe4032139c39d0e7509a641b810884631d8c2d384f103d75ad40bd41e5823e07362f1929f26b5062e69f8565198905765448a79051e2a12080c31f0122088a054c5db09ce138204dc67f018a0e744058cec806b1dd42228837006a19a4232885d068224144d2405990f6328a010c1452976519c3e287e48023014c2e580530042004436f87bf00b215641c381ea80b3004432983910cee004438b86528023004402c802100a60e4c1c5866d0b96170c2ac815d0f52441c18e89ab1366026c48389531202062c0f280a9001219dc25381010cea07541ce82dd0bee0d841af87c5023e20d42d6867b09b617fc0e6823080b3014c008802105e209cc134805882c71d8cb4f40598f7e1b7c329866d092621ac4d9890112ea4ecc2de80d927b6002402c849902c6098c0d686751106414481e896b1f7909a61788273063a0d64010801100a60e4c249866d0d82170c3d49107135626cc48389010cca19ac0c58341023e1f1424c80d90bca4a7c134427384e60e2c2ac427384e60e1c2ac42738042014c3df86df03d508c6364862883d7170c32988830eea41441fc9046816702cc4674021804219bc0f588d904e653642de41eb80a60574a5b40218462194c1c585590022014c11886530be20e2c1c981eb0d820084224867702ba21a4028c051135507ae17880530462194c0ae85f107260fb42e181eb10d226ac4d88907113219ac33293ad0f8a047c61c867a86f33cbc99494f702150bc602985ca8463014c1c8827304620bc43d085d716464d5c9f042f184e6014c115823110d626ac82f839127c219da118c231072219da118c05304e608ac2e585590b7a1e8485189ab20be051425593890f8a30ec118427382260042118d36d0cf5062e2ac818b276507ae0f585c2845712542498b22843308e4121810b077e4514a21914702f506460cd837c815312bc234812d0d3641a483581ef02d6244204eca332652461a04bcfd728ae3f62021c41b073a2e3a012c7bf0f8601a481d4019812e0fac01280190bc208c411b80430892025c00c822b07f60274ae5964b04de0de404c4097804a00641158237046217cc04b804308920fecae5802b06f2069a04bc2370032029405b822b0a46064400d82f1108e11243e1821880871f0c1fd4025803208ac11b823104e60094987809700865532012c27307e2009411b82310152382477c80a90c1a3c1cb938ece891714849ac43fbae4a3bfa072cb1501ca2d621f8c019045608dc3c580b70a5e1504077871b00360bc4075921e84333bfc10c8e5e87d7006411b89cb1b19072e0e583ea84df0fec76f8ef9079a3b3a012c02504de1e2c00c8237139636341f8814088db11b421c84711dd511b676683ad1d950fc6012887a84fb0cc477641419e063b642388f0a804b09bc0128019045608dc11893750bc21a7434f814107e209f404f82b502de))))) (q (q (q (ReplayFast.packedGroup 6 0xc1248393016a004403d8533009904463e180530f7e03a40c8407b803e0904160807b0c21013605a83930022014c3df804d0bc61b3c09f8231236a13c43b3802b0572063a026c01f002202d40888001237e014c37786e50dd604fc8da84f106321c4c10c804d028605c209fc00b027e05c2124c01f001207bc00180b5022225ec109ccf71db20f4477442059ab2404c1e88ff083df0024008868126ba25ec00141cd839a3f8c1e08fe6839b120c02f9034839744040ce41a796920a8c5af419d833a34d46a583cd1a4d06760ce8fe308463f3a0cec05f07a24012056c2c122020332018d3d5002100960e58010800700240188025015a05e40b6801105da02b40bc816d0022000c09ec6cf252a16b43fd86f6800708cc116838b29ee027c05b817902da014c21684f10e0e592c978800307ce069c1258fc31d0e0fd47c640ad82f202dc3c5809f00a6363416c84b5237e13c4170870725e1010e02987bf0f8603a48224025815a00240188011004a1a14021878b003e004408885e30215010e00885e3015a0ca40048025027a31fc05683290012004401880250d0a014c02186cf028a4f2c0b84043801200c401280ad0652004434291bf00a61b940a2804302e106467f78d57089e40b20b8c17b04625ae2021c031108e009400886eb00121a14056878b003e014c25982eb19f203845c0804316862dcc8388b6c80871e2c0218b8b03e240a209ec0110d0a08e4b6181450ec621ec0e640ad803e00240088031004a1a1408880530fb617e41c580ad06f2042c07e87fb100a1bac0008847027a064411c96c32346510c383964b228a0ac48a38170832300240188011004a1a143ed85f9015a007c088810b01fa1bac000813d108e20143fd86e507160de4029814302f616bc2ab811b09660bac3e1817199f203848298f111f1a01846fa414380ee04ec2d181ab004e06a4260413d908e007c007800b13b6595c27882392c96011c0bd9147034e32ea088c4d32202198a07ec0110bf2014c9e5918f0462204494f8343280502b60088009004a1a14018880b0ff202b407881cc815b00443fc880b07c502160428fd107fe34a2042c44f06c1009601880110012007c12082c1030a081c03d80250bf24dbc033c80b01e9009600482410062007c1608185040e01e403d80670022014c35d84b305d602143c5879519f21efc3e18069004a12f47f74085802217d49c340678022090400f82c1030a081c0398053077e178c0bd4031801200442f1803100670a64008403180221a042fc936f0ff6202c01882c1019a246c880403180221a042e986cd2905007e0088031042650b40198393003e002419e942708a205b41ac401f842650b4018801f00ce56845e7406780660e4c0088213285a08240a684570bf21b44018801f04aa014c03380fd010a02b4088880505ed02b66c880ac81fb0dcc0dd8e26815b1d141f396971339019e01983930022084ca168209029a115c2fc803100a61f0c6398067010a044489494a10409021601983930022084ca168457003e0954368805302d64c3c140906b08ea472c4c44067802200cc01882130bf2014c6398393285a053422b8173007a0442019c031010a0024033805300662e8a042d63304250166423802b0d560382019c01f00ce00c45f580ed218a2edc074831d032100c6019839300620042019c0110da2328c86280fd065100c63688058803f0044029801f16460214029801f00662c8a00fc01f00221b440188001272e1ae4145403180ce00c45a08033802205c40ce403180220214018880510160e4c00f8b3b163a1ea41ce8f04806300442fc90c508aa00c406c8b2516761ea45324031806200442fc94c4806300442fc86f90cae1b4422a816d09024c3c8358009038612bc1e3401f80221b44862824f00a617d40f78393003e05b40b980ad016e4c3c140906b0386341c23a847708f612bc08e803308ae05341308c770062002424f813d0df2195c1e3413d90160b82018c01102da4c3c0b983930da2328c9cb880524fa163a00fc1ef0726004436885f500ce014c0ab82491946007c186880b100a04f422b814d108e050c58e83a51f523c4468d8fb900620ba47cc8d911e81050e00886d1272e17d40a1851f2dbd09260f78011010a07bc1c98011218a0924342867f00122c745928b3d01b712a422280da849307bc00885f50df21fec36888b50de507be00885f500ce2d040cec87b08a906062138ce882230c840ce81108287050c00896472466044c27a8280828700449878a0302d61692033c0110bc61f6c0a1887b00cd050e27b81ef066e1f6c00894c308f609ec23584752c5a050ca3b90c5065206040bd8311060e527c1f081a7108e0dec76241ef8fb60044a61847b04f658b40a19477218a0ca405c84a302f609240c0c053030253ec08d413d8da212bc95c906903de04f227bc01102e2001422a44f582da0cb408544f38bc60042074c05301d22e8c3d087a917d513ae1cb8f0a89cb0d04674427588b21e2c68b415992160824a48815909ca02340488a6704ea014c27984eb072655b422e44f3812209d4104808d14ce07c41c9845c89cb134438384d300163634485820909ca117c0f88a6708ba0e4c1c5827508b20b4444244eb83362c8a272cd8d02b233a210ed01d1ff65b0c73d41599b1a436c2728ced0412) (q (ReplayFast.packedGroup 6 0x442f1882d0f7e03a415c904716be14945a0404d80a600445d391750bc620b4074830f1ab2411c81784e7077900d635d812c8067000c1918209029a0ea40188329095a014c5b2801f168610c4008887b2b7e26ac831905f27be01ec98440318862000c104801f00a600442fc8393071605345a18b65001a2dec0289106804b00443678413256e05ac4a540218006550400f800300420e2c5a7839301b62d0a010c0032a8220dc01880030cd2007c0298b1516be2d2411587a1214600944d580d901da417c5ac8def169e000c00f8011070e2d0c3ba844510ba00844d140258d8e007c0298b49004a000a018c5330021009647f80350d322d3a001c0030022003430d402191360082006c55100221b3c2f7882d100a1feca33816b0b5d000e0088009000602b406b800d0bc60044012816b00620e2c9c34031802200cc37c4025809a00c40088053004a027c0b680cd01ea45f479780b50f86014c0378060816b03bc0f682411122131c269409f80221be4012803386521fec50e4025871605140bd80b700660092026c01109e61be4405804d0f150216008807f0bea0bc203fc6f910164e1a006c4f3001901a65e587a31789018658e8b6d16fa2d944978b7a801b004400486810d0a035c056800300c2003403f858700d101fe0048003015a035c030800d00221a040f4809f0d0a01fc08580fd022101fe00886810d0a0a4c8da8084801b00443408191045e08a40f4809f0d0a014c97d800d0216048c8df969f034a1c1c1578cf8801b027c008868509a21d04383949124ce4bec340800d02760e2c16884ab00de2c745b6959d16f901860048003015a035c04f80110d021a1432b8061016a4bec08592672202134c3ca84d1292208e400587070e8210c4006813b07160b44037807f16f904ee0748f0e816b002400180ad01ae01840344095812a0f141ff8d2c812b34ec2278fd2810b02147fe8d4307a23f6a034c0110cf2027c34080530d9e4f2c8a185a9028a231400687c30ba20ca43fc810b24ce01bc04a8b7c80c30044342813b0d76018497d935a80c3004409d87c30d76014c175824d0d0a1a042c391bf013e01a411a92af04ce05ac235846f08e6277c3b384f10d9e4f2c00b881f0d6e16841bf83290fb62014037806080d3004409d87c30d76014c17586850d02161c8df809f047210ac67c81a90ece5b4c40f84f10d9e4f2c683807700024ba42d080690fb62014030c0611aa2409c2278fe880c302d40838ff31f0201846f841078872120c6a140698f860b7c03487bf020d04ee00886850d02161c8df809f00a6075c09f84f10e0e1d9ca1582af085608d4091806f0349027e00886810d0a006404f822d1b1a04ec0a484b5085a09f20a4d43b029210aa09dc17302760ebcaef82b482770044342868102da08b400c81711b1e45e206bc0ad0006004400480530752112409d8179016e027c06b8681045a08cc6c684bf071605c43c584b481af027c0bc817302da004402980ef0ba6035c15a81ab03bd035e22483a901ae0c0c23b846f04c20894ad4413b8012000c2248011096602b40f28241058207b40f481ab027649540b78175110e4a6a0bac0110df206cc02980f50f7a202c07481cb111207aa0b7c16f002104ee2248011048207a416081ab03da04ec0b7c5f50bf244a40b7878b020504ee2248011048207a416081ab0ba605d42248241058206cc0f6813b03d6499c26c94a12d2e03ac87b41eb80221be4ba7880b00990796004800308920ea400884b3015a014c3428681225207942fc838b03d607bc08581d709e21d9c0ff41ef8d0a11241d481ef0eb607fe26484ce83df11241d483670f1211acaf18229084907ae02991bf0406042c168921103d5079689483a90f160ca419f8171895a46fc9f19178827746fc008805303ae13c436781710ece04ec2df842a83af01dc0f5413f80a600448da85e30d9e04fa0d3c0110bc64e1a0d1c6810b09064611484b9255d041e3e180b59fde10e42418d40815b00240018107015a00442fa8393270d02b605a80110896041c0c885e30159064608380b50896161483791b5016a0b041c9843f01d2072a083c38700a6007c1c980110d0a1a040c886570956068c0eb81a7173e2f9c5d987a3020d075e5f781a7906e4db499b885683470e5c5f58bef26da17fc07c913283232d6c5ac8b5f034e0f22001c0110012000c34081a282872c8c3d48b3a80f71f140f2400d803e014c58a8b5916924f5c5a840038012003400180110bea174c4f6826b0ff6075a001c01100060024279938700221be41c980191016033426885c50e8206c2039c7a916c9005603980150806109c6a540159a6a0f04802400d8006004400480150bc60032039cd4f206a108c805400d801a02d41898059819a161c07a400d803e004400c86f9001a134c021c0cd101607fa00ac003002200242fa80b70df2005402180cd101609aa021c043002217d405b80531b221cdc07a922d00b1013613580108087007c00885f5016e1be40068433070247a4066400d801a002c4ed823b0356114200ac0110bea000c004801f0a4e010c12d801480870024001844d002217d4189852707261d0439e9503008603a4195401588660042001c0110012007c0298003016a07bc02685f50d0a4164120818513b6081c00a807327aa0c6a026c1ef0012) (ReplayFast.packedGroup 6 0x840018053173e2fbc59e849105c500c600182d7062600c48454029802217d40148053019a0b5c6c880f500221aac3678f2f110e1bcc1b8891502f500a600893d5000a0084029801116fa0e4c1c38b9f17de2cf45d987b10319001600886cd000a4e5c014800500221b342fc840b00a6000c02495af0285014677c8eeb1af20d6c76640498022001401485f90df220143fd880b1df63bbc782891b075900ce17284588053069c002c0110bc60012003c0290005001600180290092001c00280110cfe000c029805102260184019800700a2044c02480050006007c029844716be2e8c5a0897f17a900ce02480050022001c02881130cfe00cc001805300c10146008867f0002001c20e8049000a004433f8003041206ec22e80511bfe2744188809e80a3000c10484591bfd01260068006808f02cc68e8fab07fe0ef47cf91ff1f75001e001800700531114018400780a600a400387be806b13940248ce5087233b2003c029000e004433f800304120e4c4028068805300a400380110d9a000c1048093008e1aec37b80510726202c01a845880a3011c00886cd0d7644f2024c3bd00a1011e0148089002219fc023839301d21102023c0890052001c04980a7002219fc36680030412115c22c812107521bdc97d8001021618f431d8005002219fc001805300c20e2c797842f08f247ac068811b008e01241ed86ab00e5024e044802902e6029a044c005002219fc0018beb072602b4008800517d6000c10480070726115c33f84590242022497d93a6811300440028beb00060e4c33f8b7b01220d7a014c005002219fc86d8d8d2436134c268800b0e0e00a45f5839307160b443558b7a8053004433f84d12922025c90d9101076a1e54383872509a600a493c8d8d21b600140018053016e02ac74980d701220224105829f11ce438c4bc80dd012636ec06d902481bb195c10e80db1ad618f46da40db850a0ce459180dd032a1d1a06bcd8d19d102ae008867f000602ac1de83e901ae18f465f856507b5035e66185651a6902ae008867f000602ac0c540b7802219fc04f40b599a60fa4667409f9c0a38241de8cc8812f004433f879509a21d048808d8d21b6000c0ac80971c120ef4679409782b244047024007800a004433f8003012e436c6c691292202134c268949124f2002c3838741013e0acc05a8d1319ba109c00340b5877a33042b28d18813f000c5f5839307160b4412e8b6f033e389a04bc005002219fc001809717d60e4c04f80ad815a09ca04fc0110cfe027a02ec0b500ba113c21c8d16812f004433f8097013d02d67c98d1309063e8a04fcce3016a3ae204bc1731d723ad42b18d7080bb34441de8f94800f18f47ce4005802219fc3ed800506520b5c01880970626027c18482fd062a0e5c00391f700ba338c05ac44f1d6902ce68e8f9b089e3eaa04fc0110dde3b1a04bc09f002219fc04b84f3072e0004366800304120144055914b181a02cc303920d220102ce193801081573bb41b283ff0c7a3b7a04fc0110cfe025c27983970002014420e8794812f004433f87db000a0ca416b839700623af43ed800506520c44008867f072e33b2002c005000611143ed80110cfe0e1c3c58003000a0244243809704123c2c375809f01561e540568275006b042c2778034815b000c104801102e609c419d40ab8fb60e1c3c580030122121c04b865700a633b47768d8d03e20e0c3ec8b9c813f1f6c008867f070e1e2c00284870006024400086cd013e05ac0b98c1b1052229c61d409f8022051441488e5260212da04bc01102f20df2002c7db002219fc1c3878b072e00143778f0a800b025c008867f072e1f6c1c3878b000a40aa04bc0110cfe0e5c01887db070e1e2c00182090b6a00147dd806988ae116409093a680c32e8c5c08b41039e1244080405d9d720c4c776404d844e0172019c0110bc61b3402986b90aa204dc04f867f0002224c07b88e525020c148de9672806300c4010800300a600442218033070e01345e58b9517522f1c2f1806100d22f143d88b290d76301c1cb81f10f2a03e404b4061975200845e381370aa200442f786b90d9a2f2c00f8b51180e00041cb889301ee4a043cd83b2809b00cc1c3800300620084029804d173e01840898b3d092201ecaca409fa2d2004203dc021003e2d6c5d980b317dd01860108bef1766014c5cf801117ce1ec42998b3c809b00cc1c38031002201342f18003087a2eb4008853b17aa0e5c0298b9700c22ccc0899667179e23a40f887a3012d01860298b97003e2d5400180b32c5501360088033000600c4218820907520134235806102e605e405c8307062a02ac17d92b7270e0f84b5d811d085618ec25a4061806200cc00880610bc6004433f804d08d60ea42188215041e11ec23c838700f645d4453810b0eb20bca03dc0110cfe013423583a908620854107847b08f20e1c029807b013e05ac02e88e50216515c05388ef17d5027e008940d006a014c0bd94972976386203dc0110cfe3bc4678844f1da5018601881a6809b000c21882090022013444590f703f6191431f88410c9200d443d806f00c2335403d85f5231a084a03dc6cd0de226dc2a3820e80df287c00840618d9a0c6407a82a70bea17bc8728282809b0e1c00882fb058e0bf401a804c80a33b3c2278340809b21ec026801f00a6))) (q (ReplayFast.packedGroup 6 0x4f609e8072815302a4039417782ee01ca009c01300e5085613f80728137026c039421186ee01ca103c35d00e5080e14a807283ff0e8403941f7867601ca0fad16700e507c617f80728197032c0394197832e01ca0f7c3e300e507ae162807283cb0f7c03941e38ee201ca041c08300e5077e33c807281df03bc03941d9a70e01ca0ebd35900e5073e12380728397104c03941c9869e01ca0c1c18300e5071648d8072837f301c03941b5884201ca0d7c92b00e506b63ca807283570fcc03941a9a6ea01ca0d3c77b00e50696346807283470c14039419988aa01ca0cac53b00e5064617a8072831b0e9c039418b881201ca01bc03700e5061e9e08072830b20b4039417b8e2a01ca0bcd74500e505d6a5d807282e71a540394171a6a601ca0b7cd0700e505b694d807282d74abc0394169a32201ca0b2c6fb00e50566472807282ab1b3403941498dc601ca0a3c68100e5051633f807282871b3c039413f8d0a01ca09dc6d100e504de2f680728267179c039412d8bb601ca092c5d500e5048e37c807282431bdc039411d8dea01ca08dc6f300e5044e378807282231bb4039410d8dd601ca081c6e900e5040635d807281ff1ae403940fd81fa3b6c1e68eca81fb0f4c1988ec881f73b6c1d68ede81ef0f4c2018eec81e710dc81a40ed939601ca074c0730d72501c0b483a681bb03740748d450872354a074c483089e40a206ecfeb1a560ef47ee40db87d2109c6a240d780e61754367882906ea0bd2068d46700e502f603986a9090a1acc35786a10dea157c012402d805a01ca05cd37700e502de5ac879f16bd024e8c7807280c301840498aac8167302c4f88c1c80a71e2c0298782809301246758edd07a23b32056d1b500164c82055d329218653dc07a40a19b023bcc2b18ed4813f1344085409383e20184559404384a2009a00ec04300e6068c05786810896522c0518003020a0e840499111270e0eac0df801d2bb605541bb40938142010c03981a3015e112c0f685e10126000405680ab0dda027c78540ad80e607b434089cb0086112c11f826e81571654323947b1c89028603980030086068c057844b03da0a6a04fc0a100e6027c02181ed0d02272c225823f10aa3ad2050c073013e07b434089cb0086112c11f8ecc813f10e43b680730d02272c1cb809f01f22faa04fc043089601cc34085e126ea3e9c1d587c2808701cc340800303da010c224820f2ade09049ba93eb27460ca2021c0730d02000c0f680430482522c1d09630808701cc34089cb000607b400c823b2202010c2f08093020616642cd839f06520c94256837f082e21ec245404380e61a044e581ed003208ec88080430df101ce001807281271e2c2258053012502768209017079a3fd202fc3c100be3fb204bc4651a99024e04283dd0f05022621b83d30662347a042c78b00a642a2008c443002101fe73c8621203101ee2f085e500e5004e0018685001219fc03d905b0026129c004407b8cfe1a1432b801b06da01ec36884af20d2070c49e8ac080f7006c2ff8ad109561b1c004883726da56444df811f12ae0eec3134073817a1eda037c0f90ad1015e95480531bc900b60cc961f12350086010802d00ae044c05e40578f6e00b60108003005a2a6402b402d8042000c82d86bd005a2494683826701f60adc1ca402d80420a0408686d108d641a424c80211ce606140b24021804201bc10886d10d760e640d792af04ce03fc0798287005901be010812503c61b0a010c0210986000c010877108ae1b4401084991a0e104c0d681b50ee20a940a3839503b254f41a6807300fe0024037969700f64584046848c80ff008424c80090cda341c2098771035a06d41618457000601cc03f8147072a338c037807b011901fe00182a50cd901ee35d8421057d01be361806f0b3a0d3404e402180121f0c22c83231d850016002802080bb116402e407380e601b46ed9507255d01ce368930f20d201ac235953280df416c108800926d6126c0fa8a910d76099c54b8193127e2abc0fb8c07151e03e418f83b680d31ae4944406188a6117c5f5405380a61cd478e40538efe21ea028c3391739007e00f8eca80930fec02f84231d9100c60188fd51a42108c7e440318062017c1e88ff6806334bc1e68d3c804300847ec402f8c6e4b9a014d2190d15009637685b080433fec1e88d40803f33a41e88eda80230c7c454400d99ca0ffc7644007889e33ba002c005078a0ffc69340059f9e113c69a4003804200140088003041200a434585f500a62e7c249801f16b6001c35d8869135626c482f890d27be1f140c1839316fa00941e18bc6800f00840028053173e2cf4003838b17660c740068be70f52200a003c02100a600145cf80032c56235448088cf0922007c01486570022055c5f7800713ae088c5ad81c9038a417c8318491148e0dac9f08ca517ce1e8c076802e805300449ea80290006001c002802100a62e7c59e962b092204045be8393070e01ea014c0030042001401480b90cea00c45be80110bea0144024832880a305b46e98eeb00de05cc00281570fb6202c77c86fd00a218d476e4031805205cc05c806f000e028400885f50006082402986bb06764adc6838265030a061c9c3807f251e31dc235838b100a1fec7d08f371f5e3ec46d18133091e3a3a014c02900620212024c38b000a) (q (ReplayFast.packedGroup 6 0x486c8c38a930312068a068c4d101d620dc068409381fe024a0cec00100f207a406e927b24f2050c10240db81ba06740c880da840b012c2bc922728c61c2c52f4069a70a01a206dc0dd033a49f438880da840302d411c83bd1c61067681f91a30b0e510c0ba914501fe09620c4c4191e4d036e1478ee5084e33ca068c0db2052354c1ff900e80f301e431e814701ba49f451580d081c315dca4840d1829a11a203cc0dd033a01e406885510e2103460c480dd01c23a6406840e18312037407080d189a64e1406840e181ba08bc0ce807924fa002c2a8921b0b0e13443839503240233e4070419d81ba49f407f858709a61344388800b1d321c2c383822f1092480444280e080f3062406e80791d32164203cc0dd000208bc16c927d2436304467c807924021c4c3839145244e1adc09d89da8313037493e921b24f6012c93c86190af2489c3858707228a5b0c000818918be483409d9503040208bc070872719f1038607082348313317c31c40dd80064534085863d0036495c41b80dc800f11640034149849e032a09bcce901e733b41f48ce6802b03cc119801507fe3552079d02b2002109c6a3401587d208ca006c00d078a0052028c56500a100562278ce6800f008c6714005802a03cc0038255000903ce00a800701e634d46a083e91a9d03ce07983bd07fe402a079d025084e3fea00ac00719de04dc00a949b208e109c809402582060524880804f0afe15cc92880250e1603cc0c481470c1504de09b8007033a526c102420b824a002209bd0db0416001c09b804900a5082e092836283170ccc16040f3809e06244d49690800f03cc0038cef09063c12003c75d031603cc10580071a81082e079844f1ddd073607f8125276103ce62c81cd04de09c4105812501a20864025827325ea03ca139c1250432154407f91eb04a509c665a8ca10e6e0ab2105c1cd04161c4486d90448417082c03d81cd03c23f9a105ced10b0e09bc0e684ed04e25b0c880825121b6391c1058e8084e3436c079c0f3204909be0e68d271a9e095639b84d10e6e135c06841cd839a349c12a8d4b075a35046ab8267824a1c4212dc12524ae4404136425584aa18f412d910107b6094212dc2550c62307c62c80ca84ab307c62c82530b0d07361de81cd04ce096c12a858684d7050c2ca802484ab316412a425b84b60ef431e826b04963bba135d10107b5099e0e6825b077a0f0480e81252202273a130c1250b0d096e1e083bd04b6407409287112075096e1de8c5904a2092c656825b04bb18c4065425b98b2094412ac24b195a094e06880cb0096489c3858707052e182a128c009028e161a125d49b030907363b681cd077a3f64a4d8ff08493040c0a491a30b2a451401242478a72363211ec4db018a0c5471c83d3047a38fc8dc8e48847b08f41f484391c5108f671a83c51c5d02d605a8cd081b7036c69c83bd1ffd08e621383e919a108d680a80db209508ce80883bd1a75089e77c83e91dd5088e11182271a760f4c6a34227886e108c8004223a04635341ff900883c31d7402940a381463d7204bc75900a5017e04b805f2072120c7f241779dd205dc1e784271a59009601286b72e3e04720bbcd5507a23fb20b2c0810f2e0ef40f0405d8046017207ec405001102f632f8aa080ef4bbc27680770591028e21c8f46811336bc21c8dbe80e71ffc0914055846a01ca018c031011200c402a8d23078a34c204ec0fd044501263ac81f51b9a1d640c881f50286027408880a300910276383875903221344b25809c81474c8c19980a2815f1d640c840a3823a0b041898c9c80db202c406812280ab00c41ff844f1f9500f60aa811b01de15140b285c50c9500b601e802d017602bc0a380ed09a500f602a803d005a01b41888147017a02ec05180af02ee04440a041778b2a0554449802704a6191c1f5406d80aa00b405d814704dd015618a802c807b00b40a380bb02aa046c18a8176805b051c0aa8055005a00f4077806d044e14bc32590c11dc902963fa81c480db051c02a802d007a055408d8177028e048c405823280ab00f40a3806d00e2029400e823904dd00b60a38019005a010411e80b100aa19241f582458eba062e03d805280ab02c47b580190162051c02a402d807a051c00180c10a8200b201ec03d000608fc00c8eb6807b0cd4001823f1dbe21540a38003047e011401e8e33044a5a840778535236e401a01ec155028e000c11f80450032064caa2818b007a401a11fc04500e2148c06042398ca21d6c2b34235846a0eb411c4235846a0f4c1988fcc846b08fc7eb404382aa08d402181dc847f0f347fc423980e6100c2388fc882e308e42738170847305c43ae8053028e06ce405812282e306cc0a3815501de05c4091864b01fe08e439b90db12de202c90f423982aa051c077864b047217140aa814701de192c860875b036608e442281d9104208fc3c4854700320f9c1f2849725e108fe226838f060106ce0a38155036603bc3268225010608ee2a3804881071cdc0414239828e07b407796a0846b03fc1299094846708cc02986ad05cd08ce0aa8053010a230a118c3190712430a114c053010a231a113c1470059088e7668edd078a3baa10ec76707e101ce0398fd51f960fa47f0407380e63fdc1e7901a80e70f1421c900280d301a40394219848a01ca012c02500e5) (ReplayFast.packedGroup 6 0x3be0c685d1032103ae18b845881cb550402a40e3839a49140ac40e1802e03b205dc225013102c600b84f301c5005e00c887b027e005c077820901d603bc09f8212802f005c077813f028e00648d091bf28865b0c12481852c96076c09b9032802f04fc00b8019012e07840c890db01de02eca4d8212802f04fc07780b101c2039407881472936040c00c826b002e00ac07b84eb031d03de09f814701c202c408180ef01ca03c413580170b32166c8df8019213610ac225832881e3301462a84831889039609f814704c10386058949b01de04fc0728cf6816302c409f800101de051c07980350b0e050c0708c4d077a3012058c13f0032000407781471dda000c0308c5501e602c401a40ef845a026200bc641002e207a075c18519ee0d8c12880e59e16109c77440e38032076204cc01910f600b6071812d01c60494016407f80fe4022016c0e5005a0264123817e813314c40a0402d805a039404c842d01d636340a040eb8e0e1c4c11b966c81cb3734071c003030a0064091813f00c23bda016c147005a075c26d84e281a7014c3ae8212817700340f080348163050c07040afa1e6034c7d340a580f6048a051c14501190276114801a804b040412684f3004a023c05c887504ca1e4ca974073832e0104bae96dd25dd0146302868a807b1fe48b940138a5a14e42a181450cae177400c87db004601cc00d83fd2ac60e8c02880131ae23ae475b816b1bfe394c0ad8625007901ce29c85430bba1f6c0ab805080cf00640048013034901466b88ebd1d720d6c75a403d8bfe066c0cf81c11625006604e806700a2072403980a3162a2d6400c90a5137a37bc5a7809d16b2019c02881c9162a1afc1c28b488033006409f8067106e177401e865d204100f603380510392055c03980a5023202740518b15092a039401e884701d60e141c78d8b06a22d3c2548def2b3a26f45a888d1089204e412b40a580320274051813f00ce01cc02881c901ca177432e8db88147019c9cc806700a207240398b3b0956019c41b80510392210c9a38b2302521c3a04ec03d2b5617ec033c03d00ab000c00d40518006015402884db0032019c07f81cf150e1b1c41b96cf137e255c4c24067955a019c00c80550f0204fc2ee80bb019a499c028803d07222a1cad582310862058a033c0550956210c02bc38f15350156549803d07222a0441b9399150e56ac052810880a300642ee813f017616aa00cc07b003100c6ac88b58803f2ab43d48a9a803300c400f812300a2019c00c831700a9014600f8031007a015c02880898622006202bc12301e2015c0b64051807a007c06680ed0b0d00c601e809d00a200c48df807321ca02b418c804507720262039c01f01d900c600f803100e603fca5681910fde05ca039c0b100a3027401e801f006201cc001801b02b2038c066842d01320e3c1a18307011210d4879883701460144788408987f202241d683311b61027600f809d007a02bc07180cd043a0262071d2ed10161372057c073013b027405780b1803e00f40589323031502c607a804509aa1d0407582ca815f02740578003008a55340c640af803e027407a80af23f9027600f80ed007a161a039c01f013900c600f803080ab01cc07b8226806302c4018805501da49e2039c0fb1db900c6018803f25ea038c07f80730dc2046a071c031007e00f40018391022a033c1034031807a02c401880f5021a048a018c03108ce03d2058c03d00060e440768003022a13c48da87072d360334067803f040d00f60aa8147034a02c401e871121b6051c00e84d10b8a06c2058c03d028e01ec05880cd02ea0152058c14700d9029621d8aa2809f038c546403d8bba04fc0b8803d0486139c07a8547009e020a01ec5dd027e03bc09180b1005a136cb5081ed014a00f20bac4db005905c62ee813f02e203bc8ec417185ba177409f81ed2c0217743c0817108a1058e1348a8080c7202c3fc81ee803f018c0a38003072204fc104807b003e003406e90db01e703cc0b140dd831206340c880f31dda0604864401f80f600040a1801f04a203840c28c4d180a0ef462a943501b9007e03d8035236a03c400f8185021b015c06e401f80f600d40a181151e4e2ab4053946f0fda077c2d7400d801a007a031c07b028e000c1c8813f0002067408681a302ea0264038863500c6445401f91b082eb068c0ce87fb0321018e03892e10c6a09cc88a81750f6a018a0d1c247033a04fc0d19297068e12d20d1c003028e0f2a0cec237027e051c0ce929701324bb43c6419d827e0614123847c8313061402b819081e703cc1ff83bd1dbd038607f825308c64e14070800f00160b320b1cedb03023bb209bc001026e04bc2c38253184e0ef465b4137889e10e46aa412f9a5a0ef47f640e9981a009206ec551028604bc0c840db837a48c2068c0e90692056205ac003062a0312048c1930171023e025804f02d501e6b6e818c80d301a406e927d01a218f409b406981ba49f4068863d00f207ec0f98069016a051c00180db0122023c5374069a2020d4c196804f051a196c03440db81a201e40fc81470006070c0c980db02c602340cd819f14f6072c54741638f8a034431e81470322002206dc0db2ab62b2206dc08d2ab62a0a05ac0b5040238d41ff8e3881a31a2c06d80dd00f2000c93e822f033a006cad5816301a2)))) (q (q (ReplayFast.packedGroup 6 0x3e82014c00b2bbe0064004807b00da00840668d91005205440198355064600c2019c00300f603346c88ceb1af23be474a82e9009d00c6001807b003211640578fad1a2a3cdc6d182e902be2a4a014c07b00161f5c0b6402180f6002c3eb8021023e05b2010c0030032031403680150a4601c4a8380a509ce006c402801902b20024334807b1b8200c200ac00300161f5c03d801901ea16b437f80c48017006400a80290012002c09d81a4802b56bc001800b00422c9458e8445002a01ec01486751142006c01981f900fa2cec17784e70a3a0852019c00b00422c9458e807b0032115c05594e1166500a6001800b004200cc00c8ac1163a00540458445164a228400d8145013600a2019c019006656bc56d4033803256bc01f4015800600540058021150212540cd80c30976006ca168aa28053000c00c80c500f6017c01480b103f2115c0a68046802b000c00c80788017002c07680030016025c3da80ff099a050c2a8807b250252a400a87d501e2043c0428033016203cc2778631008500ce001800b028601f40338145005f074400d40158faa1fd48fe853702e5002e031801500320024042807b00161fec01e802f1f823cbc2e8813c805f000c0e8809d19ee028c00d40078006001c250400b80ea025c00c8459092e115c031801500b202140a1807b0ff61fe409081790d3a1a8c04a8033005e002c2079161021500be04b80590032115c22c807b002a1fec0bc814302421a7435180950ff21fcc03a84970752002404282d100fe475c208802e812b125c15583d7068a0a74206882280ff000c04b808500f60d5c355910d1e4e027203ac0030032116422b843100ea018c32b801500b200240c98c8d07aa0b4403f81c70036051410787fb02d101fe00a808516861fe43554075812a0052031c01500f61fec091401580060064042807b002a018c0e281a903ea05b4080965f2c4206e403f40638006005400c8009028a006c0e88003010a018c03d805900ea02cc00a81450036006404b8fc10d56115c22c83d506960d14b4780fd081a021a031c0150a56018a00ac01500f606cc04f401580f6027c04280ad2342202c00a40ad80b2027c8fe808500f6003204fc097010a01ec04f803500f601a400c80092202155406f409f810a01ec06684d3000601ecb2f816c80b3021403d87070faa02ec056809f09da02c402c40bb80061f54383808500f61ebc144965f09b102b600181430eb61d742d485ad01aa1ab4b2f830b2642038a04ec0031525025e0018394812b1fec0c3408580060064a8480c5010a14b403d813c810b000c00c9509042101fe4e2826c8097000c35986b50d5a4834b4a804b07b101e6004807d14d100960a2802480a319d41cb885e808b12ac0f2404190c21824065403f80fa0022016c0790053011401482092eca08240288045000600b4014803f0082049c0bf403f807e398a028c0030052398c02880790412031418b803e80f3011401480990415014601480bb0169011601480990406000c014802d1cc6048c23e846d00e24664918803f9d8e0834709402d800600a40168029018a0c440288029008a160c01f8e6300f246e403f8703010a38dc1f4823c810b08347e2407fadba034203cc03f024501468808029008a160c03c403f8052011409284d2805300fc00b801500a2005403d802901a63c2a014c03f002a040c00b865700021db403f8177184e00a203fc483034d0146074802f04960022017c4291cc5005601f802f0eda005467b80170eda000424183bd1fbe32cc028801700fd014612e868a805f01cc6aa802f21b61384696402f80e6355401f8c271a8e000401780950e6e0142017c03f01fe005c01740739dee01cc042844f1db102161ff803f00021cdc86d80851952014600b81910196025c028825e810b005c86d80ff005f00bc0904073889e00fc00b812f00e601fe004910102c901ce01f80170d1632dc00a800104b900fe01f805f8446137402f807300fe40ac21b8d5480ff0f041d68d4680e7088c26e805f09be353202fc05f02aa044c07f90da80bf05cc056403f807e017c03f903900e63534213825b201101fe01f807f010a106c1e084232021021612d805e80ff00fc02f807384ce0a4201fc07300f6000c03f809d003600fc0429042813b01ec114407f80e601ec0018e630c3e0272039c07b00060914114801b010a01fa01fc6250c3a39fa007c00f007e07da012c01700e621ec01240778c7a01da012c199004a0004080824d243200e404b817681af08849b040d1831a0022035c0d70006136c03d8019028620a403596dd008a034206bc4db01ae062426d807b01c2038e058823a81c3436c06bc4db00f602c407a40c3906e256416a820d264d008e0c981ca800f0b5c011800701160ec2060c919117102ce05982bd19020b6c64740b1802e1a2a03ec2d70286035c05891ff024a03fc03e851f023501f6070800101ae02c403e81250aa2050c07f811b05ae0304345921b181247aa060c07101dd02c606b8125028603fc16b911501c601c401f80b10a5a046a058c0c301620302071c0f700fa0b5c07186aa81ef0b5c09280ff039a035c0a1875d0e663d1408d40d780060b5c0c8818501ae31ea03ec2d700f903c609884cb000103be11f8523008a02c4061407d81de3cbc03e8125028630b492a836f1871) (q (ReplayFast.packedGroup 6 0x3c0df80e4801f0174034800f003200b2034c01919ed011e1cb805f1dd9004e0d595af0012004c4c8804680cf0624000c00103c1014e000805280cb000405b4007a20a001a031c0010961018610f800680bf114c003405d811a001a02dc14302690166000845c80af00040ec4003800648a2027c00103b50136001832e8097000400194e2808f0fdc0034043800247ca01fc0030ae900ee2e08006804f059c003401d80022d7a00dc00116810066000887a801f001c00181c9001e446a00ac143000202c443d811c800f00040018015003600c40038009155a2acc33a879f10ca26c44d9894f128200ac01f4015800600c40038009002a009c54040158002000c3638031000e00245568ab3080212544d5962720c62a74a6390c5150d001e000800300622ab4559801500762a0400395990801001e00184a508c2001a00ac003003600040018041156604b4082801d150e2a8c1cb883929a226fc44c8043003210c400a4043800604145438041025a0074551883929a2270c47182ba8083000400b81d8807f00040018031155a2acc3cf806100dd00e626280a901f100be07c831f00710096012802f016100f6000887b02f500ae096802a8073069c76540378eda02a41cb40358002000c1cd402580060004012403381fe00ba018c1250002050c07f887b024100be0008182805700040ca4029811203aa00fd71f03e1001600290fa8033005c00f4011800607fa006c003000a420a003c4ab00062a1a000c1430006004403d802b0202048408d824d0032009c00d80370002001c00796dd017e502c03885512d4606b425a40078286000c015807b020200440068027003600dc04680010236093400c800719e647ac20788fb0f85009e061802905a900460a1807b0056040408d80270032002457a806700221a2a015c019001a00ac560802715ea001401782d32a362b82015c00d004e001400c802b2b5e00bc018838f045500c600180c310d2006c4d5942d20c62c5436581a12a862c92017c1bb06e6079a015d5af166500460a1807b006e004408d402989120242008d42d0022050c001807b003203740c688c10fae52f2008c0ff00020014318863b0c7a077423f847905f1003600180271546000c00c800d14de56bc540400d8286000c0068a87003229bc03d81010236195caa0801b036a00a455087c3033e00441db8439020e036c71d40298286000c03d81010032003408d8a6f150e550400d81b50002195c12681cb032600ac4d8894f005100ae00180052b7e015a014c6150c2603e42fe81dd155900360a18003285a12bc83481c30036006453780bd03c624f4540400781e6001c006402780060fb400c802714de04ac33a88390eaa4c9c9e78193091202e454040278006050c1f68019004e002403381a51072000432b8029003601ac20f86c7137e255c073862703a617f40a48ad0805300640138009005226f483292b32b7e0fbc56040298286009c0338001003220e42528009034a03fc9c0887115a21f1412780770071009e41c80030cea10f41f6807b004e006c01595cb1d863bfc7798145293a02347728cf307d24664783402787da0322010c14501f1007e04c8240802b116c42e40138006006455681c91676004c5ac84ab002e21ec9cc801b03ca116c781401380062ab40e48b3b092a4cec00195ab04ee053a005c0b101d9001e0478082800b002c03d81430fae0054002941511821544010814b02a2004c126805b0162163428f84e9004e001c0e64013800607ac4028184800f01040fe400580160e1400180190012005432b800b0fae050c03d8005023e054c00f8119000e10c40098081018a558c0188145074616a400d854f01ae057413c8c291aea359c0b085ff0c460302009c003001600540148019000e115c2568459000a054c00f800900f6004c017801b0066042c01a86ab06d20f5407e8c3e806b47d40434033a4ce0dbc355402f828a00d4034800101e6083c880804c8027000c08c8019001201ec00940078006002c00281530052006400f81190012005403d8007005e004e02780131af635dc65f8145077900be005836f1f81004e001802e800f000c00a80190012002c014800502a6007c08c800702a201ec06285392c4648a41f38c73014e0dbc1708b7a800f000c00c80070026031200fc003001600140a8814b0fae0064004807b0066007c1aa832302d648a498681870f863ae4402836f036e3efc79f8da91d1e3c3a00fc00300660404126800b000a052c0a980290032002400a807b059e212cb08950f0216007c001969504360194aeb40338202002c0028151029600641508458800b002c3eb8015028601ec00c929f0b5a00c400281208063000c29680c4800b000c0058015218a00643eb807b0b5a103c0a185af0aae00a400480052a1e046408b804b0396007e02e803101bd001600580150fae01ec2d6800300f63c9c556801f000a147c0538c7301410016a37800480530054005801900521db43eb807b101607bc67b852b234201ca018c145233900a60019196802b002c862800b070a0052010c38500150056076800300f601b401080cd00161f5c0a18019001200a400a87a724f100a6001831f0cd2580400d40158016577c00c8009004201b400a802909ce13bc0188355006500c603d801908b20c8c7d68d15077a) (ReplayFast.packedGroup 4 0x2cec33a879f10ca26c44d988991136018458e8005001a031c1c68b33087a00ac028400d80362cec3cf88651362253c30a849d028a390c0218e40800b006c59d879f10ca26c44a7803b03261854262849d01521db49b1400380aa009412795af002612bc20391e500061f0cb258043092e0ea4022802f02fa0e3420a80050096033c58e80b3001900be0128209009a26dcad7801b167600bc09680a68007101c2579547004a082401a8497075200f42238415008a000c9204045892e548c154805a8007125cad78209009a000c1ea804b009e48143558b1c807b0ea447a8602806b19a40128209037656bc78e8eff1676383ca4d805900761e3a009c013004b0404012803c8053051409680a9035e00a47d04013ab5e0e942c54011a18a00d2007c05d0032011c05a8cf68017002c00780112a8204040df80548023002c00c80110405003e0058011001e00c4004400f801e002e00580e5008a002c03180130091011e1cb804680930c7c1cb8049008f011c78540498092436c017c05f005e2cea023c3971df2526c023400b80c6002c029802b0003116c000405380120114024c12500ce011a005c01300c6002c0968057002e2b02005c055086a0004005800880030e5c00b8ef9000201240294063802601a40318011003501a6009801b0202))) (q (ReplayFast.packedGroup 3 0x15434b80071692477c0218019004240f2009c00b0006004400e800516b2019443289b3117600ec00795af162a12640c9821704c6036401340118016000c0028065001e56bc58a867503aa1db4011800b00ca21944d8894f16b2423c30a803900a9003e0058005000619d45a88b59003a110c0cf83b70cbe00ec26280f900520152002c00b0006001433a8b51003a197c221819f076e22a402a84c5006d00160058005000656bc33040058016000cad78b15000a03b2006c00b0af9001600c84992836024c1268133293602c4016816f007e007a001c011004a56bc33a801b00060824019800e8007000cad780250036) (q (ReplayFast.packedGroup 2 0x4140014005800a015c0038111002a00140968056800f001c42395fd00a9001e00195ab0001001600b80038062000c0044001800a04b4001800b003a000456840058006002c0208ad08007002c0078005000619d45ac801d00ca00ec43289b11366253c44d806116860044218800d0752004c84786130c2a) (ReplayFast.packedGroup 0 0x50002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37250 : (runProg 6 (evenMask 217) (s37250,get4 s37250 0) p37250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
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
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [12] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [12] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h32 h42 h60 h62 h63 h64 h80 h88 h96 h103 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u42 Z2335 42) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u58 := (R u62 (R u60 (R u42 Z2958 42) 60) 62)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s37250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u88 Z2879 88),(R Z7775 u64 64),(R u1 Z3 1)⟩,⟨Z561,Z4170,Z561,Z561⟩,⟨Z1378,Z5960,Z1378,Z1378⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R Z7192 u16 16) u80 80),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩⟩,⟨⟨Z141,(R (R (R Z3315 u96 96) u124 124) u127 127),Z141,Z141⟩,⟨(R Z774 u80 80),(R (R Z4757 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1495 93),Z6380,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2275,Z7383,Z2275,Z2275⟩⟩,⟨⟨Z285,Z3531,Z285,Z285⟩,⟨Z1024,(R (R Z5007 u32 32) u96 96),Z1024,Z1024⟩,⟨Z1825,(R Z6803 u58 58),Z1825,Z1825⟩,⟨(R u49 Z2494 49),(R (R Z7472 u16 16) u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3813,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u88 Z1228 88),(R (R Z5369 u32 32) u96 96),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1964,(R (R (R Z6943 u16 16) u58 58) u80 80),Z1964,Z1964⟩,⟨Z2673,(R Z7594 u58 58),Z2673,Z2673⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u113 Z2934 113),Z7801,(R u65 Z30 65)⟩,⟨(R Z590 u16 16),(R (R Z4326 u32 32) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1403,Z6016,Z1403,Z1403⟩,⟨Z2199,Z7238,Z2199,Z2199⟩⟩,⟨⟨Z174,Z3341,Z174,Z174⟩,⟨Z908,(R (R Z4827 u32 32) u96 96),Z908,Z908⟩,⟨(R u29 Z1564 29),Z6552,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2316 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z302,Z3596,Z302,Z302⟩,⟨(R u29 Z1051 29),Z5090,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1847,Z6840,Z1847,Z1847⟩,⟨(R u113 Z2519 113),Z7490,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z476,Z3861,Z476,Z476⟩,⟨(R u29 Z1255 29),(R (R Z5459 u32 32) u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2015 103),Z6984,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u62 Z2749 62),Z7705,(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3045,(R (R Z7831 u58 58) u64 64),(R u65 Z63 65)⟩,⟨(R Z616 u80 80),(R (R Z4516 u32 32) u96 96),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u60 Z1428 60),(R (R Z6305 u16 16) u80 80),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2229,Z7273,Z2229,Z2229⟩⟩,⟨⟨Z190,Z3413,Z190,Z190⟩,⟨Z960,(R (R Z4910 u32 32) u96 96),Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2383 45),(R (R Z7440 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z334,Z3675,Z334,Z334⟩,⟨(R Z1119 u24 24),(R (R Z5144 u32 32) u96 96),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1863,Z6858,Z1863,Z1863⟩,⟨(R u113 Z2556 113),Z7520,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z511 u106 106),Z3884,(R Z511 u106 106),(R Z511 u106 106)⟩,⟨(R Z1330 u58 58),Z5593,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨Z2046,Z7017,Z2046,Z2046⟩,⟨(R Z2785 u126 126),(R Z7729 u64 64),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u109 (R u93 Z3150 93) 109),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z715,Z4576,Z715,Z715⟩,⟨(R u29 Z1471 29),(R (R (R Z6340 u16 16) u58 58) u80 80),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2247,(R (R Z7305 u16 16) u80 80),Z2247,Z2247⟩⟩,⟨⟨Z260,Z3464,Z260,Z260⟩,⟨Z998,(R (R Z4955 u32 32) u96 96),Z998,Z998⟩,⟨(R Z1788 u39 39),(R (R Z6780 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R Z7456 u16 16) u80 80),(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3756,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R Z1170 u24 24),Z5271,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1936,Z6903,Z1936,Z1936⟩,⟨(R u113 Z2612 113),Z7548,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z542,Z4083,Z542,Z542⟩,⟨Z1354,(R (R Z5711 u32 32) u96 96),Z1354,Z1354⟩,⟨(R u103 Z2064 103),Z7082,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2846,Z7748,Z2846,Z2846⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2883,(R Z7781 u64 64),(R u1 Z18 1)⟩,⟨Z565,(R (R Z4210 u32 32) u96 96),Z565,Z565⟩,⟨Z1385,Z5974,Z1385,Z1385⟩,⟨(R u109 Z2128 109),(R (R Z7196 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩⟩,⟨⟨Z150,Z3319,Z150,Z150⟩,⟨(R u49 (R u1 Z850 1) 49),Z4775,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1500,Z6396,Z1500,Z1500⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z7396 u58 58) u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩⟩,⟨⟨Z289,Z3538,Z289,Z289⟩,⟨(R u88 Z1028 88),Z5017,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1829,Z6811,Z1829,Z1829⟩,⟨(R u113 Z2507 113),(R (R Z7477 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3821,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u88 Z1234 88),Z5378,(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z1970,Z6948,Z1970,Z1970⟩,⟨(R Z2678 u124 124),(R Z7622 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z2995 u106 106) u124 124) u126 126),Z7806,Z35⟩,⟨Z595,(R (R Z4379 u32 32) u96 96),Z595,Z595⟩,⟨Z1409,(R (R Z6041 u16 16) u80 80),Z1409,Z1409⟩,⟨Z2211,Z7248,Z2211,Z2211⟩⟩,⟨⟨Z178,Z3359,Z178,Z178⟩,⟨Z926,Z4844,Z926,Z926⟩,⟨(R u63 (R u29 Z1568 29) 63),(R Z6598 u64 64),(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u109 Z2320 109),(R (R Z7416 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z308,Z3633,Z308,Z308⟩,⟨(R u93 Z1077 93),(R (R Z5116 u32 32) u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1851,(R Z6845 u58 58),Z1851,Z1851⟩,⟨(R u49 Z2525 49),Z7495,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z486,Z3868,Z486,Z486⟩,⟨(R u93 Z1281 93),(R (R Z5510 u32 32) u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2024 103),(R Z6989 u58 58),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u62 Z2754 62),Z7710,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3049 u124 124),(R Z7839 u64 64),(R u65 Z67 65)⟩,⟨(R u45 (R u29 Z637 29) 45),(R (R Z4530 u32 32) u96 96),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1442,(R (R Z6314 u16 16) u80 80),Z1442,Z1442⟩,⟨Z2235,(R Z7280 u58 58),Z2235,Z2235⟩⟩,⟨⟨Z194,Z3432,Z194,Z194⟩,⟨Z971,Z4921,Z971,Z971⟩,⟨Z1735,(R (R Z6749 u16 16) u80 80),Z1735,Z1735⟩,⟨(R u45 Z2395 45),(R (R Z7444 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u103 Z341 103),Z3691,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u88 Z1125 88),(R (R Z5211 u32 32) u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1867,Z6863,Z1867,Z1867⟩,⟨(R u49 Z2578 49),Z7525,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z517,Z3979,Z517,Z517⟩,⟨Z1341,(R (R Z5603 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2050,(R (R Z7069 u16 16) u80 80),Z2050,Z2050⟩,⟨Z2794,Z7733,Z2794,Z2794⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z721 u80 80),Z4735,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R (R Z6345 u16 16) u64 64) u80 80),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u60 Z2252 60),Z7310,(R u60 Z2252 60),(R u60 Z2252 60)⟩⟩,⟨⟨Z265,Z3489,Z265,Z265⟩,⟨Z1005,Z4974,Z1005,Z1005⟩,⟨(R u103 Z1797 103),(R (R Z6785 u16 16) u80 80),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2472,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2472,Z2472⟩⟩,⟨⟨Z380,Z3762,Z380,Z380⟩,⟨(R u88 Z1177 88),Z5323,(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨(R Z1945 u46 46),Z6918,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u113 Z2616 113),(R Z7554 u58 58),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z546,Z4104,Z546,Z546⟩,⟨Z1358,(R (R Z5720 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2068,Z7088,Z2068,Z2068⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z7756 u58 58),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2887,(R Z7786 u64 64),(R u65 Z22 65)⟩,⟨Z573,Z4220,Z573,Z573⟩,⟨Z1392,Z5986,Z1392,Z1392⟩,⟨(R (R u42 Z2158 42) u46 46),(R (R Z7200 u16 16) u80 80),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩⟩,⟨⟨Z161,Z3325,Z161,Z161⟩,⟨(R u113 (R u65 Z876 65) 113),Z4787,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1508 29),Z6436,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2302 45),(R (R Z7402 u16 16) u80 80),(R u45 Z2302 45),(R u45 Z2302 45)⟩⟩,⟨⟨Z293,Z3574,Z293,Z293⟩,⟨(R u88 Z1032 88),Z5058,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1833,Z6829,Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R (R Z7481 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z455,Z3827,Z455,Z455⟩,⟨(R u88 Z1243 88),Z5408,(R u88 Z1243 88),(R u88 Z1243 88)⟩,⟨Z1974,Z6953,Z1974,Z1974⟩,⟨(R u49 Z2682 49),(R Z7632 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2999,(R Z7814 u64 64),(R u1 Z39 1)⟩,⟨Z605,Z4434,Z605,Z605⟩,⟨Z1413,(R (R Z6176 u16 16) u80 80),Z1413,Z1413⟩,⟨Z2217,Z7257,Z2217,Z2217⟩⟩,⟨⟨Z182,Z3378,Z182,Z182⟩,⟨Z932,(R (R Z4854 u32 32) u96 96),Z932,Z932⟩,⟨(R u93 Z1593 93),Z6624,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u109 Z2324 109),(R (R Z7421 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z323 u39 39),Z3642,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1095,Z5122,Z1095,Z1095⟩,⟨Z1855,Z6849,Z1855,Z1855⟩,⟨(R u49 Z2532 49),(R Z7500 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z497,Z3876,Z497,Z497⟩,⟨(R u93 Z1299 93),(R (R Z5533 u32 32) u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u103 Z2028 103),Z6995,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2772,Z7714,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u60 Z3061 60),(R (R Z7847 u58 58) u64 64),(R u65 Z71 65)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4535 u32 32) u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R (R Z1461 u96 96) u124 124),(R (R Z6322 u16 16) u80 80),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨Z2239,(R (R Z7294 u16 16) u80 80),Z2239,Z2239⟩⟩,⟨⟨(R u65 Z227 65),Z3452,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z985,(R (R Z4926 u32 32) u96 96),Z985,Z985⟩,⟨(R Z1759 u106 106),Z6756,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u109 Z2412 109),(R (R Z7448 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u103 Z345 103),Z3715,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u88 Z1135 88),(R (R Z5236 u32 32) u96 96),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6871 u58 58),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u49 Z2588 49),Z7532,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z524,Z4032,Z524,Z524⟩,⟨Z1345,(R (R Z5657 u32 32) u96 96),Z1345,Z1345⟩,⟨(R Z2055 u39 39),(R (R Z7074 u16 16) u80 80),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2810 u39 39),(R Z7738 u58 58),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z746 u16 16),Z4741,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1487 93),Z6352,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z7316,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩⟩,⟨⟨Z270,Z3498,Z270,Z270⟩,⟨(R u88 Z1016 88),Z4986,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1815,(R (R Z6789 u16 16) u80 80),Z1815,Z1815⟩,⟨Z2482,(R (R Z7464 u16 16) u80 80),Z2482,Z2482⟩⟩,⟨⟨(R u88 Z389 88),Z3767,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨(R u88 Z1181 88),Z5346,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R Z1950 u46 46),(R (R Z6935 u16 16) u80 80),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u60 Z2637 60),(R Z7560 u64 64),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨Z551,Z4134,Z551,Z551⟩,⟨Z1363,(R (R Z5743 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2072,(R Z7134 u58 58),Z2072,Z2072⟩,⟨Z2869,(R Z7762 u64 64),Z2869,Z2869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u113 Z2921 113),(R Z7796 u64 64),(R u65 Z26 65)⟩,⟨Z580,Z4274,Z580,Z580⟩,⟨Z1396,Z6000,Z1396,Z1396⟩,⟨Z2191,Z7205,Z2191,Z2191⟩⟩,⟨⟨Z165,Z3333,Z165,Z165⟩,⟨Z904,Z4793,Z904,Z904⟩,⟨(R u93 Z1532 93),(R Z6524 u58 58),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R Z7406 u16 16) u80 80),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩⟩,⟨⟨Z297,Z3591,Z297,Z297⟩,⟨Z1039,Z5073,Z1039,Z1039⟩,⟨Z1837,Z6834,Z1837,Z1837⟩,⟨(R u113 Z2515 113),(R (R (R Z7485 u16 16) u64 64) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z471,Z3854,Z471,Z471⟩,⟨(R u88 Z1250 88),Z5445,(R u88 Z1250 88),(R u88 Z1250 88)⟩,⟨(R u103 Z2009 103),(R Z6958 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2731,Z7695,Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u63 (R u60 Z3006 60) 63),(R Z7822 u64 64),(R u1 Z43 1)⟩,⟨(R Z612 u80 80),(R (R Z4471 u32 32) u96 96),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1421,Z6237,Z1421,Z1421⟩,⟨Z2222,Z7266,Z2222,Z2222⟩⟩,⟨⟨Z186,Z3393,Z186,Z186⟩,⟨Z941,Z4863,Z941,Z941⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6700 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),(R (R Z7436 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z329,Z3649,Z329,Z329⟩,⟨Z1114,(R (R Z5138 u32 32) u96 96),Z1114,Z1114⟩,⟨Z1859,Z6854,Z1859,Z1859⟩,⟨(R u113 Z2552 113),Z7516,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z507 u106 106),Z3880,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1315,Z5542,Z1315,Z1315⟩,⟨Z2042,Z7009,Z2042,Z2042⟩,⟨(R Z2781 u126 126),Z7721,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R u60 (R Z3074 u58 58) 60) u64 64),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z693 u16 16) u46 46),Z4567,(R (R Z693 u16 16) u46 46),(R (R Z693 u16 16) u46 46)⟩,⟨(R (R Z1465 u96 96) u124 124),(R (R Z6330 u16 16) u80 80),(R (R Z1465 u96 96) u124 124),(R (R Z1465 u96 96) u124 124)⟩,⟨(R u42 Z2243 42),(R (R Z7300 u16 16) u80 80),(R u42 Z2243 42),(R u42 Z2243 42)⟩⟩,⟨⟨Z247,Z3458,Z247,Z247⟩,⟨Z991,Z4939,Z991,Z991⟩,⟨(R Z1763 u106 106),Z6766,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2435,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z354,Z3722,Z354,Z354⟩,⟨Z1148,(R (R Z5259 u32 32) u96 96),Z1148,Z1148⟩,⟨Z1924,(R Z6877 u64 64),Z1924,Z1924⟩,⟨(R u113 Z2602 113),(R Z7536 u58 58),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z536,Z4069,Z536,Z536⟩,⟨Z1349,Z5667,Z1349,Z1349⟩,⟨(R u103 Z2060 103),(R (R Z7078 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2835 u127 127),Z7743,(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z3311 u124 124) u126 126) u127 127),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z767,Z4751,Z767,Z767⟩,⟨(R u93 Z1491 93),Z6368,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2260,(R Z7369 u64 64),Z2260,Z2260⟩⟩,⟨⟨Z281,Z3505,Z281,Z281⟩,⟨(R u88 Z1020 88),Z4997,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1821,Z6793,Z1821,Z1821⟩,⟨(R Z2486 u80 80),(R (R Z7468 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u88 Z398 88),Z3794,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1187,(R (R Z5363 u32 32) u96 96),Z1187,Z1187⟩,⟨Z1957,(R (R Z6939 u16 16) u80 80),Z1957,Z1957⟩,⟨(R u60 Z2648 60),Z7581,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z557,Z4152,Z557,Z557⟩,⟨Z1370,Z5779,Z1370,Z1370⟩,⟨Z2076,Z7180,Z2076,Z2076⟩,⟨(R u88 Z2873 88),Z7770,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2880,Z7776,(R u1 Z4 1)⟩,⟨Z562,Z4174,Z562,Z562⟩,⟨Z1380,Z5968,Z1380,Z1380⟩,⟨(R u45 (R u42 Z2090 42) 45),(R (R Z7193 u16 16) u80 80),(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩⟩,⟨⟨Z146,(R (R (R Z3316 u96 96) u124 124) u126 126),Z146,Z146⟩,⟨Z776,Z4768,Z776,Z776⟩,⟨(R u93 Z1497 93),Z6384,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2277,(R Z7387 u64 64),Z2277,Z2277⟩⟩,⟨⟨Z286,Z3533,Z286,Z286⟩,⟨Z1025,(R (R Z5008 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1826,(R Z6805 u64 64),Z1826,Z1826⟩,⟨(R u49 Z2497 49),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z429,Z3816,Z429,Z429⟩,⟨(R u88 Z1230 88),Z5373,(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨Z1967,(R (R Z6944 u16 16) u80 80),Z1967,Z1967⟩,⟨(R Z2675 u124 124),(R Z7611 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2942,(R Z7802 u64 64),(R u65 Z31 65)⟩,⟨(R Z591 u16 16),(R (R Z4327 u32 32) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1406,(R Z6020 u58 58),Z1406,Z1406⟩,⟨Z2207,Z7239,Z2207,Z2207⟩⟩,⟨⟨Z175,Z3351,Z175,Z175⟩,⟨Z920,(R (R Z4838 u32 32) u96 96),Z920,Z920⟩,⟨(R u29 Z1565 29),Z6564,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2317 109),(R (R Z7412 u16 16) u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z303,Z3613,Z303,Z303⟩,⟨(R u29 Z1057 29),(R (R Z5091 u32 32) u96 96),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1848,Z6841,Z1848,Z1848⟩,⟨(R u113 Z2521 113),Z7491,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u42 Z477 42),Z3862,(R u42 Z477 42),(R u42 Z477 42)⟩,⟨(R u29 Z1260 29),(R (R Z5460 u32 32) u96 96),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u103 Z2016 103),Z6985,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2750,Z7706,Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3046 u124 124) u127 127),(R Z7832 u64 64),(R u65 Z64 65)⟩,⟨(R Z617 u80 80),(R (R Z4518 u32 32) u96 96),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u60 Z1429 60),(R (R Z6308 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2230,(R Z7275 u58 58),Z2230,Z2230⟩⟩,⟨⟨Z191,Z3422,Z191,Z191⟩,⟨Z962,Z4911,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6722,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R (R Z7441 u16 16) u58 58) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u103 Z335 103),Z3677,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R Z1121 u24 24),(R (R Z5197 u32 32) u96 96),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1864,(R Z6860 u58 58),Z1864,Z1864⟩,⟨(R u113 Z2557 113),(R Z7521 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z512,Z3885,Z512,Z512⟩,⟨(R Z1333 u58 58),(R (R Z5598 u32 32) u96 96),(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨Z2047,(R (R Z7038 u16 16) u80 80),Z2047,Z2047⟩,⟨(R Z2786 u126 126),(R Z7730 u58 58),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u109 (R u93 Z3151 93) 109),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z718 u80 80),Z4600,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1473 29),(R (R Z6341 u16 16) u80 80),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u60 Z2248 60),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u60 Z2248 60),(R u60 Z2248 60)⟩⟩,⟨⟨Z261,Z3465,Z261,Z261⟩,⟨Z999,Z4960,Z999,Z999⟩,⟨Z1789,(R (R Z6782 u16 16) u80 80),Z1789,Z1789⟩,⟨Z2466,(R (R Z7457 u16 16) u80 80),Z2466,Z2466⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3758,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R Z1172 u24 24),Z5272,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1937,Z6904,Z1937,Z1937⟩,⟨(R u113 Z2613 113),(R Z7549 u58 58),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z543,Z4084,Z543,Z543⟩,⟨Z1355,(R (R Z5712 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u103 Z2065 103),Z7084,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2852,Z7749,Z2852,Z2852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u88 Z2884 88),Z7782,(R u65 Z19 65)⟩,⟨Z567,(R (R Z4211 u32 32) u96 96),Z567,Z567⟩,⟨Z1388,Z5976,Z1388,Z1388⟩,⟨(R Z2133 u106 106),(R (R Z7197 u16 16) u80 80),(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩,⟨⟨Z158,Z3320,Z158,Z158⟩,⟨(R u113 (R u65 Z866 65) 113),Z4779,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z6408,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2292 u106 106) u124 124),(R (R Z7398 u16 16) u80 80),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩⟩,⟨⟨Z290,Z3540,Z290,Z290⟩,⟨Z1029,Z5023,Z1029,Z1029⟩,⟨Z1830,Z6812,Z1830,Z1830⟩,⟨(R u113 Z2508 113),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u88 Z1237 88),Z5384,(R u88 Z1237 88),(R u88 Z1237 88)⟩,⟨Z1971,Z6949,Z1971,Z1971⟩,⟨(R Z2679 u124 124),(R Z7626 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2996 u106 106) u124 124),(R Z7807 u64 64),(R u1 Z36 1)⟩,⟨Z599,Z4386,Z599,Z599⟩,⟨Z1410,(R (R Z6110 u16 16) u80 80),Z1410,Z1410⟩,⟨Z2212,Z7249,Z2212,Z2212⟩⟩,⟨⟨Z179,Z3366,Z179,Z179⟩,⟨Z927,(R (R Z4849 u32 32) u96 96),Z927,Z927⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6608,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u109 Z2321 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z314,Z3635,Z314,Z314⟩,⟨(R u93 Z1082 93),Z5117,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1852,Z6846,Z1852,Z1852⟩,⟨(R u49 Z2526 49),Z7497,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z488,Z3873,Z488,Z488⟩,⟨(R u93 Z1286 93),Z5516,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2025 103),(R Z6991 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨Z2757,(R Z7711 u64 64),Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3050 u124 124) u127 127),(R Z7840 u58 58),(R u65 Z68 65)⟩,⟨(R u45 (R u29 Z638 29) 45),(R (R Z4531 u32 32) u96 96),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1447,(R (R Z6316 u16 16) u80 80),Z1447,Z1447⟩,⟨Z2236,(R Z7282 u64 64),Z2236,Z2236⟩⟩,⟨⟨(R u1 Z195 1),Z3433,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z979,Z4922,Z979,Z979⟩,⟨Z1750,Z6753,Z1750,Z1750⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z7445 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u103 Z342 103),Z3707,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u88 Z1132 88),Z5213,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1869,Z6864,Z1869,Z1869⟩,⟨(R u49 Z2579 49),Z7526,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z518,Z3980,Z518,Z518⟩,⟨Z1342,(R (R Z5604 u32 32) u96 96),Z1342,Z1342⟩,⟨(R Z2051 u39 39),(R (R Z7071 u16 16) u80 80),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u63 Z2796 63),Z7734,(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z722,Z4736,Z722,Z722⟩,⟨(R u93 Z1484 93),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u42 Z2253 42),Z7311,(R u42 Z2253 42),(R u42 Z2253 42)⟩⟩,⟨⟨Z266,Z3491,Z266,Z266⟩,⟨Z1009,(R (R Z4980 u32 32) u96 96),Z1009,Z1009⟩,⟨(R u103 Z1798 103),(R (R Z6786 u16 16) u80 80),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2473,(R (R Z7461 u16 16) u80 80),Z2473,Z2473⟩⟩,⟨⟨(R u88 Z382 88),Z3763,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u88 Z1178 88),Z5340,(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨(R Z1946 u46 46),Z6924,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u113 Z2617 113),Z7555,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z547,Z4106,Z547,Z547⟩,⟨Z1359,(R (R Z5721 u32 32) u96 96),Z1359,Z1359⟩,⟨Z2069,Z7089,Z2069,Z2069⟩,⟨(R (R Z2866 u24 24) u64 64),Z7757,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2893,(R Z7790 u64 64),(R u65 Z23 65)⟩,⟨Z574,Z4254,Z574,Z574⟩,⟨Z1393,Z5988,Z1393,Z1393⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R Z7201 u16 16) u64 64) u80 80),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩⟩,⟨⟨Z162,Z3327,Z162,Z162⟩,⟨Z894,(R (R Z4788 u32 32) u96 96),Z894,Z894⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6496,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u45 Z2303 45),(R (R Z7403 u16 16) u80 80),(R u45 Z2303 45),(R u45 Z2303 45)⟩⟩,⟨⟨Z294,Z3575,Z294,Z294⟩,⟨(R u88 Z1033 88),Z5060,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1834,Z6831,Z1834,Z1834⟩,⟨(R u113 Z2512 113),(R (R (R Z7482 u16 16) u64 64) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z459,Z3829,Z459,Z459⟩,⟨(R u88 Z1246 88),(R (R Z5420 u32 32) u96 96),(R u88 Z1246 88),(R u88 Z1246 88)⟩,⟨Z1976,Z6954,Z1976,Z1976⟩,⟨(R u49 Z2694 49),Z7689,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u63 (R u60 Z3000 60) 63),(R (R Z7816 u58 58) u64 64),(R u1 Z40 1)⟩,⟨Z606,Z4436,Z606,Z606⟩,⟨Z1415,(R Z6224 u58 58),Z1415,Z1415⟩,⟨Z2218,Z7258,Z2218,Z2218⟩⟩,⟨⟨Z183,Z3382,Z183,Z183⟩,⟨Z933,(R (R Z4855 u32 32) u96 96),Z933,Z933⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z6626 u64 64),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u109 Z2325 109),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z325 u39 39),Z3644,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1101,(R (R Z5127 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1856,Z6850,Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z7512,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z499,Z3877,Z499,Z499⟩,⟨Z1304,(R (R Z5536 u32 32) u96 96),Z1304,Z1304⟩,⟨(R u103 Z2029 103),(R Z6998 u58 58),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2773,(R Z7715 u58 58),Z2773,Z2773⟩⟩⟩,⟨⟨⟨Z87,(R u60 Z3062 60),(R Z7849 u58 58),Z87⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4536 u32 32) u96 96),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R Z1462 u96 96) u124 124),(R (R Z6324 u16 16) u80 80),(R (R Z1462 u96 96) u124 124),(R (R Z1462 u96 96) u124 124)⟩,⟨Z2240,(R (R Z7296 u16 16) u80 80),Z2240,Z2240⟩⟩,⟨⟨(R u65 Z232 65),Z3454,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z986,Z4927,Z986,Z986⟩,⟨(R Z1760 u106 106),Z6758,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7449 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨(R u103 Z346 103),Z3716,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u88 Z1137 88),Z5242,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R u109 Z1906 109),Z6872,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2589 49),Z7533,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z531,Z4035,Z531,Z531⟩,⟨Z1346,(R (R Z5658 u32 32) u96 96),Z1346,Z1346⟩,⟨(R u103 Z2057 103),(R (R Z7075 u16 16) u80 80),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u103 Z2816 103),(R Z7740 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z747 u16 16),Z4742,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1488 93),Z6358,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u42 Z2257 42),Z7318,(R u42 Z2257 42),(R u42 Z2257 42)⟩⟩,⟨⟨Z275,Z3500,Z275,Z275⟩,⟨Z1017,Z4987,Z1017,Z1017⟩,⟨Z1818,(R (R (R Z6790 u16 16) u58 58) u80 80),Z1818,Z1818⟩,⟨(R Z2483 u80 80),(R (R (R Z7465 u16 16) u58 58) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u88 Z391 88),Z3773,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u88 Z1182 88),(R (R Z5352 u32 32) u96 96),(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨Z1951,(R (R Z6936 u16 16) u80 80),Z1951,Z1951⟩,⟨(R u60 Z2645 60),Z7562,(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z554,Z4138,Z554,Z554⟩,⟨Z1365,Z5757,Z1365,Z1365⟩,⟨Z2073,(R Z7151 u64 64),Z2073,Z2073⟩,⟨(R u88 Z2870 88),(R Z7763 u58 58),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u113 Z2927 113),Z7797,(R u65 Z27 65)⟩,⟨Z581,Z4275,Z581,Z581⟩,⟨Z1400,Z6006,Z1400,Z1400⟩,⟨Z2194,Z7208,Z2194,Z2194⟩⟩,⟨⟨Z166,Z3335,Z166,Z166⟩,⟨Z905,(R (R Z4802 u32 32) u96 96),Z905,Z905⟩,⟨(R u93 Z1534 93),Z6536,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2313 109),(R (R Z7407 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z298,Z3593,Z298,Z298⟩,⟨Z1042,Z5075,Z1042,Z1042⟩,⟨Z1838,Z6837,Z1838,Z1838⟩,⟨(R u113 Z2516 113),(R (R (R Z7486 u16 16) u58 58) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u42 Z472 42),Z3858,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨(R (R u88 Z1251 88) u96 96),(R (R Z5454 u32 32) u96 96),(R (R u88 Z1251 88) u96 96),(R (R u88 Z1251 88) u96 96)⟩,⟨(R u103 Z2010 103),Z6961,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2734,(R Z7696 u64 64),Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u60 Z3009 60),(R Z7824 u58 58),(R u1 Z44 1)⟩,⟨(R Z613 u80 80),(R (R Z4513 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u60 Z1422 60),(R (R Z6296 u16 16) u80 80),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2223,(R Z7269 u58 58),Z2223,Z2223⟩⟩,⟨⟨Z187,Z3395,Z187,Z187⟩,⟨Z957,Z4864,Z957,Z957⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6702 u58 58),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2359 109),(R (R Z7437 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u103 Z330 103),Z3651,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R Z1116 u24 24),(R (R Z5139 u32 32) u96 96),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1860,(R Z6855 u64 64),Z1860,Z1860⟩,⟨(R u113 Z2553 113),Z7517,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z508 u106 106),Z3881,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1318,Z5545,Z1318,Z1318⟩,⟨Z2043,Z7010,Z2043,Z2043⟩,⟨(R Z2782 u126 126),(R Z7722 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R u60 (R Z3075 u58 58) 60) u64 64),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z694 u16 16) u46 46),Z4568,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1468 29),(R (R Z6332 u16 16) u80 80),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u42 Z2244 42),(R (R Z7301 u16 16) u80 80),(R u42 Z2244 42),(R u42 Z2244 42)⟩⟩,⟨⟨Z255,Z3460,Z255,Z255⟩,⟨Z992,(R (R Z4941 u32 32) u96 96),Z992,Z992⟩,⟨Z1765,Z6770,Z1765,Z1765⟩,⟨(R (R Z2456 u46 46) u64 64),(R (R Z7453 u16 16) u80 80),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩⟩,⟨⟨Z357,Z3733,Z357,Z357⟩,⟨Z1165,(R (R Z5262 u32 32) u96 96),Z1165,Z1165⟩,⟨Z1925,(R Z6881 u58 58),Z1925,Z1925⟩,⟨(R u113 Z2603 113),Z7537,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z538,(R (R Z4077 u32 32) u96 96),Z538,Z538⟩,⟨Z1351,Z5693,Z1351,Z1351⟩,⟨(R u103 Z2061 103),(R (R (R Z7079 u16 16) u58 58) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2840,(R Z7745 u58 58),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R (R Z3312 u96 96) u124 124) u126 126) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z771 u80 80),Z4752,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1492 93),Z6374,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u60 Z2261 60),Z7372,(R u60 Z2261 60),(R u60 Z2261 60)⟩⟩,⟨⟨Z282,Z3506,Z282,Z282⟩,⟨(R u88 Z1021 88),(R (R Z5002 u32 32) u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1822,Z6795,Z1822,Z1822⟩,⟨(R Z2487 u80 80),(R (R Z7469 u16 16) u80 80),(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z401 u80 80),Z3795,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1192,(R (R Z5364 u32 32) u96 96),Z1192,Z1192⟩,⟨Z1961,(R (R Z6940 u16 16) u80 80),Z1961,Z1961⟩,⟨Z2651,Z7582,Z2651,Z2651⟩⟩,⟨⟨Z558,Z4154,Z558,Z558⟩,⟨Z1374,Z5807,Z1374,Z1374⟩,⟨Z2082,(R (R Z7188 u16 16) u80 80),Z2082,Z2082⟩,⟨(R u88 Z2875 88),Z7771,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u88 Z2881 88),Z7777,(R u1 Z11 1)⟩,⟨Z563,Z4175,Z563,Z563⟩,⟨Z1383,(R (R Z5970 u16 16) u80 80),Z1383,Z1383⟩,⟨(R u109 Z2121 109),(R (R Z7194 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩⟩,⟨⟨Z147,Z3317,Z147,Z147⟩,⟨(R u49 (R u1 Z840 1) 49),Z4769,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1498 93),Z6388,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨Z2286,(R Z7391 u64 64),Z2286,Z2286⟩⟩,⟨⟨Z287,Z3534,Z287,Z287⟩,⟨(R u88 Z1026 88),Z5015,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1827,Z6807,Z1827,Z1827⟩,⟨(R u49 Z2505 49),(R (R Z7474 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3818,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u88 Z1231 88),Z5376,(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z1968,(R (R (R Z6945 u16 16) u64 64) u80 80),Z1968,Z1968⟩,⟨(R Z2676 u124 124),Z7612,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z2993 u106 106) u124 124) u126 126),Z7803,(R u65 Z32 65)⟩,⟨Z593,Z4334,Z593,Z593⟩,⟨Z1407,Z6024,Z1407,Z1407⟩,⟨Z2209,Z7240,Z2209,Z2209⟩⟩,⟨⟨Z176,Z3352,Z176,Z176⟩,⟨Z923,Z4839,Z923,Z923⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6572,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u109 Z2318 109),(R (R Z7414 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z305,Z3620,Z305,Z305⟩,⟨(R u93 Z1070 93),(R (R Z5104 u32 32) u96 96),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1849,Z6842,Z1849,Z1849⟩,⟨Z2522,Z7492,Z2522,Z2522⟩⟩,⟨⟨(R u42 Z478 42),Z3864,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R u29 Z1261 29),Z5476,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2021 103),Z6986,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u62 Z2751 62),Z7707,(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3047 u124 124) u127 127),(R Z7834 u58 58),(R u65 Z65 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z4519 u32 32) u96 96),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u60 Z1433 60),(R (R Z6310 u16 16) u80 80),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨Z2231,(R Z7277 u64 64),Z2231,Z2231⟩⟩,⟨⟨Z192,Z3424,Z192,Z192⟩,⟨Z967,Z4915,Z967,Z967⟩,⟨Z1712,Z6725,Z1712,Z1712⟩,⟨(R u45 Z2386 45),(R (R Z7442 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u103 Z336 103),Z3689,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u88 Z1122 88),Z5198,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1865,Z6861,Z1865,Z1865⟩,⟨(R u113 Z2558 113),Z7522,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z513,Z3973,Z513,Z513⟩,⟨Z1335,(R (R Z5599 u32 32) u96 96),Z1335,Z1335⟩,⟨Z2048,(R (R Z7053 u16 16) u80 80),Z2048,Z2048⟩,⟨Z2787,(R (R Z7731 u58 58) u64 64),Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z719 u80 80),Z4676,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z6342 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2249,Z7307,Z2249,Z2249⟩⟩,⟨⟨Z262,Z3467,Z262,Z262⟩,⟨Z1003,(R (R Z4968 u32 32) u96 96),Z1003,Z1003⟩,⟨(R Z1791 u39 39),(R (R Z6783 u16 16) u80 80),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2467,(R (R (R Z7458 u16 16) u58 58) u80 80),Z2467,Z2467⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3759,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1173 u24 24),(R (R Z5316 u32 32) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1940,(R Z6914 u58 58),Z1940,Z1940⟩,⟨(R u113 Z2614 113),Z7550,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z544,Z4086,Z544,Z544⟩,⟨Z1356,(R (R Z5713 u32 32) u96 96),Z1356,Z1356⟩,⟨(R u103 Z2066 103),Z7085,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z7753 u64 64),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u88 Z2885 88),(R Z7784 u58 58),(R u65 Z20 65)⟩,⟨Z568,Z4213,Z568,Z568⟩,⟨Z1390,Z5978,Z1390,Z1390⟩,⟨(R u42 Z2151 42),(R (R Z7198 u16 16) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩⟩,⟨⟨Z159,Z3321,Z159,Z159⟩,⟨(R u113 (R u65 Z872 65) 113),Z4784,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1506 29),Z6426,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2293 u124 124),(R (R Z7400 u16 16) u80 80),(R Z2293 u124 124),(R Z2293 u124 124)⟩⟩,⟨⟨Z291,Z3566,Z291,Z291⟩,⟨Z1030,Z5042,Z1030,Z1030⟩,⟨Z1831,(R Z6815 u58 58),Z1831,Z1831⟩,⟨(R u113 Z2509 113),(R (R Z7479 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3825,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u88 Z1239 88),Z5403,(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1972,Z6950,Z1972,Z1972⟩,⟨(R Z2680 u124 124),(R Z7630 u58 58),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z2997 u106 106) u126 126),(R Z7809 u58 58),(R u1 Z37 1)⟩,⟨Z600,(R (R Z4426 u32 32) u96 96),Z600,Z600⟩,⟨Z1411,(R (R Z6112 u16 16) u80 80),Z1411,Z1411⟩,⟨Z2213,Z7250,Z2213,Z2213⟩⟩,⟨⟨Z180,Z3373,Z180,Z180⟩,⟨Z930,(R (R Z4850 u32 32) u96 96),Z930,Z930⟩,⟨(R u93 Z1590 93),Z6612,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2322 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z317,Z3639,Z317,Z317⟩,⟨(R u93 Z1083 93),Z5118,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1853,(R Z6847 u64 64),Z1853,Z1853⟩,⟨(R u49 Z2528 49),(R Z7498 u58 58),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z491,Z3874,Z491,Z491⟩,⟨(R u93 Z1287 93),(R (R Z5521 u32 32) u96 96),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2026 103),Z6993,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2763,Z7712,Z2763,Z2763⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3051 u127 127),(R (R Z7841 u58 58) u64 64),(R u65 Z69 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4533 u32 32) u96 96),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1453,(R (R Z6318 u16 16) u80 80),Z1453,Z1453⟩,⟨Z2237,(R Z7286 u64 64),Z2237,Z2237⟩⟩,⟨⟨Z218,Z3434,Z218,Z218⟩,⟨Z983,Z4923,Z983,Z983⟩,⟨Z1751,Z6754,Z1751,Z1751⟩,⟨(R u109 Z2409 109),(R (R Z7446 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z343,Z3708,Z343,Z343⟩,⟨(R u88 Z1133 88),Z5217,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1870,(R Z6868 u64 64),Z1870,Z1870⟩,⟨(R u49 Z2586 49),Z7527,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z519,(R (R Z4006 u32 32) u96 96),Z519,Z519⟩,⟨Z1343,(R (R Z5653 u32 32) u96 96),Z1343,Z1343⟩,⟨(R Z2052 u39 39),(R (R Z7072 u16 16) u80 80),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u63 Z2802 63),Z7735,(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z724,Z4738,Z724,Z724⟩,⟨(R u93 Z1485 93),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 (R u42 Z2254 42) 60),Z7313,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩⟩,⟨⟨Z267,Z3495,Z267,Z267⟩,⟨(R Z1014 u24 24),Z4981,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u103 Z1808 103),(R (R Z6787 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2475,(R (R Z7462 u16 16) u80 80),Z2475,Z2475⟩⟩,⟨⟨(R u88 Z385 88),Z3764,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u88 Z1179 88),(R (R Z5341 u32 32) u96 96),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨(R Z1948 u46 46),(R (R Z6932 u16 16) u80 80),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2628,(R Z7556 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z548,Z4126,Z548,Z548⟩,⟨Z1360,(R (R Z5738 u32 32) u96 96),Z1360,Z1360⟩,⟨Z2070,(R Z7092 u58 58),Z2070,Z2070⟩,⟨Z2867,(R Z7758 u64 64),Z2867,Z2867⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u49 Z2907 49),(R Z7794 u58 58),(R u65 Z24 65)⟩,⟨Z575,Z4258,Z575,Z575⟩,⟨Z1394,Z5992,Z1394,Z1394⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),Z7202,(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩⟩,⟨⟨Z163,Z3328,Z163,Z163⟩,⟨Z900,Z4789,Z900,Z900⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6504,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u45 Z2305 45),(R (R Z7404 u16 16) u80 80),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z295,Z3578,Z295,Z295⟩,⟨(R u88 Z1034 88),(R (R Z5062 u32 32) u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1835,Z6832,Z1835,Z1835⟩,⟨(R u113 Z2513 113),(R (R (R Z7483 u16 16) u58 58) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z460,Z3830,Z460,Z460⟩,⟨(R (R u88 Z1248 88) u96 96),(R (R Z5432 u32 32) u96 96),(R (R u88 Z1248 88) u96 96),(R (R u88 Z1248 88) u96 96)⟩,⟨(R u103 Z2004 103),Z6955,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u113 Z2708 113),Z7691,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u63 (R u60 Z3004 60) 63),Z7818,(R u1 Z41 1)⟩,⟨Z607,Z4452,Z607,Z607⟩,⟨Z1416,(R (R Z6234 u16 16) u80 80),Z1416,Z1416⟩,⟨Z2219,Z7259,Z2219,Z2219⟩⟩,⟨⟨Z184,Z3384,Z184,Z184⟩,⟨Z934,Z4859,Z934,Z934⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6656,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2326 109),(R (R Z7434 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z326 u39 39),Z3645,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1102,Z5129,Z1102,Z1102⟩,⟨Z1857,Z6851,Z1857,Z1857⟩,⟨(R u113 Z2550 113),Z7513,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z502,Z3878,Z502,Z502⟩,⟨Z1307,(R (R Z5537 u32 32) u96 96),Z1307,Z1307⟩,⟨Z2030,Z7001,Z2030,Z2030⟩,⟨Z2776,Z7718,Z2776,Z2776⟩⟩⟩,⟨⟨⟨Z88,(R u60 Z3072 60),(R (R Z7852 u58 58) u64 64),Z88⟩,⟨Z671,(R (R Z4539 u32 32) u96 96),Z671,Z671⟩,⟨(R Z1463 u124 124),(R (R Z6326 u16 16) u80 80),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2241,(R (R Z7298 u16 16) u80 80),Z2241,Z2241⟩⟩,⟨⟨(R u65 Z233 65),Z3455,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z988,Z4931,Z988,Z988⟩,⟨Z1761,(R Z6763 u64 64),Z1761,Z1761⟩,⟨(R u109 Z2421 109),(R (R (R Z7450 u16 16) u58 58) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z347,Z3718,Z347,Z347⟩,⟨Z1140,(R (R Z5247 u32 32) u96 96),Z1140,Z1140⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6873 u64 64),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2590 49),Z7534,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z533,Z4050,Z533,Z533⟩,⟨Z1347,(R (R Z5659 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u103 Z2058 103),(R (R Z7076 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u103 Z2819 103),Z7741,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z748 u16 16),Z4745,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),Z6360,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u60 (R u42 Z2258 42) 60),Z7323,(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩⟩,⟨⟨Z276,Z3501,Z276,Z276⟩,⟨Z1018,(R (R Z4991 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1819,(R (R Z6791 u16 16) u80 80),Z1819,Z1819⟩,⟨(R Z2484 u80 80),(R (R Z7466 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z392,Z3774,Z392,Z392⟩,⟨(R u88 Z1184 88),Z5353,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1954,(R (R Z6937 u16 16) u80 80),Z1954,Z1954⟩,⟨(R u60 Z2646 60),(R (R Z7565 u58 58) u64 64),(R u60 Z2646 60),(R u60 Z2646 60)⟩⟩,⟨⟨Z555,(R (R Z4146 u32 32) u96 96),Z555,Z555⟩,⟨Z1368,Z5774,Z1368,Z1368⟩,⟨Z2074,(R Z7170 u58 58),Z2074,Z2074⟩,⟨Z2871,(R (R Z7767 u58 58) u64 64),Z2871,Z2871⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u113 Z2928 113),Z7798,(R u65 Z28 65)⟩,⟨Z585,Z4278,Z585,Z585⟩,⟨Z1401,Z6008,Z1401,Z1401⟩,⟨Z2197,Z7209,Z2197,Z2197⟩⟩,⟨⟨Z167,Z3337,Z167,Z167⟩,⟨Z906,(R (R Z4815 u32 32) u96 96),Z906,Z906⟩,⟨(R (R Z1552 u96 96) u126 126),Z6540,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨(R u109 Z2314 109),(R (R (R Z7408 u16 16) u58 58) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z299,Z3594,Z299,Z299⟩,⟨(R u29 Z1044 29),(R (R Z5077 u32 32) u96 96),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1845,(R Z6838 u64 64),Z1845,Z1845⟩,⟨(R u113 Z2517 113),(R (R (R (R Z7487 u16 16) u58 58) u64 64) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u42 Z474 42),Z3859,(R u42 Z474 42),(R u42 Z474 42)⟩,⟨(R (R u88 Z1252 88) u96 96),(R (R Z5455 u32 32) u96 96),(R (R u88 Z1252 88) u96 96),(R (R u88 Z1252 88) u96 96)⟩,⟨(R u103 Z2012 103),Z6964,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2744,Z7697,Z2744,Z2744⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u63 Z3012 63),(R Z7826 u64 64),(R u1 Z45 1)⟩,⟨(R Z614 u80 80),(R (R Z4514 u32 32) u96 96),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u60 Z1423 60),(R (R Z6298 u16 16) u80 80),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨Z2224,(R Z7271 u64 64),Z2224,Z2224⟩⟩,⟨⟨Z188,Z3399,Z188,Z188⟩,⟨Z958,Z4872,Z958,Z958⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6704 u58 58),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2364 109),(R (R Z7438 u16 16) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z331,Z3671,Z331,Z331⟩,⟨(R Z1117 u24 24),(R (R Z5142 u32 32) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1861,Z6856,Z1861,Z1861⟩,⟨(R u113 Z2554 113),Z7518,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z509 u106 106),Z3882,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1321,Z5554,Z1321,Z1321⟩,⟨Z2044,(R Z7013 u58 58),Z2044,Z2044⟩,⟨Z2783,(R Z7726 u64 64),Z2783,Z2783⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R u60 Z3077 60) u64 64),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z695 u16 16) u46 46),Z4572,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u29 Z1469 29),(R (R Z6336 u16 16) u80 80),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R Z7302 u16 16) u80 80),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩⟩,⟨⟨Z256,Z3462,Z256,Z256⟩,⟨Z993,Z4942,Z993,Z993⟩,⟨(R Z1786 u39 39),Z6771,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z7454 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z360,Z3735,Z360,Z360⟩,⟨Z1167,(R (R Z5263 u32 32) u96 96),Z1167,Z1167⟩,⟨Z1927,(R Z6883 u64 64),Z1927,Z1927⟩,⟨(R u113 Z2604 113),Z7546,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z539,(R (R Z4078 u32 32) u96 96),Z539,Z539⟩,⟨Z1352,Z5694,Z1352,Z1352⟩,⟨(R u103 Z2062 103),(R (R Z7080 u16 16) u80 80),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2841,Z7746,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z3313 u96 96) u124 124) u126 126) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z772 u80 80),Z4755,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1493 93),Z6376,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2262 60),(R Z7376 u64 64),(R u60 Z2262 60),(R u60 Z2262 60)⟩⟩,⟨⟨Z283,Z3508,Z283,Z283⟩,⟨(R u88 Z1022 88),(R (R Z5003 u32 32) u96 96),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1823,Z6799,Z1823,Z1823⟩,⟨(R u49 Z2490 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z406,Z3799,Z406,Z406⟩,⟨Z1193,(R (R Z5367 u32 32) u96 96),Z1193,Z1193⟩,⟨Z1962,(R (R Z6941 u16 16) u80 80),Z1962,Z1962⟩,⟨Z2660,Z7586,Z2660,Z2660⟩⟩,⟨⟨Z559,Z4155,Z559,Z559⟩,⟨Z1375,Z5874,Z1375,Z1375⟩,⟨Z2083,(R (R Z7189 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u88 Z2876 88),(R Z7773 u58 58),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u88 Z2882 88),(R Z7779 u58 58),(R u1 Z12 1)⟩,⟨Z564,Z4176,Z564,Z564⟩,⟨Z1384,(R (R Z5972 u16 16) u80 80),Z1384,Z1384⟩,⟨(R u109 Z2122 109),(R (R Z7195 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩⟩,⟨⟨Z148,Z3318,Z148,Z148⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4773 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1499 93),(R Z6392 u58 58),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7395 u58 58),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩⟩,⟨⟨Z288,Z3536,Z288,Z288⟩,⟨(R u88 Z1027 88),Z5016,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z1828,Z6809,Z1828,Z1828⟩,⟨(R u113 Z2506 113),(R (R (R Z7476 u16 16) u58 58) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3820,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u88 Z1233 88),Z5377,(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨Z1969,Z6946,Z1969,Z1969⟩,⟨Z2677,(R Z7620 u58 58),Z2677,Z2677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z2994 u124 124) u126 126),(R Z7805 u58 58),(R u65 Z34 65)⟩,⟨Z594,(R (R Z4378 u32 32) u96 96),Z594,Z594⟩,⟨Z1408,(R Z6026 u64 64),Z1408,Z1408⟩,⟨Z2210,(R Z7245 u58 58),Z2210,Z2210⟩⟩,⟨⟨Z177,Z3357,Z177,Z177⟩,⟨Z924,Z4840,Z924,Z924⟩,⟨(R u29 Z1567 29),Z6580,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2319 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z306,Z3632,Z306,Z306⟩,⟨(R u93 Z1076 93),Z5110,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1850,Z6843,Z1850,Z1850⟩,⟨(R u49 Z2523 49),Z7494,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,⟨(R u29 Z1267 29),Z5499,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2022 103),Z6987,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2753,(R Z7709 u58 58),Z2753,Z2753⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3048 u124 124) u127 127),(R Z7836 u64 64),(R u65 Z66 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4529 u32 32) u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1441,(R (R Z6312 u16 16) u80 80),Z1441,Z1441⟩,⟨Z2232,Z7278,Z2232,Z2232⟩⟩,⟨⟨Z193,Z3427,Z193,Z193⟩,⟨Z970,Z4916,Z970,Z970⟩,⟨(R u42 Z1723 42),(R (R Z6733 u16 16) u80 80),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨Z340,Z3690,Z340,Z340⟩,⟨(R u88 Z1124 88),Z5204,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1866,(R Z6862 u64 64),Z1866,Z1866⟩,⟨(R u49 Z2576 49),Z7524,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z516,Z3975,Z516,Z516⟩,⟨Z1337,(R (R Z5602 u32 32) u96 96),Z1337,Z1337⟩,⟨Z2049,(R (R Z7068 u16 16) u80 80),Z2049,Z2049⟩,⟨Z2791,(R Z7732 u64 64),Z2791,Z2791⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z720 u80 80),Z4733,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z6344 u16 16) u80 80),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u60 Z2250 60),Z7309,(R u60 Z2250 60),(R u60 Z2250 60)⟩⟩,⟨⟨Z263,Z3488,Z263,Z263⟩,⟨Z1004,Z4973,Z1004,Z1004⟩,⟨(R u103 Z1796 103),(R (R Z6784 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2469,(R (R Z7459 u16 16) u80 80),Z2469,Z2469⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3761,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u88 Z1175 88),Z5318,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1943,(R (R Z6917 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u113 Z2615 113),Z7553,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z545,Z4088,Z545,Z545⟩,⟨Z1357,(R (R Z5719 u32 32) u96 96),Z1357,Z1357⟩,⟨Z2067,Z7086,Z2067,Z2067⟩,⟨(R (R Z2864 u24 24) u64 64),Z7754,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u88 Z2886 88),Z7785,(R u65 Z21 65)⟩,⟨Z569,Z4215,Z569,Z569⟩,⟨Z1391,Z5980,Z1391,Z1391⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R Z7199 u16 16) u58 58) u80 80),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩⟩,⟨⟨Z160,Z3323,Z160,Z160⟩,⟨(R u113 (R u65 Z875 65) 113),Z4786,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6428,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z7401 u16 16) u80 80),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩⟩,⟨⟨Z292,Z3572,Z292,Z292⟩,⟨Z1031,Z5043,Z1031,Z1031⟩,⟨Z1832,(R Z6817 u64 64),Z1832,Z1832⟩,⟨(R u113 Z2510 113),(R (R (R Z7480 u16 16) u58 58) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3826,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u88 Z1240 88),Z5404,(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z1973,Z6952,Z1973,Z1973⟩,⟨Z2681,(R (R Z7631 u58 58) u64 64),Z2681,Z2681⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z2998 u106 106) u124 124) u126 126),(R Z7811 u64 64),(R u1 Z38 1)⟩,⟨Z601,(R (R Z4427 u32 32) u96 96),Z601,Z601⟩,⟨Z1412,(R (R Z6174 u16 16) u80 80),Z1412,Z1412⟩,⟨Z2214,Z7251,Z2214,Z2214⟩⟩,⟨⟨Z181,Z3375,Z181,Z181⟩,⟨Z931,(R (R Z4853 u32 32) u96 96),Z931,Z931⟩,⟨(R u93 Z1591 93),(R Z6620 u58 58),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u109 Z2323 109),(R (R (R Z7420 u16 16) u58 58) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z322 u39 39),Z3641,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1091,Z5121,Z1091,Z1091⟩,⟨Z1854,Z6848,Z1854,Z1854⟩,⟨(R u49 Z2529 49),Z7499,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z496,Z3875,Z496,Z496⟩,⟨(R u93 Z1292 93),(R (R Z5532 u32 32) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2027 103),Z6994,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2764,Z7713,Z2764,Z2764⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u60 Z3060 60),(R Z7845 u64 64),(R u65 Z70 65)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4534 u32 32) u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R Z1460 u96 96),(R (R Z6320 u16 16) u80 80),(R Z1460 u96 96),(R Z1460 u96 96)⟩,⟨Z2238,(R (R Z7293 u16 16) u80 80),Z2238,Z2238⟩⟩,⟨⟨(R u65 Z221 65),Z3451,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z984,Z4924,Z984,Z984⟩,⟨Z1754,Z6755,Z1754,Z1754⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7447 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u103 Z344 103),Z3710,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u88 Z1134 88),(R (R Z5224 u32 32) u96 96),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1871,Z6869,Z1871,Z1871⟩,⟨(R u49 Z2587 49),Z7529,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z522,(R (R Z4007 u32 32) u96 96),Z522,Z522⟩,⟨Z1344,(R (R Z5654 u32 32) u96 96),Z1344,Z1344⟩,⟨(R Z2053 u39 39),(R (R Z7073 u16 16) u80 80),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u63 Z2805 63),Z7736,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z745 u16 16),(R (R Z4740 u32 32) u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1486 93),Z6350,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u42 Z2255 42),Z7314,(R u42 Z2255 42),(R u42 Z2255 42)⟩⟩,⟨⟨Z269,Z3496,Z269,Z269⟩,⟨(R Z1015 u24 24),Z4985,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z1809 103),(R (R Z6788 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2478,(R (R Z7463 u16 16) u80 80),Z2478,Z2478⟩⟩,⟨⟨Z386,Z3765,Z386,Z386⟩,⟨(R u88 Z1180 88),Z5343,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R Z1949 u46 46),(R (R Z6933 u16 16) u80 80),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u60 Z2633 60),Z7559,(R u60 Z2633 60),(R u60 Z2633 60)⟩⟩,⟨⟨Z550,Z4130,Z550,Z550⟩,⟨Z1362,(R (R Z5739 u32 32) u96 96),Z1362,Z1362⟩,⟨Z2071,Z7126,Z2071,Z2071⟩,⟨Z2868,(R Z7760 u58 58),Z2868,Z2868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2916 u58 58) u61 61),(R (R Z7795 u58 58) u64 64),(R u65 Z25 65)⟩,⟨Z579,(R (R Z4270 u32 32) u96 96),Z579,Z579⟩,⟨Z1395,Z5996,Z1395,Z1395⟩,⟨Z2189,Z7204,Z2189,Z2189⟩⟩,⟨⟨Z164,Z3331,Z164,Z164⟩,⟨Z901,Z4790,Z901,Z901⟩,⟨(R u93 Z1531 93),Z6510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2306 45),(R (R Z7405 u16 16) u80 80),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z296,Z3589,Z296,Z296⟩,⟨Z1035,Z5064,Z1035,Z1035⟩,⟨Z1836,Z6833,Z1836,Z1836⟩,⟨(R u113 Z2514 113),(R (R Z7484 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u42 Z466 42),Z3841,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R (R u88 Z1249 88) u96 96),(R (R Z5443 u32 32) u96 96),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨(R u103 Z2007 103),Z6957,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2719 113),Z7692,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u63 (R u60 Z3005 60) 63),(R Z7820 u58 58),(R u1 Z42 1)⟩,⟨Z611,(R (R Z4470 u32 32) u96 96),Z611,Z611⟩,⟨(R u60 Z1417 60),(R (R Z6236 u16 16) u80 80),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2220,(R Z7264 u64 64),Z2220,Z2220⟩⟩,⟨⟨Z185,Z3385,Z185,Z185⟩,⟨Z936,Z4862,Z936,Z936⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6670 u64 64),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2328 109),(R (R Z7435 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z328,Z3647,Z328,Z328⟩,⟨Z1113,Z5132,Z1113,Z1113⟩,⟨Z1858,(R Z6853 u58 58),Z1858,Z1858⟩,⟨(R u113 Z2551 113),Z7515,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z506,Z3879,Z506,Z506⟩,⟨Z1309,(R (R Z5538 u32 32) u96 96),Z1309,Z1309⟩,⟨Z2041,(R Z7006 u58 58),Z2041,Z2041⟩,⟨Z2779,(R Z7720 u58 58),Z2779,Z2779⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R u60 (R Z3073 u58 58) 60) u64 64),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z692 u16 16),Z4556,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R (R Z1464 u96 96) u124 124),(R (R Z6328 u16 16) u80 80),(R (R Z1464 u96 96) u124 124),(R (R Z1464 u96 96) u124 124)⟩,⟨Z2242,(R (R Z7299 u16 16) u80 80),Z2242,Z2242⟩⟩,⟨⟨Z244,Z3456,Z244,Z244⟩,⟨Z989,Z4933,Z989,Z989⟩,⟨(R Z1762 u106 106),(R (R Z6764 u16 16) u80 80),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z7451 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z353,Z3719,Z353,Z353⟩,⟨Z1146,(R (R Z5258 u32 32) u96 96),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6875 u58 58),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2591 49),Z7535,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z534,Z4062,Z534,Z534⟩,⟨Z1348,Z5666,Z1348,Z1348⟩,⟨(R u103 Z2059 103),(R (R Z7077 u16 16) u80 80),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u103 Z2823 103),Z7742,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u63 (R Z3237 u61 61) 63),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z750,Z4747,Z750,Z750⟩,⟨(R u93 Z1490 93),Z6366,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2259 60),Z7345,(R u60 Z2259 60),(R u60 Z2259 60)⟩⟩,⟨⟨Z277,Z3503,Z277,Z277⟩,⟨Z1019,Z4996,Z1019,Z1019⟩,⟨Z1820,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1820,Z1820⟩,⟨(R Z2485 u80 80),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R u88 Z395 88),Z3793,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1186,Z5357,Z1186,Z1186⟩,⟨Z1956,(R (R Z6938 u16 16) u80 80),Z1956,Z1956⟩,⟨Z2647,(R Z7566 u64 64),Z2647,Z2647⟩⟩,⟨⟨Z556,(R (R Z4147 u32 32) u96 96),Z556,Z556⟩,⟨Z1369,Z5775,Z1369,Z1369⟩,⟨Z2075,(R (R Z7173 u16 16) u80 80),Z2075,Z2075⟩,⟨Z2872,Z7769,Z2872,Z2872⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u113 Z2933 113),(R Z7800 u58 58),(R u65 Z29 65)⟩,⟨(R Z588 u16 16),Z4298,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1402,Z6012,Z1402,Z1402⟩,⟨Z2198,Z7220,Z2198,Z2198⟩⟩,⟨⟨Z172,Z3339,Z172,Z172⟩,⟨Z907,Z4821,Z907,Z907⟩,⟨Z1553,Z6548,Z1553,Z1553⟩,⟨(R u109 Z2315 109),(R (R Z7409 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z300,Z3595,Z300,Z300⟩,⟨(R u29 Z1050 29),Z5079,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1846,Z6839,Z1846,Z1846⟩,⟨(R u113 Z2518 113),(R (R (R Z7488 u16 16) u64 64) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u42 Z475 42),Z3860,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R Z5458 u32 32) u96 96),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,⟨(R u103 Z2013 103),Z6982,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u62 Z2748 62),(R Z7704 u64 64),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u63 Z3018 63),(R Z7830 u58 58),(R u65 Z62 65)⟩,⟨Z615,(R (R Z4515 u32 32) u96 96),Z615,Z615⟩,⟨Z1427,(R (R Z6300 u16 16) u80 80),Z1427,Z1427⟩,⟨Z2225,Z7272,Z2225,Z2225⟩⟩,⟨⟨Z189,Z3408,Z189,Z189⟩,⟨Z959,Z4889,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6716 u16 16) u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2382,(R (R Z7439 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u103 Z333 103),Z3672,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R Z1118 u24 24),(R (R Z5143 u32 32) u96 96),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1862,Z6857,Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z7519 u58 58),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z510 u106 106),Z3883,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1329 u58 58),(R (R Z5587 u32 32) u96 96),(R Z1329 u58 58),(R Z1329 u58 58)⟩,⟨Z2045,Z7016,Z2045,Z2045⟩,⟨(R Z2784 u126 126),(R Z7727 u58 58),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R u60 (R Z3078 u58 58) 60) u64 64),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z714,Z4574,Z714,Z714⟩,⟨(R u29 Z1470 29),(R (R (R Z6338 u16 16) u58 58) u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u42 Z2246 42),(R (R (R Z7304 u16 16) u58 58) u80 80),(R u42 Z2246 42),(R u42 Z2246 42)⟩⟩,⟨⟨Z259,Z3463,Z259,Z259⟩,⟨Z997,Z4947,Z997,Z997⟩,⟨(R Z1787 u39 39),(R (R Z6779 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z7455 u16 16) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z366,Z3737,Z366,Z366⟩,⟨(R Z1169 u24 24),(R (R Z5264 u32 32) u96 96),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1930,(R (R Z6886 u16 16) u80 80),Z1930,Z1930⟩,⟨(R u113 Z2605 113),Z7547,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z541,(R (R Z4079 u32 32) u96 96),Z541,Z541⟩,⟨Z1353,(R (R Z5708 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u103 Z2063 103),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2843,(R Z7747 u64 64),Z2843,Z2843⟩⟩⟩,⟨⟨⟨Z139,(R (R (R Z3314 u96 96) u126 126) u127 127),Z139,Z139⟩,⟨(R Z773 u80 80),Z4756,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1494 93),Z6378,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2273,(R Z7382 u64 64),Z2273,Z2273⟩⟩,⟨⟨Z284,Z3527,Z284,Z284⟩,⟨Z1023,(R (R Z5006 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1824,Z6800,Z1824,Z1824⟩,⟨(R u49 Z2491 49),(R (R (R Z7471 u16 16) u58 58) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3800,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1200,(R (R Z5368 u32 32) u96 96),Z1200,Z1200⟩,⟨Z1963,(R (R Z6942 u16 16) u80 80),Z1963,Z1963⟩,⟨Z2667,(R Z7587 u64 64),Z2667,Z2667⟩⟩,⟨⟨Z560,Z4156,Z560,Z560⟩,⟨Z1376,Z5956,Z1376,Z1376⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R Z7191 u16 16) u80 80),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2877,Z7774,Z2877,Z2877⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37250 ok37250)
