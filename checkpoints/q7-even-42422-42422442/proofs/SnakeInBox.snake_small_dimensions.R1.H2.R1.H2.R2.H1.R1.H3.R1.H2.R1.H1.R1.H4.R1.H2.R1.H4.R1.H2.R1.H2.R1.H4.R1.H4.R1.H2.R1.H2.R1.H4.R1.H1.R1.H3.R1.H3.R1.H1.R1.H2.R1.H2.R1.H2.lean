import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s23491 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 100066497658934) (lf 286731) (lf 286731)) (node (lf 8781505959783715651726) (lf 900819985864589366) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 9076798001593970114710) (lf 1071946878650286116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372063017957162926262)) (node (node (lf 109960357789828) (lf 1144031961552699459) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 9150548940839411433544) (lf 101717107859607) (lf 101717107859607)) (node (lf 7047258181) (lf 130856380727406) (lf 7047258181) (lf 7047258181)) (lf 3227913)) (node (node (lf 1237015) (lf 7895990184446622285868) (lf 1237015) (lf 1237015)) (node (lf 46734412128261) (lf 972886380290555912) (lf 46734412128261) (lf 46734412128261)) (lf 16040943819) (lf 3260743)) (node (node (lf 57727112241189) (lf 900815587818078254) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 891813891221798932) (lf 42336231399437) (lf 42336231399437)) (lf 141303419363565) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 6442999872) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 132503030849709) (lf 9371864823832450269238) (lf 132503030849709) (lf 132503030849709)) (node (lf 1827019) (lf 828759099599880230) (lf 1827019) (lf 1827019)) (lf 141303956283609)) (node (node (lf 13758472331) (lf 918828887084204072) (lf 13758472331) (lf 13758472331)) (node (lf 499763) (lf 1117004865827766348) (lf 499763) (lf 499763)) (node (lf 9003074085041038983332) (lf 129756868477008) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359007)) (node (node (lf 1543675913) (lf 819749695819005996) (lf 1543675913) (lf 1543675913)) (node (lf 14430052551) (lf 7305649320498383061004) (lf 14430052551) (lf 14430052551)) (lf 15906726061) (lf 3539285)) (node (node (lf 11745468587) (lf 9371864819434403758126) (lf 11745468587) (lf 11745468587)) (node (lf 13624729743) (lf 1044936278686892054) (lf 13624729743) (lf 13624729743)) (lf 16443662515) (lf 13086752808))) (node (node (node (lf 13221601413) (lf 1144024269602144328) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412517) (lf 963880277192015936) (lf 64324987412517) (lf 64324987412517)) (node (lf 1585320401457348688) (lf 1153049059096592422) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1999084)) (node (node (lf 11745222795) (lf 109955995140136) (lf 11745222795) (lf 11745222795)) (node (lf 1564735) (lf 1144046255204073568) (lf 1564735) (lf 1564735)) (lf 16577847527) (lf 3440941)) (node (node (lf 1466531) (lf 918828887621337132) (lf 1466531) (lf 1466531)) (node (lf 57729796874309) (lf 140751985016844) (lf 57729796874309) (lf 57729796874309)) (lf 13503521126143666995246) (lf 3195235)) (node (node (lf 130304007577771) (lf 819754093865517108) (lf 130304007577771) (lf 130304007577771)) (node (lf 1513271053890756680) (lf 7305703376888051138596) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 66528440377399) (lf 819749701120606252))) (node (node (node (lf 10134560903) (lf 117658683621460) (lf 10134560903) (lf 10134560903)) (node (lf 1098977826827436180) (lf 1080981565829988416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990885) (lf 140749300170800) (lf 1990885) (lf 1990885)) (lf 141304358969585)) (node (node (lf 1450121) (lf 131948912214056) (lf 1450121) (lf 1450121)) (node (lf 1441187619047702576) (lf 1153012773199069192) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 108807751488355205353373736) (lf 3440955)) (node (node (lf 56628540203047) (lf 1144008871808598060) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906121) (lf 9076536752677232869390) (lf 128107668906121) (lf 128107668906121)) (lf 9372026984762366017710) (lf 3375473)) (node (node (lf 61026049810447) (lf 918833286473154612) (lf 61026049810447) (lf 61026049810447)) (node (lf 12617996332616565440534) (lf 882795692287361060) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 140204444672215) (lf 918829992434565166)))) (node (node (node (node (lf 1204357) (lf 109962102112320) (lf 1204357) (lf 1204357)) (node (lf 26941189365801) (lf 100062001102902) (lf 26941189365801) (lf 26941189365801)) (node (lf 136354006221000) (lf 1044953871812460580) (lf 136354006221000) (lf 136354006221000)) (lf 206716307161192)) (node (node (lf 11476787339) (lf 131954482479200) (lf 11476787339) (lf 11476787339)) (node (lf 7010591510958326464662) (lf 9372026963314640552008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7852564549) (lf 972886384317087812) (lf 7852564549) (lf 7852564549)) (lf 3244301)) (node (node (lf 450583) (lf 6715425585324827770924) (lf 450583) (lf 450583)) (node (lf 97926681115943859833552900) (lf 140751984984072) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 62129722712141) (lf 3375437)) (node (node (lf 26940786647049) (lf 95663954591790) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 6493992586751244533782) (lf 59928551661581) (lf 59928551661581)) (lf 141303419363505) (lf 3408255))) (node (node (node (lf 2483101701) (lf 131954482479168) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 1116992771199762486) (lf 1466419) (lf 1466419)) (node (lf 6510321741) (lf 8781442903887011250214) (lf 6510321741) (lf 6510321741)) (lf 136905641107641)) (node (node (lf 11610988677) (lf 1080958476085461032) (lf 11610988677) (lf 11610988677)) (node (lf 516139) (lf 1080981565829988436) (lf 516139) (lf 516139)) (node (lf 7047274567) (lf 140753998102608) (lf 7047274567) (lf 7047274567)) (lf 3490079)) (node (node (lf 18790645768) (lf 9371765739143089799212) (lf 18790645768) (lf 18790645768)) (node (lf 118210990497927) (lf 1153011673955860492) (lf 118210990497927) (lf 118210990497927)) (lf 16175177933) (lf 3359067)) (node (node (lf 15772016811) (lf 1116988373153251374) (lf 15772016811) (lf 15772016811)) (node (lf 16040845455) (lf 1153049058022850582) (lf 16040845455) (lf 16040845455)) (lf 66528305913909) (lf 10939433000))) (node (node (node (lf 1105927) (lf 963882481382768716) (lf 1105927) (lf 1105927)) (node (lf 11363716799950764670996) (lf 112155823800384) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 193520556818512) (lf 101166881570864) (lf 193520556818512) (lf 193520556818512)) (lf 115457101795695841518534718)) (node (node (lf 1433743) (lf 6442975272) (lf 1433743) (lf 1433743)) (node (lf 8523358271) (lf 14496522320) (lf 8523358271) (lf 8523358271)) (lf 16577781927) (lf 3178801)) (node (node (lf 88255274378863047984037892) (lf 9150503889449974857772) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532530700077023300) (lf 6051207674188580175886) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 16175194343) (lf 3211625)) (node (node (lf 130303739076749) (lf 900818886352961588) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309215443) (lf 8781442902787499622436) (lf 16309215443) (lf 16309215443)) (lf 66528440279127) (lf 963864884029186092))) (node (node (node (lf 13355835527) (lf 131948912214083) (lf 13355835527) (lf 13355835527)) (node (lf 65424633159703) (lf 136347495694400) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990887) (lf 1098997068146311216) (lf 1990887) (lf 1990887)) (lf 3195139)) (node (node (lf 10109185075051545919507) (lf 1144031961552699432) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 175926223011888) (lf 972874285662470152) (lf 175926223011888) (lf 175926223011888)) (lf 136905372803273) (lf 3440961)) (node (node (lf 88859811120682653817520134) (lf 810743594733699118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1044953874296258696) (lf 140749837549582) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 62129856913489) (lf 3178869)) (node (node (lf 97318524510375) (lf 963869282075836468) (lf 97318524510375) (lf 97318524510375)) (node (lf 119311441748119) (lf 9002893903664964468772) (lf 119311441748119) (lf 119311441748119)) (lf 136905775308983) (lf 98960543318068)))) (node (node (node (node (lf 1204359) (lf 5637693504) (lf 1204359) (lf 1204359)) (node (lf 62125695688745) (lf 7896107283534492270646) (lf 62125695688745) (lf 62125695688745)) (node (lf 761939) (lf 1108004266595762212) (lf 761939) (lf 761939)) (lf 136905775554777)) (node (node (lf 42334217674763) (lf 139646433230915) (lf 42334217674763) (lf 42334217674763)) (node (lf 9076653869361651826838) (lf 1080976068271833164) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15638241477) (lf 1062968272469459012) (lf 15638241477) (lf 15638241477)) (lf 3326223)) (node (node (lf 5838921751) (lf 810742496564248620) (lf 5838921751) (lf 5838921751)) (node (lf 8412634141899923931268) (lf 1153052355618258952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 62129722662957) (lf 3178833)) (node (node (lf 10920688686960707141640) (lf 7527172397661583638574) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 100344827939107644646129676) (lf 972867689532129302) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 141303419314353) (lf 3539327))) (node (node (node (lf 4630618117) (lf 139646432993344) (lf 4630618117) (lf 4630618117)) (node (lf 7717969971) (lf 9371909859828724056118) (lf 7717969971) (lf 7717969971)) (node (lf 8523620447) (lf 1044936279760633894) (lf 8523620447) (lf 8523620447)) (lf 136904835801273)) (node (node (lf 13758734477) (lf 1144009971319816232) (lf 13758734477) (lf 13758734477)) (node (lf 11585104751533025017898) (lf 139646433230932) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 7449927719) (lf 3162407)) (node (node (lf 157236471185422) (lf 963864884029161516) (lf 157236471185422) (lf 157236471185422)) (node (lf 8486466154191170060422) (lf 1153018271025725452) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 15906676909) (lf 3318163)) (node (node (lf 59926672416805) (lf 9371909855430677545006) (lf 59926672416805) (lf 59926672416805)) (node (lf 130856783528078) (lf 7305658340891777351716) (lf 130856783528078) (lf 130856783528078)) (lf 16443662517) (lf 6442999848))) (node (node (node (lf 4764803079) (lf 112161125564492) (lf 4764803079) (lf 4764803079)) (node (lf 134702322573461) (lf 1117004865827602496) (lf 134702322573461) (lf 134702322573461)) (node (lf 942181) (lf 1071957878195994672) (lf 942181) (lf 942181)) (lf 141304358756543)) (node (node (lf 1171597) (lf 963880277192015912) (lf 1171597) (lf 1171597)) (node (lf 516143) (lf 828752500516749320) (lf 516143) (lf 516143)) (lf 66528037642281) (lf 3506485)) (node (node (lf 125906229436549) (lf 1116987273641623596) (lf 125906229436549) (lf 125906229436549)) (node (lf 128106595147973) (lf 7231862345302922264590) (lf 128106595147973) (lf 128106595147973)) (lf 16175194287) (lf 3359083)) (node (node (lf 1062944631225090188) (lf 1080962874132135988) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 64327135043605) (lf 882806693040783396) (lf 64327135043605) (lf 64327135043605)) (lf 113039213253971786519461942) (lf 107213927219244))) (node (node (node (lf 7305658333200028598407) (lf 139646433132611) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11437512780695877238806) (lf 1144050653250650176) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1925315) (lf 891820490707484740) (lf 1925315) (lf 1925315)) (lf 3293443)) (node (node (lf 945853788350218387) (lf 1144046255204073512) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 680003) (lf 882806691161735176) (lf 680003) (lf 680003)) (lf 1117020816129425608) (lf 3547567)) (node (node (lf 127005338427527) (lf 7896017207143898185774) (lf 127005338427527) (lf 127005338427527)) (node (lf 5167996939) (lf 1153052356020912142) (lf 5167996939) (lf 5167996939)) (lf 62129722499121) (lf 3252619)) (node (node (lf 131403519221927) (lf 1144013269855010868) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441649815) (lf 8560181053094384680996) (lf 119311441649815) (lf 119311441649815)) (lf 140204310323415) (lf 107214464090164)))) (node (node (node (node (lf 1335435) (lf 117653516083264) (lf 1335435) (lf 1335435)) (node (lf 62126769446957) (lf 7896125297933001785398) (lf 62126769446957) (lf 62126769446957)) (node (lf 1007711) (lf 9076843009546522525732) (lf 1007711) (lf 1007711)) (lf 141303956299961)) (node (node (lf 9887797121270128132100) (lf 783720896249823272) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 136351858475188) (lf 8855401037858544992332) (lf 136351858475188) (lf 136351858475188)) (node (lf 15906676901) (lf 118760544010310) (lf 15906676901) (lf 15906676901)) (lf 3424537)) (node (node (lf 117657878806662) (lf 9371756731943835041836) (lf 117657878806662) (lf 117657878806662)) (node (lf 12027664485213765386246) (lf 6125057699778824273932) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 16175177963) (lf 3391829)) (node (node (lf 1400875) (lf 918829987132964910) (lf 1400875) (lf 1400875)) (node (lf 112713499443340) (lf 8560081966206000955414) (lf 112713499443340) (lf 112713499443340)) (lf 1153054011731804336) (lf 107214061027368))) (node (node (node (lf 10000343173) (lf 963880284506996808) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 9372026953419035902006) (lf 12282388627) (lf 12282388627)) (node (lf 1040479) (lf 1044953871946678310) (lf 1040479) (lf 1040479)) (lf 17181868268)) (node (node (lf 1171471) (lf 100061195714600) (lf 1171471) (lf 1171471)) (node (lf 12752142506) (lf 1117010363385905238) (lf 12752142506) (lf 12752142506)) (lf 16040927463) (lf 3309863)) (node (node (lf 319523) (lf 7896107278036934131756) (lf 319523) (lf 319523)) (node (lf 40136939708425) (lf 118756651696140) (lf 40136939708425) (lf 40136939708425)) (lf 62129856929839) (lf 3473761)) (node (node (lf 90673421238059478307651620) (lf 9372026949020989390894) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843418185) (lf 8707610890496253411364) (lf 62127843418185) (lf 62127843418185)) (lf 16443547829) (lf 139648916504616))) (node (node (node (lf 2617434119) (lf 1117004870861127756) (lf 2617434119) (lf 2617434119)) (node (lf 134702322458773) (lf 131948912214080) (lf 134702322458773) (lf 134702322458773)) (node (lf 942115) (lf 972885283463266352) (lf 942115) (lf 942115)) (lf 1153061708313116862)) (node (node (lf 1450127) (lf 963882476215304232) (lf 1450127) (lf 1450127)) (node (lf 17114325175) (lf 6494001586253917896712) (lf 17114325175) (lf 17114325175)) (lf 108807751488355205487820840) (lf 3424567)) (node (node (lf 1026919682161262724) (lf 9150548925446248644652) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 128106595147913) (lf 8560027918612425900046) (lf 128106595147913) (lf 128106595147913)) (lf 17114718439) (lf 3244399)) (node (node (lf 61026184060967) (lf 8855337974269622157364) (lf 61026184060967) (lf 61026184060967)) (node (lf 12544308434414017740820) (lf 1044936279626416164) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 140204444672243) (lf 1144008871808360492))) (node (node (node (lf 4899282953) (lf 1080981565829988419) (lf 4899282953) (lf 4899282953)) (node (lf 135802102669491) (lf 9371864833728054919240) (lf 135802102669491) (lf 135802102669491)) (node (lf 8929278100447367282850) (lf 1044943977549987910) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3547567)) (node (node (lf 5704687637) (lf 783720897457799212) (lf 5704687637) (lf 5704687637)) (node (lf 1728707) (lf 140749837500424) (lf 1728707) (lf 1728707)) (lf 109412288176133265261412394) (lf 3293509)) (node (node (lf 1035923583015338118) (lf 819750793988456494) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1925323) (lf 738671708118220820) (lf 1925323) (lf 1925323)) (lf 13577312605488510795824) (lf 3424633)) (node (node (lf 131404458746023) (lf 1080962874132398132) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191327264458147414166) (lf 1153030367264423972) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9372063017957968363734) (lf 107214598045750))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 100062001127478) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8781505959783715618958) (lf 918834384642506806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136903762043081) (lf 1098968476817162276) (lf 136903762043081) (lf 136903762043081)) (lf 2039929)) (node (node (lf 1006739467) (lf 1144031966183538774) (lf 1006739467) (lf 1006739467)) (node (lf 135802102669479) (lf 1080973869248675912) (lf 135802102669479) (lf 135802102669479)) (node (lf 7047258149) (lf 17181638840) (lf 7047258149) (lf 7047258149)) (lf 3293449)) (node (node (lf 188435) (lf 783720899605282860) (lf 188435) (lf 188435)) (node (lf 97926090784102505085681668) (lf 118756383260680) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16040943787) (lf 3293511)) (node (node (lf 26940786663433) (lf 918829986595995694) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928820162629) (lf 101165002522644) (lf 59928820162629) (lf 59928820162629)) (lf 132507192107185) (lf 3416479))) (node (node (node (lf 1089541) (lf 13087014976) (lf 1089541) (lf 1089541)) (node (lf 16174686383) (lf 963870381587464246) (lf 16174686383) (lf 16174686383)) (node (lf 1728715) (lf 792724799251415078) (lf 1728715) (lf 1728715)) (lf 141303956283577)) (node (node (lf 11610988683) (lf 94563637493800) (lf 11610988683) (lf 11610988683)) (node (lf 499755) (lf 1144026463994642508) (lf 499755) (lf 499755)) (node (lf 1892455) (lf 17181638736) (lf 1892455) (lf 1892455)) (lf 3408159)) (node (node (lf 153933104447496) (lf 7896026213243641315372) (lf 153933104447496) (lf 153933104447496)) (node (lf 15503794375) (lf 738667310071709708) (lf 15503794375) (lf 15503794375)) (lf 16175177957) (lf 3359063)) (node (node (lf 11611234443) (lf 963865983540953134) (lf 11611234443) (lf 11611234443)) (node (lf 16040681615) (lf 140749837615126) (lf 16040681615) (lf 16040681615)) (lf 1108019665060905138) (lf 109962102112296))) (node (node (node (lf 11074183301) (lf 112161125466188) (lf 11074183301) (lf 11074183301)) (node (lf 11363464594523139899412) (lf 109957605818432) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1585320401457348688) (lf 1153051258119880742) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2089087)) (node (node (lf 1171595) (lf 112155286831144) (lf 1171595) (lf 1171595)) (node (lf 4362592311) (lf 1144050653250650208) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 3359023)) (node (node (lf 1351717) (lf 7896125292435443646508) (lf 1351717) (lf 1351717)) (node (lf 44535120437257) (lf 1153052355886694412) (lf 44535120437257) (lf 44535120437257)) (lf 16175194347) (lf 3309923)) (node (node (lf 130303739125925) (lf 7896026217641687826484) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716473473078755400) (lf 792723699739787300) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 69827109511271) (lf 94568939257900))) (node (node (node (lf 11208302727) (lf 117653516222531) (lf 11208302727) (lf 11208302727)) (node (lf 1098979476296204436) (lf 1117010363385823296) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1876163) (lf 1044953872617766960) (lf 1876163) (lf 1876163)) (lf 17249018097)) (node (node (lf 96766553849992) (lf 139646433132584) (lf 96766553849992) (lf 96766553849992)) (node (lf 175926223028284) (lf 828759097586614280) (lf 175926223028284) (lf 175926223028284)) (lf 136905372803303) (lf 3350935)) (node (node (lf 88858040197222780681601030) (lf 9372026947921477763116) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1044953874296258756) (lf 1153011674090078222) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 1974385) (lf 3408241)) (node (node (lf 61026049777679) (lf 8855355988668131672116) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104422856248672278) (lf 972885282657959972) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 140204444672183) (lf 95663954616366)))) (node (node (node (node (lf 1335429) (lf 112161125400640) (lf 1335429) (lf 1335429)) (node (lf 35737416622125) (lf 1080963973643763766) (lf 35737416622125) (lf 35737416622125)) (node (lf 136354006221000) (lf 1062968270321975332) (lf 136354006221000) (lf 136354006221000)) (lf 206716307144808)) (node (node (lf 13624270987) (lf 136350381572192) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651925158) (lf 9372062992111659581512) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6778560549) (lf 118760409792580) (lf 6778560549) (lf 6778560549)) (lf 3162383)) (node (node (lf 712727) (lf 810742495222071340) (lf 712727) (lf 712727)) (node (lf 112713432342661) (lf 9003056017858387312648) (lf 112713432342661) (lf 112713432342661)) (lf 62129722712109) (lf 3391821)) (node (node (lf 57727649128485) (lf 1080959575597252654) (lf 57727649128485) (lf 57727649128485)) (node (lf 100344827939109294114947140) (lf 7231862349700968775702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 141303419347177) (lf 3441023))) (node (node (node (lf 4630585349) (lf 136350381572160) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 1144014369366638646) (lf 3691421747) (lf 3691421747)) (node (lf 6241820749) (lf 9076590809066900946982) (lf 6241820749) (lf 6241820749)) (lf 141303956185305)) (node (node (lf 13758472325) (lf 95661806960680) (lf 13758472325) (lf 13758472325)) (node (lf 1007679) (lf 1144031961552699476) (lf 1007679) (lf 1007679)) (node (lf 7047274535) (lf 140753059381352) (lf 7047274535) (lf 7047274535)) (lf 3522847)) (node (node (lf 1220749) (lf 900814488306450476) (lf 1220749) (lf 1220749)) (node (lf 15503909063) (lf 1153012773467504652) (lf 15503909063) (lf 15503909063)) (lf 16175177901) (lf 3391835)) (node (node (lf 8633859947400709554314) (lf 1144009971320127534) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783528134) (lf 6494001601647080685604) (lf 130856783528134) (lf 130856783528134)) (lf 13724918087124272316468) (lf 117658683621416))) (node (node (node (lf 1006706695) (lf 963882476215304259) (lf 1006706695) (lf 1006706695)) (node (lf 101716973740181) (lf 963882476215304256) (lf 101716973740181) (lf 101716973740181)) (node (lf 193520556802128) (lf 118759605272624) (lf 193520556802128) (lf 193520556802128)) (lf 141304358953199)) (node (node (lf 11745222795) (lf 131948912050216) (lf 11745222795) (lf 11745222795)) (node (lf 4228309039) (lf 1152998479547695112) (lf 4228309039) (lf 4228309039)) (lf 15503777959) (lf 3375413)) (node (node (lf 88255274414894044026257412) (lf 9371864818334892130348) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12101424440460528091144) (lf 6125057700878335901710) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 132507192058031) (lf 3260777)) (node (node (lf 792728653582860428) (lf 98961684168756) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14430134419) (lf 9002803831672416895012) (lf 14430134419) (lf 14430134419)) (lf 66528440279095) (lf 94564442800163))) (node (node (node (lf 11208417415) (lf 136350381572180) (lf 11208417415) (lf 11208417415)) (node (lf 11437260579116744491030) (lf 139646433230912) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1892547) (lf 140751985311792) (lf 1892547) (lf 1892547)) (lf 3219847)) (node (node (lf 10134659219) (lf 131948912312360) (lf 10134659219) (lf 10134659219)) (node (lf 565315) (lf 8560081958509419560968) (lf 565315) (lf 565315)) (lf 9150666052579048063176) (lf 3473729)) (node (node (lf 88859811120685952352403462) (lf 7379508373079091216430) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874296242312) (lf 140747018469390) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 62129856913457) (lf 3228021)) (node (node (lf 97318524510351) (lf 98962489638964) (lf 97318524510351) (lf 97318524510351)) (node (lf 122610110881991) (lf 1153029267752779812) (lf 122610110881991) (lf 122610110881991)) (lf 140204310421719) (lf 98961684193332)))) (node (node (node (node (lf 1335431) (lf 13086916672) (lf 1335431) (lf 1335431)) (node (lf 62126769446959) (lf 900819987475267638) (lf 62126769446959) (lf 62126769446959)) (node (lf 761931) (lf 140751985213476) (lf 761931) (lf 761931)) (lf 136905775554745)) (node (node (lf 42334217674757) (lf 139651063988320) (lf 42334217674757) (lf 42334217674757)) (node (lf 9076653868811560468630) (lf 1117004865827668044) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241445) (lf 140751985475652) (lf 15638241445) (lf 15638241445)) (lf 3391763)) (node (node (lf 118209782145171) (lf 7896017206044386557996) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026930679425286276) (lf 6051171644292049518604) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 62129722466349) (lf 3211601)) (node (node (lf 10920940892388331929636) (lf 900815589428756526) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 100344827939109294114897932) (lf 8560027923010472411158) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 9445818464107210014896) (lf 94568939094056))) (node (node (node (lf 4630683653) (lf 139651063988288) (lf 4630683653) (lf 4630683653)) (node (lf 12282405043) (lf 1080963973644025910) (lf 12282405043) (lf 12282405043)) (node (lf 794719) (lf 140749837746214) (lf 794719) (lf 794719)) (lf 1040507)) (node (node (lf 11610988677) (lf 98962489376808) (lf 11610988677) (lf 11610988677)) (node (lf 1564851) (lf 1144046255204073556) (lf 1564851) (lf 1564851)) (lf 7986798663) (lf 3211559)) (node (node (lf 157236471513110) (lf 94564442964012) (lf 157236471513110) (lf 157236471513110)) (node (lf 1646665) (lf 118759604977676) (lf 1646665) (lf 1646665)) (lf 15906480301) (lf 3375457)) (node (node (lf 59926672416781) (lf 1080959575597514798) (lf 59926672416781) (lf 59926672416781)) (node (lf 130856783495310) (lf 747687703466000420) (lf 130856783495310) (lf 130856783495310)) (lf 16712114405) (lf 13087014952))) (node (node (node (lf 1543626759) (lf 112156629106755) (lf 1543626759) (lf 1543626759)) (node (lf 101716973625493) (lf 1144026463994478656) (lf 101716973625493) (lf 101716973625493)) (node (lf 827459) (lf 1098979475960266800) (lf 827459) (lf 827459)) (lf 1153061708850118878)) (node (node (lf 11879440525) (lf 109957605818408) (lf 11879440525) (lf 11879440525)) (node (lf 8523341871) (lf 738665111048454152) (lf 8523341871) (lf 8523341871)) (lf 62129453998121) (lf 3522869)) (node (node (lf 810742502000967812) (lf 1144008871808499756) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 110514274869385) (lf 7305649321597894688782) (lf 110514274869385) (lf 110514274869385)) (lf 17114718443) (lf 3309933)) (node (node (lf 1062946280693858444) (lf 1116991671687970868) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262509879364) (lf 891813892295540772) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 113038991888536552793096246) (lf 1080958479508570156))) (node (node (node (lf 1122313) (lf 117658683703382) (lf 1122313) (lf 1122313)) (node (lf 11437512784544503480342) (lf 918844280784126024) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1925283) (lf 118760410644548) (lf 1925283) (lf 1925283)) (lf 3326211)) (node (node (lf 1220629) (lf 1144050653250650152) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 891813890416492552) (lf 1614019) (lf 1614019)) (lf 1117024664621465800) (lf 3178821)) (node (node (lf 127005875298439) (lf 810743596881182766) (lf 127005875298439) (lf 127005875298439)) (node (lf 1679563) (lf 6493992585651732906004) (lf 1679563) (lf 1679563)) (lf 62129454063665) (lf 3277175)) (node (node (lf 131404458762415) (lf 963869282746941492) (lf 131404458762415) (lf 131404458762415)) (node (lf 135804250415255) (lf 8781541981979301953572) (lf 135804250415255) (lf 135804250415255)) (lf 140204310323383) (lf 1144013269854871604)))) (node (node (node (node (lf 1597579) (lf 117660831105088) (lf 1597579) (lf 1597579)) (node (lf 62126769446953) (lf 918834385984782390) (lf 62126769446953) (lf 62126769446953)) (node (lf 680011) (lf 1153049058962374692) (lf 680011) (lf 680011)) (lf 136905775456441)) (node (node (lf 1207006484530044932) (lf 810742494416699432) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 16644513974) (lf 9150548943038434689100) (lf 16644513974) (lf 16644513974)) (node (lf 16443547845) (lf 140750776565830) (lf 16443547845) (lf 16443547845)) (lf 3473689)) (node (node (lf 117659959222418) (lf 819749694476828716) (lf 117659959222418) (lf 117659959222418)) (node (lf 12027736542807803314182) (lf 6493992581253686394892) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 132507057873101) (lf 3424597)) (node (node (lf 3154485291) (lf 7896125293534955274286) (lf 3154485291) (lf 3154485291)) (node (lf 129756131049612) (lf 882806692101259286) (lf 129756131049612) (lf 129756131049612)) (lf 7986913395) (lf 100066497314856))) (node (node (node (lf 11074084997) (lf 109964249792584) (lf 11074084997) (lf 11074084997)) (node (lf 16308953267) (lf 9372062982216054931510) (lf 16308953267) (lf 16308953267)) (node (lf 1827031) (lf 1071975469710950438) (lf 1827031) (lf 1827031)) (lf 17181868268)) (node (node (lf 3154239499) (lf 963870381587218472) (lf 3154239499) (lf 3154239499)) (node (lf 4362575925) (lf 1144031961552781398) (lf 4362575925) (lf 4362575925)) (lf 16577798375) (lf 3326247)) (node (node (lf 1351843) (lf 900814489917128748) (lf 1351843) (lf 1351843)) (node (lf 57729796874311) (lf 140746884251660) (lf 57729796874311) (lf 57729796874311)) (lf 69826572574767) (lf 3490145)) (node (node (lf 90673421184014633310388236) (lf 9372062977818008420398) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 62128917192781) (lf 1153012775078117412) (lf 62128917192781) (lf 62128917192781)) (lf 1117027414004498612) (lf 139651063988264))) (node (node (node (lf 4764917767) (lf 1144026466477916236) (lf 4764917767) (lf 4764917767)) (node (lf 828761849185206420) (lf 136347495596096) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 106994141370981130044981282) (lf 8707746005082144538672) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1148553160883421374)) (node (node (lf 1155209) (lf 112156629106728) (lf 1155209) (lf 1155209)) (node (lf 17114325167) (lf 828753600028393480) (lf 17114325167) (lf 17114325167)) (lf 108807456308923179341512744) (lf 3473719)) (node (node (lf 8412526040113556504708) (lf 9371909854331165917228) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128107668906181) (lf 8707601871202370748430) (lf 128107668906181) (lf 128107668906181)) (lf 140203773452463) (lf 3285391)) (node (node (lf 61026184060943) (lf 9371846808334429126708) (lf 61026184060943) (lf 61026184060943)) (node (lf 12544308438262509764628) (lf 1098979475154960420) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 136905775538391) (lf 819750800632234030))) (node (node (node (lf 9740205152082650513412) (lf 1080981571400237142) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 105015777091751) (lf 963880277192114248) (lf 105015777091751) (lf 105015777091751)) (node (lf 1876069) (lf 14497022032) (lf 1876069) (lf 1876069)) (lf 3383707)) (node (node (lf 12147925139) (lf 7379481350381815316524) (lf 12147925139) (lf 12147925139)) (node (lf 1613893) (lf 972885280778911752) (lf 1613893) (lf 1613893)) (lf 16040960235) (lf 3162439)) (node (node (lf 1035927981061849222) (lf 819750796135940142) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1663115) (lf 972867689397911572) (lf 1663115) (lf 1663115)) (lf 13577312605488242360368) (lf 3449251)) (node (node (lf 7010555477762724118670) (lf 1116991671688233012) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 9076798002144061571222) (lf 118758262308900) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9372063017957968363702) (lf 100061195821110))))) (node (node (node (node (node (lf 1106053) (lf 107214598307894) (lf 1106053) (lf 1106053)) (node (lf 8781505959233624260750) (lf 100061195796534) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14564376776) (lf 1107975676206120996) (lf 14564376776) (lf 14564376776)) (lf 66528440393833)) (node (node (lf 9597722763) (lf 131948912312355) (lf 9597722763) (lf 9597722763)) (node (lf 135802102669463) (lf 1117002666804510792) (lf 135802102669463) (lf 135802102669463)) (node (lf 7315693637) (lf 140753059119208) (lf 7315693637) (lf 7315693637)) (lf 3326217)) (node (node (lf 5838659603) (lf 8855220876281263800364) (lf 5838659603) (lf 5838659603)) (node (lf 97926681079912863791333380) (lf 140746615816200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1071986469458493610) (lf 3342663)) (node (node (lf 57727649128487) (lf 95663149285422) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535388872717) (lf 1044936278552674324) (lf 44535388872717) (lf 44535388872717)) (lf 141303419363561) (lf 3359103))) (node (node (node (lf 872488965) (lf 131952334995520) (lf 872488965) (lf 872488965)) (node (lf 16174686381) (lf 100062001266742) (lf 16174686381) (lf 16174686381)) (node (lf 14899888330) (lf 972874287675736102) (lf 14899888330) (lf 14899888330)) (lf 136905641238745)) (node (node (lf 13758472331) (lf 963864884028997672) (lf 13758472331) (lf 13758472331)) (node (lf 1007677) (lf 9372026965513663807564) (lf 1007677) (lf 1007677)) (node (lf 7449944167) (lf 140753058463824) (lf 7449944167) (lf 7449944167)) (lf 3440927)) (node (node (lf 18790662164) (lf 819749696624312364) (lf 18790662164) (lf 18790662164)) (node (lf 13490512007) (lf 972867688861040652) (lf 13490512007) (lf 13490512007)) (lf 132507057823949) (lf 3424599)) (node (node (lf 15772000427) (lf 95663954755630) (lf 15772000427) (lf 15772000427)) (node (lf 14966907023) (lf 1044953870872936470) (lf 14966907023) (lf 14966907023)) (lf 2007157) (lf 109964249595944))) (node (node (node (lf 13221666949) (lf 112155823800387) (lf 13221666949) (lf 13221666949)) (node (lf 11363716799950764785700) (lf 1080973869248479296) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 193520556818524) (lf 1153052357631524902) (lf 193520556818524) (lf 193520556818524)) (lf 14093884496544902398014)) (node (node (lf 11745222791) (lf 5637668904) (lf 11745222791) (lf 11745222791)) (node (lf 4362592303) (lf 101166881923120) (lf 4362592303) (lf 4362592303)) (lf 16040911015) (lf 3408175)) (node (node (lf 29140078370853) (lf 918828888426643500) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259970569) (lf 6051198666989325418510) (lf 57729259970569) (lf 57729259970569)) (lf 132507192090799) (lf 3342691)) (node (node (lf 130304007577765) (lf 819754094670823476) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728595) (lf 972874287541518372) (lf 1728595) (lf 1728595)) (lf 69827109511255) (lf 94563637682220))) (node (node (node (lf 13355786375) (lf 6443139139) (lf 13355786375) (lf 13355786375)) (node (lf 1499191) (lf 1144031961552699456) (lf 1499191) (lf 1499191)) (node (lf 1876131) (lf 1062968271127281712) (lf 1876131) (lf 1876131)) (lf 141304291852528)) (node (node (lf 1204243) (lf 117654187327528) (lf 1204243) (lf 1204243)) (node (lf 1441187619047702576) (lf 7231916385199915925512) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 132506789404873) (lf 3375425)) (node (node (lf 88859811120685952419553314) (lf 9372062976718496792620) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 972888033719779464) (lf 972874286065123342) (lf 972888033719779464) (lf 972888033719779464)) (lf 62129856946281) (lf 3457393)) (node (node (lf 91277957943850287122169894) (lf 9150503893848021368884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104422856248573974) (lf 8560172045895129923620) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 136905775440087) (lf 107214061436974)))) (node (node (node (node (lf 1597573) (lf 112155286855744) (lf 1597573) (lf 1597573)) (node (lf 62125695688749) (lf 1116992771199598646) (lf 62125695688749) (lf 62125695688749)) (node (lf 16644776136) (lf 1071975469576732708) (lf 16644776136) (lf 16644776136)) (lf 141303956300021)) (node (node (lf 909820592747806859) (lf 136347495694403) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 9076653869361651925142) (lf 963882476215369804) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15906709733) (lf 140750642348100) (lf 15906709733) (lf 15906709733)) (lf 3211535)) (node (node (lf 5838659591) (lf 7379508371979579588652) (lf 5838659591) (lf 5838659591)) (node (lf 1026932878649893058) (lf 1153049057083326472) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 59930564993069) (lf 3457357)) (node (node (lf 57727112224777) (lf 1116988373153087534) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827885064449117683724) (lf 7305649325995941199894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 132507057856689) (lf 3473791))) (node (node (node (lf 1409392645) (lf 136347495456832) (lf 1409392645) (lf 1409392645)) (node (lf 7717953587) (lf 963870382258569270) (lf 7717953587) (lf 7717953587)) (node (lf 1826911) (lf 1153018272770555942) (lf 1826911) (lf 1826911)) (lf 141303956185273)) (node (node (lf 1417357) (lf 963865983540641832) (lf 1417357) (lf 1417357)) (node (lf 417835) (lf 131948912312404) (lf 417835) (lf 417835)) (node (lf 7986864231) (lf 140753462034542) (lf 7986864231) (lf 7986864231)) (lf 3195173)) (node (node (lf 1212556) (lf 918828887084367916) (lf 1212556) (lf 1212556)) (node (lf 14430036103) (lf 828759097855049740) (lf 14430036103) (lf 14430036103)) (lf 132507057627309) (lf 3440987)) (node (node (lf 1417261) (lf 963865984212058158) (lf 1417261) (lf 1417261)) (node (lf 122059348295822) (lf 828753601907441700) (lf 122059348295822) (lf 122059348295822)) (lf 16712114419) (lf 6442778659))) (node (node (node (lf 1543577607) (lf 963882483530252364) (lf 1543577607) (lf 1543577607)) (node (lf 134702591025331) (lf 112156629106752) (lf 134702591025331) (lf 134702591025331)) (node (lf 843877) (lf 1044936280431722544) (lf 843877) (lf 843877)) (lf 141304358953151)) (node (node (lf 11745222791) (lf 136347495432232) (lf 11745222791) (lf 11745222791)) (node (lf 516151) (lf 1152999579059339272) (lf 516151) (lf 516151)) (lf 1908841) (lf 3391797)) (node (node (lf 99517413499013) (lf 963864884029325356) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532530700077023240) (lf 6493992582353198022670) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 17114734831) (lf 3309929)) (node (node (lf 1062946280693907620) (lf 963869282075672628) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1089988771729391762) (lf 9076590807967389319204) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 66528440148023) (lf 94568939520044))) (node (node (node (lf 13355901063) (lf 136347495596099) (lf 13355901063) (lf 13355901063)) (node (lf 11437512784544503578662) (lf 1117024657037197376) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1892515) (lf 1153049059767681072) (lf 1892515) (lf 1892515)) (lf 3227907)) (node (node (lf 12013707411) (lf 136347495694376) (lf 12013707411) (lf 12013707411)) (node (lf 581699) (lf 8707655911099364409352) (lf 581699) (lf 581699)) (lf 1117024664621465828) (lf 3506497)) (node (node (lf 100617059360903) (lf 7527082325669036064814) (lf 100617059360903) (lf 100617059360903)) (node (lf 1663051) (lf 1044953870336065550) (lf 1663051) (lf 1663051)) (lf 62129856716849) (lf 3162487)) (node (node (lf 105015240155303) (lf 1080962874132299828) (lf 105015240155303) (lf 105015240155303)) (node (lf 122610110881943) (lf 891802891542118436) (lf 122610110881943) (lf 122610110881943)) (lf 140204310421687) (lf 98962489376803)))) (node (node (node (node (lf 1597575) (lf 117653516058659) (lf 1597575) (lf 1597575)) (node (lf 35737416605737) (lf 8855337975369133785142) (lf 35737416605737) (lf 35737416605737)) (node (lf 778323) (lf 8781695104366632828964) (lf 778323) (lf 778323)) (lf 141303956300009)) (node (node (lf 1206988890263601156) (lf 1144046255204073539) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 136901614297269) (lf 1144026463994544204) (lf 136901614297269) (lf 136901614297269)) (node (lf 16443613413) (lf 1153049061109858372) (lf 16443613413) (lf 16443613413)) (lf 3375385)) (node (node (lf 118209782145159) (lf 810742497369554988) (lf 118209782145159) (lf 118209782145159)) (node (lf 1026932878448541828) (lf 6051207673089068548108) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 59930162339885) (lf 3244369)) (node (node (lf 89464347790445215167578120) (lf 8855337970971087274030) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 130305886822541) (lf 8781388851895389683734) (lf 130305886822541) (lf 130305886822541)) (lf 1085498367919587504) (lf 107213926793256))) (node (node (node (lf 4630814725) (lf 109956800512067) (lf 4630814725) (lf 4630814725)) (node (lf 12148170899) (lf 1116992771199860790) (lf 12148170899) (lf 12148170899)) (node (lf 8523604055) (lf 1044926379995037734) (lf 8523604055) (lf 8523604055)) (lf 1007723)) (node (node (lf 13758472325) (lf 1080962874132037672) (lf 13758472325) (lf 13758472325)) (node (lf 1564843) (lf 1144050653250650196) (lf 1564843) (lf 1564843)) (lf 7986798631) (lf 3227943)) (node (node (lf 157236471513102) (lf 1116987273641459756) (lf 157236471513102) (lf 157236471513102)) (node (lf 44535120453701) (lf 140749837533196) (lf 44535120453701) (lf 44535120453701)) (lf 8855504637150434525356) (lf 3408225)) (node (node (lf 59926403915789) (lf 1116988373153349678) (lf 59926403915789) (lf 59926403915789)) (node (lf 1071978770662473870) (lf 972868789983297572) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16712114357) (lf 131948911853603))) (node (node (node (lf 2617368583) (lf 112163273048140) (lf 2617368583) (lf 2617368583)) (node (lf 134702591025317) (lf 117653516222528) (lf 134702591025317) (lf 134702591025317)) (node (lf 942183) (lf 1107986675215024176) (lf 942183) (lf 942183)) (lf 1153061708850118846)) (node (node (lf 1171593) (lf 1117002666804314152) (lf 1171593) (lf 1171593)) (node (lf 1040447) (lf 972867688592605192) (lf 1040447) (lf 1040447)) (lf 66527500509225) (lf 3359031)) (node (node (lf 1026919682631049378) (lf 963864884700430380) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 128107668906183) (lf 738668409583337486) (lf 128107668906183) (lf 128107668906183)) (lf 140203773485231) (lf 3162479)) (node (node (lf 1433647) (lf 1144013269854847028) (lf 1433647) (lf 1433647)) (node (lf 12544200348022960848916) (lf 101166076264484) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 113039213253971785714155574) (lf 1116987276527599660))) (node (node (node (lf 2751537157) (lf 117654187327555) (lf 2751537157) (lf 2751537157)) (node (lf 101717107957927) (lf 918844281589432392) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990851) (lf 1044942878038360132) (lf 1990851) (lf 1990851)) (lf 3449251)) (node (node (lf 5704425491) (lf 6641611587432091074604) (lf 5704425491) (lf 5704425491)) (node (lf 1630403) (lf 1044936277747367944) (lf 1630403) (lf 1630403)) (lf 1117024664621449416) (lf 3195205)) (node (node (lf 819750800901554310) (lf 8855247898978539700270) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15772262603) (lf 828752501322055700) (lf 15772262603) (lf 15772262603)) (lf 13577312605488510992464) (lf 3309943)) (node (node (lf 131403384971431) (lf 8855401024664405458996) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116066455) (lf 9002902910864219226148) (lf 135804116066455) (lf 135804116066455)) (lf 140204310192311) (lf 100066497396790)))) (node (node (node (node (lf 1335443) (lf 6442975267) (lf 1335443) (lf 1335443)) (node (lf 11216124835161333678120) (lf 8855355989767643299894) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 12765696389844770111562) (lf 1153051257985663012) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 136905775325369)) (node (node (lf 1155211) (lf 819749693805658152) (lf 1155211) (lf 1155211)) (node (lf 16644513972) (lf 9371909871923351961676) (lf 16644513972) (lf 16644513972)) (node (lf 16443547813) (lf 1044953874094161990) (lf 16443547813) (lf 16443547813)) (lf 3490073)) (node (node (lf 963870385950048390) (lf 7379517379178834346028) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98531217821732469624815622) (lf 828752500785184780) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132507057873069) (lf 3473749)) (node (node (lf 3020251147) (lf 918829987938271278) (lf 3020251147) (lf 3020251147)) (node (lf 129756131000460) (lf 101165136740374) (lf 129756131000460) (lf 129756131000460)) (lf 16577896691) (lf 10939269160))) (node (node (node (lf 13221568645) (lf 1117002671837872200) (lf 13221568645) (lf 13221568645)) (node (lf 8929043885775664726162) (lf 918844280247222336) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 17114587351) (lf 1098997067475222566) (lf 17114587351) (lf 17114587351)) (lf 2097396)) (node (node (lf 3154239495) (lf 100062001020968) (lf 3154239495) (lf 3154239495)) (node (lf 4362575917) (lf 9372026971011221946454) (lf 4362575917) (lf 4362575917)) (lf 15638257863) (lf 3457321)) (node (node (lf 1368227) (lf 8855337969871575646252) (lf 1368227) (lf 1368227)) (node (lf 44535120453641) (lf 1044953870201847820) (lf 44535120453641) (lf 44535120453641)) (lf 69826438324271) (lf 3514795)) (node (node (lf 90673421238059478307651596) (lf 7379517383576880857140) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192777) (lf 828759099465662500) (lf 62128917192777) (lf 62128917192777)) (lf 2023543) (lf 783720904101576748))) (node (node (node (lf 4765048839) (lf 1144026463994478659) (lf 4765048839) (lf 4765048839)) (node (lf 1098979476296319140) (lf 139646433132608) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1892581) (lf 1153029268558086192) (lf 1892581) (lf 1892581)) (lf 17249067257)) (node (node (lf 11879424137) (lf 117653516222504) (lf 11879424137) (lf 11879424137)) (node (lf 139650796011694) (lf 747672310303211528) (lf 139650796011694) (lf 139650796011694)) (lf 108807751456828358694338600) (lf 3359035)) (node (node (lf 1368103) (lf 1080958476085887020) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 8781388847497343172622) (lf 119310502109321) (lf 119310502109321)) (lf 16040911023) (lf 3309935)) (node (node (lf 25841409253391) (lf 918833285667848244) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 140749837729828) (lf 1761367) (lf 1761367)) (lf 136905775538359) (lf 95668450885678))) (node (node (node (lf 13490004103) (lf 1117010366271782998) (lf 13490004103) (lf 13490004103)) (node (lf 105015777091735) (lf 963880277863219272) (lf 105015777091735) (lf 105015777091735)) (node (lf 7315726437) (lf 17181376592) (lf 7315726437) (lf 7315726437)) (lf 3178761)) (node (node (lf 12147925125) (lf 7527055302971760164908) (lf 12147925125) (lf 12147925125)) (node (lf 46734412161093) (lf 8560172030501967134728) (lf 46734412161093) (lf 46734412161093)) (lf 15906726091) (lf 3211591)) (node (node (lf 26940786663461) (lf 8855256906177794457646) (lf 26940786663461) (lf 26940786663461)) (node (lf 1679437) (lf 828759098391920660) (lf 1679437) (lf 1679437)) (lf 13577312604388730732592) (lf 3539321)) (node (node (lf 8781505959783715651750) (lf 1144013269855109172) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9076770979996205891734) (lf 1044925280483409956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9372063017957968232630) (lf 963877534855512118))))) (node (node (node (node (node (lf 1138821) (lf 109955995140131) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 963870381587300406) (lf 1450033) (lf 1450033)) (node (lf 16644776150) (lf 140748494864420) (lf 16644776150) (lf 16644776150)) (lf 206716307161204)) (node (node (lf 11476770955) (lf 131948912312387) (lf 11476770955) (lf 11476770955)) (node (lf 135801968320663) (lf 1144024264971386952) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693605) (lf 140753461772398) (lf 7315693605) (lf 7315693605)) (lf 3195149)) (node (node (lf 188423) (lf 9371729710346070769708) (lf 188423) (lf 188423)) (node (lf 97926681115941660810297348) (lf 1044953869933412360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613) (lf 3457353)) (node (node (lf 57727112241161) (lf 963865983540789294) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162573) (lf 6125057705276382412822) (lf 59928820162573) (lf 59928820162573)) (lf 132507192074417) (lf 3383707))) (node (node (node (lf 1409359877) (lf 131948912074816) (lf 1409359877) (lf 1409359877)) (node (lf 131953275027628) (lf 1080963973643927606) (lf 131953275027628) (lf 131953275027628)) (node (lf 6510321749) (lf 8560081975002093977638) (lf 6510321749) (lf 6510321749)) (lf 136905641238713)) (node (node (lf 1155205) (lf 94564442800168) (lf 1155205) (lf 1155205)) (node (lf 516147) (lf 117654187327572) (lf 516147) (lf 516147)) (node (lf 7986815079) (lf 140753461166160) (lf 7986815079) (lf 7986815079)) (lf 3473695)) (node (node (lf 18790662152) (lf 8855256905078282829868) (lf 18790662152) (lf 18790662152)) (node (lf 127008023060679) (lf 8560027917512914272268) (lf 127008023060679) (lf 127008023060679)) (lf 132507057823917) (lf 3539287)) (node (node (lf 11745452171) (lf 1080959575597416494) (lf 11745452171) (lf 11745452171)) (node (lf 16040648847) (lf 140751985098774) (lf 16040648847) (lf 16040648847)) (lf 66528306159701) (lf 112161125400616))) (node (node (node (lf 13221798021) (lf 112163272949836) (lf 13221798021) (lf 13221798021)) (node (lf 11363716799950764785684) (lf 1144024264971190336) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1585320401457348688) (lf 882806693846089776) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14093884496544365527102)) (node (node (lf 1171591) (lf 117653516058664) (lf 1171591) (lf 1171591)) (node (lf 532543) (lf 140750642700356) (lf 532543) (lf 532543)) (lf 16577781959) (lf 3457327)) (node (node (lf 55528894341157) (lf 8855355984270085161004) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874249) (lf 828743704826249230) (lf 57729796874249) (lf 57729796874249)) (lf 140203907735783) (lf 3178857)) (node (node (lf 130304007577741) (lf 9371765743541136310324) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 8560081973902582349860) (lf 5839167571) (lf 5839167571)) (lf 69827109511223) (lf 963864889196724268))) (node (node (node (lf 11208351879) (lf 13087014996) (lf 11208351879) (lf 11208351879)) (node (lf 65424633258007) (lf 131948912312384) (lf 65424633258007) (lf 65424633258007)) (node (lf 1925351) (lf 1071975470382039088) (lf 1925351) (lf 1925351)) (lf 3162371)) (node (node (lf 1543675923) (lf 1080981565829988392) (lf 1543675923) (lf 1543675923)) (node (lf 175926223028272) (lf 792708306576998408) (lf 175926223028272) (lf 175926223028272)) (lf 132506789388489) (lf 3408193)) (node (node (lf 88859811084653856798556166) (lf 6715425586424339398702) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 9076590795872761413646) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 62129856946257) (lf 3482023)) (node (node (lf 91277957943850287122169870) (lf 9371864822732938641460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 119311441748167) (lf 8781532974780047196196) (lf 119311441748167) (lf 119311441748167)) (lf 136905775440055) (lf 1144021519413788718)))) (node (node (node (node (lf 1138823) (lf 10939433024) (lf 1138823) (lf 1138823)) (node (lf 35737416622121) (lf 1144014369366474806) (lf 35737416622121) (lf 35737416622121)) (node (lf 778333) (lf 1098997067341004836) (lf 778333) (lf 778333)) (lf 136905775554793)) (node (node (lf 1155085) (lf 136352529055840) (lf 1155085) (lf 1155085)) (node (lf 9076626847213796245654) (lf 112156629172300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16443580645) (lf 1044953873959944260) (lf 16443580645) (lf 16443580645)) (lf 3244303)) (node (node (lf 5838921751) (lf 7527082324569524437036) (lf 5838921751) (lf 5838921751)) (node (lf 918844288368394372) (lf 1153051256106614792) (lf 918844288368394372) (lf 918844288368394372)) (lf 62129722662989) (lf 3539277)) (node (node (lf 57727649128457) (lf 1144009971319963694) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344827939109294114947084) (lf 738672807629848598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 141303419347121) (lf 3506559))) (node (node (node (lf 2483134469) (lf 139648916504640) (lf 2483134469) (lf 2483134469)) (node (lf 3691405331) (lf 8855401025763917086774) (lf 3691405331) (lf 3691405331)) (node (lf 6510338135) (lf 118759605190694) (lf 6510338135) (lf 6510338135)) (lf 141303956054201)) (node (node (lf 1679501) (lf 95663954444328) (lf 1679501) (lf 1679501)) (node (lf 1007659) (lf 136347495694420) (lf 1007659) (lf 1007659)) (lf 7449927751) (lf 3227941)) (node (node (lf 157234323701774) (lf 94563637657644) (lf 157234323701774) (lf 157234323701774)) (node (lf 127008023044231) (lf 972874285930905612) (lf 127008023044231) (lf 127008023044231)) (lf 15906676941) (lf 3539291)) (node (node (lf 26941055082509) (lf 8855401021365870575662) (lf 26941055082509) (lf 26941055082509)) (node (lf 130855441318030) (lf 7231871364596804927524) (lf 130855441318030) (lf 130855441318030)) (lf 136905641320629) (lf 10939531304))) (node (node (node (lf 2617319431) (lf 112156629106723) (lf 2617319431) (lf 2617319431)) (node (lf 99517816152213) (lf 1080976068271767616) (lf 99517816152213) (lf 99517816152213)) (node (lf 876645) (lf 1062950678941237296) (lf 876645) (lf 876645)) (lf 141304358887615)) (node (node (lf 9597722761) (lf 139646432968744) (lf 9597722761) (lf 9597722761)) (node (lf 8523341879) (lf 6493992579054663139336) (lf 8523341879) (lf 8523341879)) (lf 66528037642313) (lf 3424565)) (node (node (lf 125906229502117) (lf 94564443127852) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502125765) (lf 828752500919402510) (lf 119310502125765) (lf 119310502125765)) (lf 140203907735727) (lf 3342697)) (node (node (lf 1062946280693907596) (lf 98962489475124) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 64327135158341) (lf 1153018272636338212) (lf 64327135158341) (lf 64327135158341)) (lf 69826975031351) (lf 94564442988588))) (node (node (node (lf 13356032135) (lf 139648916504660) (lf 13356032135) (lf 13356032135)) (node (lf 11437512784544503578646) (lf 1144046255204073536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1990891) (lf 9076870037741356564528) (lf 1990891) (lf 1990891)) (lf 3260675)) (node (node (lf 14161191059) (lf 139646433230888) (lf 14161191059) (lf 14161191059)) (node (lf 614467) (lf 1153018270757289992) (lf 614467) (lf 614467)) (lf 1080992019110461640) (lf 3522881)) (node (node (lf 127005875364007) (lf 810743596075876398) (lf 127005875364007) (lf 127005875364007)) (node (lf 7181279307) (lf 140751985033230) (lf 7181279307) (lf 7181279307)) (lf 62129722695729) (lf 3211639)) (node (node (lf 97318524477583) (lf 1116991671688134708) (lf 97318524477583) (lf 97318524477583)) (node (lf 135804250415303) (lf 972886382169604132) (lf 135804250415303) (lf 135804250415303)) (lf 135805995245751) (lf 98962489499700)))) (node (node (node (node (lf 1204363) (lf 117658683621440) (lf 1204363) (lf 1204363)) (node (lf 62125695672361) (lf 918834385179476022) (lf 62125695672361) (lf 62125695672361)) (node (lf 778315) (lf 9003056033251550101540) (lf 778315) (lf 778315)) (lf 141303956299993)) (node (node (lf 1207006482449645572) (lf 1144046259834699888) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12416630964) (lf 963882476886474828) (lf 12416630964) (lf 12416630964)) (node (lf 15906676933) (lf 1153052359644790852) (lf 15906676933) (lf 15906676933)) (lf 3408153)) (node (node (lf 100065692762246) (lf 8855247897879028072492) (lf 100065692762246) (lf 100065692762246)) (node (lf 1630279) (lf 828744804203675660) (lf 1630279) (lf 1630279)) (lf 110016382146554406048989228) (lf 3375445)) (node (node (lf 10920940892388331913224) (lf 9150485876150976970798) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 129756131049668) (lf 6494001593950499291158) (lf 129756131049668) (lf 129756131049668)) (lf 1153054011731837104) (lf 95668450738216))) (node (node (node (lf 9463472261) (lf 963880277192015907) (lf 9463472261) (lf 9463472261)) (node (lf 16308936883) (lf 1144014369366736950) (lf 16308936883) (lf 16308936883)) (node (lf 778327) (lf 140748629082150) (lf 778327) (lf 778327)) (lf 17248985325)) (node (node (lf 13758734477) (lf 100059853537320) (lf 13758734477) (lf 13758734477)) (node (lf 1466539) (lf 1080981565830070358) (lf 1466539) (lf 1466539)) (lf 6912794663) (lf 3260711)) (node (node (lf 303139) (lf 1144008871808335916) (lf 303139) (lf 303139)) (node (lf 57729259987013) (lf 972885281047347212) (lf 57729259987013) (lf 57729259987013)) (lf 1957999) (lf 3440993)) (node (node (lf 90671650296583557193433100) (lf 1144009971320225838) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 53331750395977) (lf 8560036937906308562980) (lf 53331750395977) (lf 53331750395977)) (lf 136905641205941) (lf 131952334995496))) (node (node (node (lf 4764852231) (lf 1117004868713644108) (lf 4764852231) (lf 4764852231)) (node (lf 134702591025301) (lf 6443139136) (lf 134702591025301) (lf 134702591025301)) (node (lf 876579) (lf 140749837828144) (lf 876579) (lf 876579)) (lf 1153061708849987774)) (node (node (lf 11879440521) (lf 112155823800360) (lf 11879440521) (lf 11879440521)) (node (lf 12819292335) (lf 1153011673687425032) (lf 12819292335) (lf 12819292335)) (lf 108807751488355205487820872) (lf 3408183)) (node (node (lf 1026915284114751620) (lf 8855401020266358947884) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119310502125705) (lf 972867688995258382) (lf 119310502125705) (lf 119310502125705)) (lf 16040943791) (lf 3211631)) (node (node (lf 26941189316623) (lf 900818887963639860) (lf 26941189316623) (lf 26941189316623)) (node (lf 12544308438262509879316) (lf 118759605174308) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 113039213249465437307715638) (lf 1144008874291871788))) (node (node (node (lf 4899020805) (lf 117660831187030) (lf 4899020805) (lf 4899020805)) (node (lf 101717107957911) (lf 8855355999663247949896) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990819) (lf 140750643200068) (lf 1990819) (lf 1990819)) (lf 3482023)) (node (node (lf 5704425477) (lf 6715398563727063498796) (lf 5704425477) (lf 5704425477)) (node (lf 1663171) (lf 1098979473275912200) (lf 1663171) (lf 1663171)) (lf 7449976939) (lf 3227973)) (node (node (lf 1035927981531652258) (lf 9371756733043346669614) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 13758980235) (lf 7305649324896429572116) (lf 13758980235) (lf 13758980235)) (lf 13577312605488510992432) (lf 3342711)) (node (node (lf 131403384971407) (lf 9371909858729212428340) (lf 131403384971407) (lf 131403384971407)) (node (lf 9076798002144061571270) (lf 9076689887159191650340) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 135805189939383) (lf 100060054945846)))) (node (node (node (node (lf 1597587) (lf 10939531328) (lf 1597587) (lf 1597587)) (node (lf 11879702701) (lf 9150503894947532996662) (lf 11879702701) (lf 11879702701)) (node (lf 1827027) (lf 1153052357497307172) (lf 1827027) (lf 1827027)) (lf 141303956283625)) (node (node (lf 11610988683) (lf 94562295316520) (lf 11610988683) (lf 11610988683)) (node (lf 516157) (lf 1080976068271931468) (lf 516157) (lf 516157)) (node (lf 15369543845) (lf 127557845188688) (lf 15369543845) (lf 15369543845)) (lf 3522841)) (node (node (lf 117659959222406) (lf 7527091331768779194412) (lf 117659959222406) (lf 117659959222406)) (node (lf 12027736550504384708614) (lf 7231862344203410636812) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15906726093) (lf 3490133)) (node (node (lf 7181033515) (lf 8855355985369596788782) (lf 7181033515) (lf 7181033515)) (node (lf 16040681671) (lf 118759605059606) (lf 16040681671) (lf 16040681671)) (lf 16443662547) (lf 4496818216))) (node (node (node (lf 11074117765) (lf 1144024264971190339) (lf 11074117765) (lf 11074117765)) (node (lf 1482805) (lf 109956800512064) (lf 1482805) (lf 1482805)) (node (lf 2089183) (lf 140751985229862) (lf 2089183) (lf 2089183)) (lf 2097388)) (node (node (lf 1215997189164187654) (lf 1080963973643681832) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 4094074925) (lf 1117024657037197408) (lf 4094074925) (lf 4094074925)) (lf 15638257831) (lf 3391789)) (node (node (lf 1400995) (lf 9371846803936382615596) (lf 1400995) (lf 1400995)) (node (lf 57729259986953) (lf 1062968268711362572) (lf 57729259986953) (lf 57729259986953)) (lf 69826438291503) (lf 3539297)) (node (node (lf 90673421238059478307602444) (lf 7527091336166825705524) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1513271052884082760) (lf 7231916400593078714404) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 69827109511283) (lf 810742501865848876))) (node (node (node (lf 9597689991) (lf 1144026468625399884) (lf 9597689991) (lf 9597689991)) (node (lf 1098979476296319124) (lf 117654187327552) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1925349) (lf 118759067615280) (lf 1925349) (lf 1925349)) (lf 17249067249)) (node (node (lf 1450125) (lf 6443139112) (lf 1450125) (lf 1450125)) (node (lf 1441187619047702576) (lf 972868788104249352) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 108807751488355205487591464) (lf 3391803)) (node (node (lf 30239724216359) (lf 1116987273641721900) (lf 30239724216359) (lf 30239724216359)) (node (lf 128106595131529) (lf 9002749776382260445198) (lf 128106595131529) (lf 128106595131529)) (lf 17114718383) (lf 3342703)) (node (node (lf 61026049810471) (lf 7896125296833490157620) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426780905495) (lf 7305793448880598712356) (lf 65426780905495) (lf 65426780905495)) (lf 140204444672231) (lf 95662008434734))) (node (node (node (lf 13490004101) (lf 1144031964036055126) (lf 13490004101) (lf 13490004101)) (node (lf 135802505339063) (lf 8855401035659521736776) (lf 135802505339063) (lf 135802505339063)) (node (lf 7852597349) (lf 127557845844072) (lf 7852597349) (lf 7852597349)) (lf 3211529)) (node (node (lf 98966046916740) (lf 783720898799976492) (lf 98966046916740) (lf 98966046916740)) (node (lf 55531042086981) (lf 1153029265873731592) (lf 55531042086981) (lf 55531042086981)) (lf 15906726059) (lf 3227975)) (node (node (lf 22542605918217) (lf 9371765740242601426990) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 972874286467776532) (lf 59928551710789) (lf 59928551710789)) (lf 132507192107241) (lf 3187075)) (node (node (lf 8781442908838841073806) (lf 9372026952319524274228) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076798002144061472918) (lf 1062939679261327396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 9150697582724241866934) (lf 100062001020963))))))
set_option maxRecDepth 524288 in
private def p23491 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xbb46b783df0e06175c39887749b53089c14e81c104660ae416c86649b03123425d84ed0b1a2f0c0c18bd517660a0c6d640019b7600026a7c77f0ed900060008bfa8eaf0a1414d40d3897a0d446d8400181a612f417a8bff06aa0cc427884f31ad60fc41f784650922300c5c78c0517c2166c02682eb000205e45d981831b6e2f0a000c56303aa154460084f7095a15043ab875f0f021b8c3a0869108b6000405f8d8081a736ec5f6805117fe2f546d48bb303062f0c6a7807505362fec5ff84b9180212dc09c82ed04ca34dc37e87030f021cc437a86b902d6078c5aa8dc517c20c141c480d3164537161ad84f30b2218fa6e1c2570b75353e5ff8da91766060c5e18bfb17fe36a45d9802b00a20bb406f8b231b8612445f08389060a353c3794dc389da36de2c88c069b530144176813d097e33f40bd8b8f050630146b786fd0f021bd45fd82ed005604845bc8db717c212446d44db7860a0e240958b229a4702fc04180df164523565fe88d51a4636dc5fd4dc1897a36e21d3cc01074e2d526dfc4fb0a6936f6141817a9b6f12f41aa8db70c622f526dbc48d1b6d36ee6958bd49b7312346da4db79b6613aa6d4c2f31b5136d62768db38b16301a46acbfd17fe348c46a8bfa9b6312442784d2b8c5a301a2eac1a90571174669586f488ab175422a85d091ab12f417a835506620fc41f78b8f180a01346d586850d061b8c398875f0d7223545d98139096a09a40b448d5897a0bd41aa833107de30146d88bd50c6223526d8c13d0c0605e427981d50ac6154460084f7095a1502691cbed17f6348c5fe4da9808a36a26d7c139096e05a26d1c4bf19f9347e68f8c009a4700ac6d18c050966348a6d1cda3176636bc1418bd49b5f12fc6d6c13d02f5368e028802b1b4601ea6d5c07b0057008c0158be105e612446d4c35b0625369e0eb81669b4b1c0c6c881669b471a1437187051a6d36860f881789b3f166c2e94d759aea1aea6cec12116f1366e30183f3081536661838d9799c61bf26cac3670819364e002801104ae03fa6c8c7310d71363e3178c069a8b35143794d8d827205a46bb816704ca30140ea8d898982192c6a0846f0ac111f66c4807a87db11f426e43e987da0fa42124d8b9a6a345c3a34d89804e2de40958d709b0f07640b34d858d0a360e37187051a69347e3258c0686330bb418c43ff85ea0d4c68f43fd87fa107c1ff4d8181922d526bfc59d093611e26bec40d0642101a6bdc49b1a4135e61798cc29aef09a46ae4d758dc61d3c26c4d7386660d3c26e848117c135c60148025164535be25983df063935b603080808523131c0328330851f0a3c15982909ad7123c31284f09ad3123c31384f09acf014c04180029abb04e46ae4d6580ca02026b1c6b51ac31dc43474d5f8012001408b4d5d895601640b446138b3a184c2ff4d5b996e04ca6acc43b06420fda670c06f19c1339621f854d0ca5047e16d8ce48237047c008811a9aaf178c67d4153827600fc0a94d55858e10cc2094d5386e60eb26a8c4a909b9353e3bf86fb1a6d35360cd81e684ff13ec2b0427984fe09e415c4d4b85ae0a226a4c0eb023132f60f386331979351e371874e9a8b1dfc37d8d34829304dc01781b50291180607580fe8bfb17f423486009a8709bc3c586d98ef61b626a0c4c10c9617ea69fc2f3093e0c5269ec13f0346008269dc64b0ac1348e0288d229a73004c23c4d37896e34d6176831a83e707cc32785609a6708cc15c4d31827a131423c4d2f998219f2696c4c500c605e2695c7810cfd34a626d81671a4f33043a346c98efe1b22692cd170e21348e176831b00f61bec3bf867c8e371dec38d4d2185e60d7468fc03d0625347617681390d621bec0b485cd06391de616282e08ceb19d43bc4d1b8422057c6134d1985d60c1268bc77f0df53456175848106820c12689c6d30d5d34460e082b88b3f167c212441388261112687c43d0bea195a686c2cd021204ca209c2e507271cec39e86ec871b0e3420983929a170f8c684c7250d49341e31e863f0b3a125423c4d05827600ec24e825502b10c3e022830e8cd7000c33586689a07111c3238d01996a1cca34cc77b0d3133fe16d865a99fb04f4140817a99f70b6432a4cf9827a12fc0bc44518ba6114426e4cf784760ae267ac233051533ce02280fe99e303ac08e47558efe1d52677c49f008e0c42356c7810d5933b607682b883db010c12c80fe83d307b40f482b899cf0dcc1cc46a199ce1a82675c537040119ee350867b0e66111a674c0eb022d339e3c3873299cb10fc2af86588da71dc434446798cf21b4a671c7810de93386265817a8e471e1c39146bf8f061afa392c6750e49337e37a87810e911e162688145178d1d963b2857889eb06840fe44f389e6117427a47658f0a1e1c3b046778cee1d9266ec293056e081266dc13f02820ae266cc1a1039d335e299864099ab13442bd4cc585863312669c24719a31b9c366c7830d99333e17b82f9084933361e383e2999708cc664c1a10571331e0798124998b08ac1374cc389360c4a660c77f0d6132fe17482e68ddf19e43774cbd8c8e1e34363c7670d8d1b0e3c386c299771b9465cc7870d4132de3c786a98e7a1aa265ac7870f0932ce17282e98f0a1e1c37242e785d20a7c173444b88660b1c09944498896103c2244cb185860b9a657c3790755) (ReplayFast.packedGroup 6 0x240138307180a330c26e8d7308f612041898be099870bd400085c10c0a301c6018d9d17c20d3c6614d9d80020bac240830508b6136c2848d038c6e2ffa183c06d19e22de400084c71a06184c1a78c0317c211fc1e882eb060d36165ea81eb000233f45d984ab1ba230146bb86bb0dc61d3c6da8d5189ba35cc23f8c030c52102267ecbd503d636045e183ed827a01bc2658ce103df05e413a81e883d72b4c0008bed05da12a402881ef07ba0c7438186fb0e621dfc3a6867d03d635442408be107da36a20f5cad317da01445ea800109520bb40f783dd063a1bec3bf867d0e061cc43a686b90c0607ac1f98c051b8a300c6de8bb3027205a4132829904ae19366d38b7883d7180c5698bed00a22f5400084a905da07bc1ee831d0e061cc43a68b8f03d630146e28c03053a095c6ce41eb971e180c5698bed00a22f5400084a905da07bc1ee831d0e061cc43a686b91b022f0c67e8bb3027205a4132812116f20a6412b824b180611fc26d8c070ac636343328c010c9a36942b28cdb05722d545ff84ff03d533f66c08bc3027a0a0c264817b02ee019c0f883ae83df2fb46da81ef176633f456980511b0a1c0c398874d1b9e36a26c2cd8515a5373e0008d5109022f841f6c04107d933f66e78bec83df2f546e98b8f1b022f0c09e806b850201ac67e8175098a07bc1d74dd39ba230145f68bd515a6014417680011ade1c0c398874d1b8a300c314840686370c6c6a84da58272114c0f18da49ba32f5430e84069b6b180c20343ed85e600042548d5107da11ec6da8bfe9b9f2b4c02886850dc637363828001095234d2228c74f0eee11426e5c44f09b5362e09e8d8a9b93032c0104d8197f636046c78bd49b0f132c2618bb3180204e46c34dab809e36ac09e8bb29b8f00043028c0304ae0a726c0cbfb1afa36026d5c04f009a2ecc5c78d8b850233826c0cbfb15a600040c78bed067e36045ea861d0c5230146018d8b1b8936065698bed00a2000419f84a905da063c6d58bb317aa101c1ee831d0e061cc435c8d811b5d371623f86051aa1362e0288001067e12a46c5431b8e8e1dfc37d831a9b572f546d58b8f1b7b0a0414d4dab80022fb425482ed15a60cfc028840707ba0c7437d877f0cfa063c0908dab16f136ee2648dbc9b5704ac6d4cd7100f5369e013807a9b37366c6024d478d0a351c26d4d2b8abe33fa5fec56f09b500065fe8bd51a5600026d1cda317f500060008bfa874b0e9421240018002368e199840c9a070bd403683f506610ece2188d02875f0ebc21083b29b232f8401e80808eb302fc345c77f0d151b763b887588baf2de40908b8e843b04e410e4277807202020b1c1d702ce1ad43b8868f017e020c6d14069887e333a024c0c902f100ae3c386dd056100065fe800100562f54695806916aa0194569806f176601245fd835502c636445e1416386aa04e425e818303ae36ac34187310d72175c0b184b5096209946028c0107de17f42ff854d08c213aa015c00117fa2fb45ea802b1a56038413b8bfa9b47036c591427780c62ecc02f8b551786075c02484b702720d8413b8d8102d5357e6908be080572ff45ea8d2b00551d4e06f81d080572fec5fe800117aa00ac14d8115080d175e09c81831b4d00ae5698b8f17f600ac2eb807117da2ecc0248753030603645e1475380f612dc17686850d061b8c39887050d720c740878dae8df316742fc45d795a62fec0358b8f17aa2fb4024863102422de46c9829b180618c41328283180a166c2eb8643180e19942c586408d13123427d857f0a69034e2268d34800300045698bfd1abe36ec0694517827a338227bcd63017d0e9e2f4828e81a712f41ac8bd51ad2034c27984f118062f842b1847b091a0bac5ff8081004600e401b8b7916460f441c483070df21bdc39887710ea61a241d381b31b310e9e28b809909ee020c1d34d5f97fa36ec6af4d9981c22f0a6afcbed00022b4c5fe8bd51b8a36645c78da31766020425b805d0272357c07080d504ca2f0c5aa81d71b5136666cc8dc586c22fea6ccc05b05da02040058023007a00e401b8be116f22c8c07380e101aa2f0c5aa8dc5176612fc0bd84f11ad20a0c23d8c03180a0f446cc8d6e9b8b12dc02e813905da075c6b386730ce21b8c39887050d720c74088816a9b830bcc1894277896e017417682770d7536e669a8db7817e1b266b086fe87ef108c21083f68d6303545aa421d82ce087436486b09b6b0e5418a4db384960ae26d8c373076136466db84f29b0b014469b4d119b221c0a257c43b0849114e2578d3480032ff40008dbb08a634445d98bfb03062f0c6c2858d09e60d6c5f08489180618dc6034da982d6360e6c186ba83d707ac0e08089035536165ff848517c237145fd4d8184ca0a6a688c47b097e13b42788d1117c212146d98bfe9a230d6c5fd44539b76114a23ec5d908f1114e2298dc108f923562d082b888fb2fb4028847d089a3612229cbff090a2f840698bed17fe12145f08453089a2fec028802b06b601ec34282778dc61c1418e83dd081100065fe88d51b7600042468277097a36d213bc0011b022fb46dc8467097e2ecc5fd818317862f5414d858d09e60d6c5f0802b02723014259805105da12341328da903aa0b5c0b586b30d761e0437186f50e0a0c146b7837d171e14d413b8d109b5336a460345d78966)) (q (ReplayFast.packedGroup 6 0x5a621f8d2a82cb0b64687416385e633ba028c05700ba2d2a024c2b7056a0a2a000c05100022fb40f480570d61000602880490002180c5fd835702d1000602480011b162f5206bc68b0de50006028800106ae2fea000cbb300021bd400084ab02720bd4028804900c22fec34783f10662058c08d84c301ae09946008165178505a61f8840a82cb07642b58d7502c9058e028804900c20bd419884c3180200042558b5501c201545e181850ad635d46c34059895604e40f7816880932f54028805900c604f45c7800108a230142538bfb009207a412582f5099633841ab817904ca09d413b8081066207540648bc316f2008c01e803707ba2d540fc80e717c22c8c04182eb017e1a3434887810dc619a43af87771ace115c22c85410ba6300426a85510f690126028805900c604f45c7805b00a62fb45aa84cb009101665c78051176603845e183ed16aa00040c2805100b212ac09c816285071d243a387810efe19a43b6800308b2174a125cb8f00a207a45ea824b0c060d5c206424b80a207a41258c050d1e000414186f5094e07bc6bb428380a200040f4824b180a129c1ab8065176604f426581790102075401b80c916462d5404180bf0d221b8c3a784dc84970d5c17a83ef052107a6028800117da0c4c0f4824b06660cdc5fd8be11af6300c3028d9a84972fec0288d9906261a3c0008bed0952092c6028605180e300c1418bb3030a34743bf87470e32340a141c1e906262f543018dbc84971a3c5ea81e90626180c0008bed0952014422883f3050a2ecc2fe81850506347a0f4c3130c0600045f684a905da01445c7831b16f2039c5ea8bfb03d20cdc26a8be11af6300c3028c05180e11445d9813901aa036c5aa8b23005a359c070867117861cc435c861c83d301446cc8b8f06362de45fd868f17aa039c189800117da12a4176805104962ecc0f4845103f21bf43818c050f021cc430286690eba300c6bd8be1006605ec60080d501b62d545918d6703b6115c2a0431b8d6e0c4c3018da3171e0c6c5d9824b0d1e2fea125cbed00020614189860309520bb46e686e30d7636bc087831d0e061cc43a6824b180d0c6e1898bd50c0601442288dc718090c4e5fd8bd51b1e0144070874b00022f0c0c2805117da0c6c19b8be1007a0bcc199868f09520bb420483dd0626125c5ff856f09b21d1c3bf86fb063d0c6e0288d990d1e1d2c0008bed09520bb40c2831a8eeb0b5c665474b80022fb40288bb300c61d2c19983371b2105ee031813d02f51d2e5d9800117da12a45ea81e90e061cc43a68bfb09bb2ecc028807300021a3c26e84d7180e18bc0fc81910d7a1d9c375873908920b9c53441f980a2018c09e80010ad630040bdcd2d098a07d40fc817a83d301442288c0500022fb425482ed063a35bc1ee81e9171d18760008d5d04ca1872228c06308a1092e00084a9030a0a0c26d8c010ac6092c6c647418dc61aea38cc18517f91bd60c286b784ea2f0a359c0eb004202bc1bb839a84eb0384028417b82f609d415c468f80a2000423d84811abd1876028813902ce07646008d4108c234822ebc37307350fb606a8050850704e40ec856b1a510a0627d8cae849700042548d8283df349c26e406d8c42101a035c423080101465698bd500d601446d58bec80d72b4c000806d17aa36045e1818717660fb40358bfa80eb075405f406b95a600040368bd500d62de45f684a905da0cfc03a83dd063a1c0c3988775030e2ecc1418c0503de092c6c98c030b36174c1328c070c5e0a6a125c06b16f22b4c0008d8117862fb425482ed067e01d41ee831d0dfe1dc434787030e621dd406c8b5504960754691424b95a600040368bd5030e2ecc1418c0503de04f40bc817508d2117413285d30b36301c601862f1b8507be5ea86031b8d01ae569800100da061c5d9813d17aa36045e185d700d62e3a03ac07500022b4c036818717662f540f4c281023501d65fd800115a601b40c38bb303de019c5aa800500222e3c2eb8b7917da0cfc25482ed17aa36045e18d93180611fc03a8283180a35bc30286fd0e061e0439886870e9a135c07f8563049604ac0f48227164606b4041809485070a0c30e829a83df0004569806d030e2ecc6c08bc317aa07bc262868581b20eba0f7c13d03de05ea2ebc12115a5114609e8dba80db2b4c000806d068a2f841798bfb067e2fb41998d811786175c022831308f6119422e849709362ffc601840507ba0fbc1f88c05171e129c22886050b36174c3b9875b0d6e1d2c6ae84d9176615940378da11801175e5ea8ad3000201b45fd833f17da0ccc2eb83f1180e1a0e317840a8baf175c569464d87a60c1e39a83058f061c62036c06d17f507ae077842480db36045e18ad3000207ac03683dd07de0fc46028b8f009a0c1422883070dc61a1406f8da888a30994134851717650c160008ad300da07ac1f78c0507e22e3c5ea8d811786180c3028c0718060fb45d98d770d661e0437a812116f210341a7863702562f845ff8b231ae20bac240838906090c1e253845080db07ac5698bd51b562f540f58ad3000236145c783071b6a374460284a70c9a01b40008cf104ca0a045d9813902d21aec371874f1aa10c1e0f58d85171e01b45ea82f515a6000433f86850d0633f43c086e30e622ecc3a086f50e9e1ae409c84ab02d20994678811d16f2) (q (ReplayFast.packedGroup 6 0x20c0188bc706320c2637b86d3012d0c0e349816a84d312e4246857f09d9019634783be804701941ab802280cb2fbc1a98be280b70b6415c40518c5e101a011c35d17bd0026000800904d20144031869100ca2d245a9805b0102008c01e803700722d445898b45070a0c0c5ac84bf0c3635ac5a78b5f08a212241e88b610612365c338430380b61cf2032c001001209a402880630d2201940408023007a00dc25f817903aa102c01c80e10986186c6b586e3060618c427984f1091a15442cb430380a607540008bd1163a1c0c5ba8bdb01060f4405f80d70605186e25f8be317ae11446b48b7b1822303c1ef83d114f5130e0298bdf16422ddc5e980830d3e35a405f8bf50d1a0f442448ce30611102e5c68b8b162a015c041838501cf1c7c05f406580a2018c34882690012000403280530102008c01e80370072039c070831d0986186c3418c1b095215cc69a8d170e8e102c301862909ae11fc2408be88c372f8c60484a91a6a1bf467183191649130e5ec8b1d0e7a2f4218ecbc7177e1cf458d40e780a62fc45ef8b2116ee0bac18c808301ce1bcc189810b106d0c6601886e080cb018c3488081007a00dc3554051863203845a680650e5e2d4c0048b4904d2000406d8b1309860144132831c89870df41c2861b16a10c6603282690012000407084c30d6e2e1c5d586b901b62c64041805705da040c085883706321bf437f866b1ac2115c01880bf175e084437d861a8d6f130c02b800105da0024134806501c21cbc09c84b7050a1bf437f870508ae1d0435b80db0212040c1d7816b0972075c05d8b1b0cd600c45df84910c3613bc1be8563077d1ade14286ff1ac2015c5c481d7017e020c35ac0db1629130e032872f176203845e081d700122e34029800104d22f4c06d8b2101061a7c05f868b0e220efc2b18bf90c5a13ca204c0db16410c76085810914210196134800900ca2d245a58b5901c22d340c286b880cb09a4004800100ca038406d86b100a61ae43868743063a2edc58c8bab0952020c2b98d350dfe358422b80bf077e042c104837d0e160e1c53f8939007a2ee429381ee863b0bb4029813909c20a1437e87010e0a0424081810b08b21d040b581d701762f1c58d866b063a008c5df8d791796130c30184091789130e5408bcf0c32367c5e6406584d2002400080650986092c2518081004600f401b803901c21ad435c87430e8a1a0c2cc87150de21ada38ac053178e2eac5df8b1b16e604e417580830dc2039c38a4745978a1b26604818517691ad65c98b870d6a06145c446b98216234235bc10b14fd1ad65c98b87172a01540f1856902ce1ad466086dd0e8e372c2a04269880a09a218ac315017d1a7e1be838517be186e01e849103dd138625584b717e10c7e0eb86b884d3000418f826916ad0c7e270803d00c60202134c00109c200245eb87450d6e2e44248805301c2036c5e28b250106186c1348bb5182212dc0eb83df017e1b2418f42698922186c0298bb103ae1d2c5fb82690d3d186e25d861b09e11d2e25184b509e2186c5fb474589c200f46b246b1970e01545c68b9317120614358474397b22eb40c28bbc862b358418a431d806212a43708d9706391cf601886e109523512355cb1517262e345c584a900ae00c46a286e08d1f115c37b44e18d5601943478be30682302226fc4e1089a137a39dc69d077d1cc624b85d68e5f0194347472d86ee0232395c2d719b901460288b4b00ba0a1425b86ff0e0a115c3a083bf042205aa394c3851a311c7e3468d6119c61bfc069c0d31a311c662b98569169a07c45ae471586261bca386cbf1176206145e040099ada002403081188e172c641c28bae8e0f337c26d470397a20e1458e46fb86fa0efa37ac05503ae12ac0b344db8902136a261c4c30495136630284d8878312a42b98d351a4a0f02378c5730ada305202ec2851a220172371c62b08151b861c28d14805b00b433546df883e108c1d646d585ae0a2a367c4911b811af62c482268d77027401046b1850a12dc0eb86b08d7302fc6b181668d6f2fbc19d8c088d631c143a0816683e307c426281788d572fbc19a8be28d3f13dc0b5469d978215cc5f8469384ca046a348c4cb04951a3e25e824a8d0f011c69f467385e635fa338c2ed1add07ce2c481f2829704dc0a5430385d60c0a184c2eb061105ae09c816a863b0bb418e41678272059a324c6330c9119163198644863f0bb418f46478c66191a337c6f10d5519b6378869e8cd31cf439d46678e7a1c7a30ec73d0d390c3e371830e86231cc418845fd8ece1c322b7c7670e0d13e63b386bc89bb1dec36743318f060cc218dc783063503a63c180e8890f1e0c385441d8f0e10721e6c7870799116e3c386d488b31d6c3b944578ee21c52229c7810d0d0c4e3bf8312883b1d4427c43f38e8a116a1f8c74308b50fbe397841c87db1cb420e43cd8e521072198c72b08390ac637082b086371b7c15840e98d2603a2001c66f00050c5633680028627199c00143118ce2000a187c67300050c3602b845280bb01746d74291827a34b20a4c48702910a1602e8d3684ef0bcc18741ab827e06aa0bcc13d02f105de09e817682b704ec0ad4159827605620aac13b02a9055e09d815682eb04f40ba427585e60c52125c2f5066108f60a0823c83f30be41e641ef85e60c420f4c2f30619) (ReplayFast.packedGroup 6 0x56a101c55f03ff080c15a81fe8e7719842f08ce48e5f17840b4472984121c7e0cd81bc8e33153c38a43ef8dde0fba38ac2db0cb10ba6174864481e30f2c0784713865a354a28bc517075d1c4629d870d85aa10e4323470b89a2182a33cc6790c151c1e627863718a51c1615f8703828a0922046c37b0119114e24a84530a691c0610b87848dff02e467546fd8932055237dc5e30cad091615682448def127424c864089bb137412444b3886212ca360c19b041a06f226ec4dd0d811bce35f86cd0de51bd607983d48de706f415682468de316d431e46e3892a36fa33cc6790ef91b861bd80c301191b761098c568d9f05742de828e8d7305b46a5452786220fc228ec5270a3a11e2338c4350ce11ade1648644813f02a404f46b58342087c064855f05b60802358c53b0c8d027e04f80208d5710841cd469f892e370234ec5bd02020a3a25bc439096d09b60ae826c8d271b643524691898a05da346ccb50c8d1a2e0bf8c268d071bbc3be46718b8a191230dc21103c916862d486068b3f0cac23c406780ce00822b9c52b0c7d15c633484408adb14b405881ce8a831d9432344e1996e04d226fc59f0b75135e283838a899719d43c544c38b9e191225bc2cf0967171c32244a98cea182a252c1010b7a0a3224fc3590e5d124e69985ba88af102415c445388de16ea228c03f02ad08f62d0823c889f05e43ba8dac889b126c13a441f8dce0b8a205c1ab0571102628181aa87d7100c2dd43bf88de117c2dd43a5804a012c03d43a18086096404c4395804a01ea1aec025094a15a41aacd4700f50d4e1f583e708490cc60228d78863b0e841d243198916346206ec4b1004a0372181c48b0e510a461ba8504850b12f4277417b84660a32073c0410d9d0396258804f01bb078c03d8d2f02cd034e25e863106aa13c205fc4cb02f1026624e815880eb08cc16b828c80db124c0ab4063893e056202ec49f02ad014621d8db0805b1c1c18c40238b5a11e2004c02316ae008c004835d16a20d845ac8001005a0ccc03180db16260e1418c86f708ae1c641df4023805a008c03180db097e05e40ea800906be0d84199800100a2015c5f18b2501060e1401880e680a3008c00484cd0131008e01680090666008c18b805700da114406d805118322c9c25980831a6a1bfc6b080bf03aa0a441d740518002008c02b8009066612a469a8d170e8e1bfc36e8d6100da00b406d80d306ba01d402e831d00a212a4227848101ca05ec5f3407581b6038403a40d380ae0ccc2548d350dfe358406d80e1178a2c940418303017e30340ea829080eb15cc06e8b1b0522020c03a406d80020174004833300460a141ae835317ca015c03680d301b62c9a069c031070a034a06bc44506621cd2069c3bf0e261c446718d1701a501b6000805d00120ccc016806300460a141ae8353178e2f9402b86f1098a306c06d8179164e07540418031070a02fc06b8d19091201b460b435380ae12a469a86ff08ae0d4c1df80db0e050d4e2b98bbc861b0e5413a4285850a3022181c057061a076c6db42858046002402b802d00c60ccc2548d350dfe358414284c501b605e40ea80bf01062c72142c317075d03762b98569179101760118317005a018c0f883ae804700b4004833300020a141ab80230132036c5908319070a1bdc22b873b00c607c406e8bf3164215a402e428597de0024000802d050a018c06d84cb1b1605e40ea802301322c945c880830632014c3ac86f2850b2f4c016851700c6132c0bc82d703aa00241a982f501c204f4199800100fe036c1428be5178e2c9c018838506060e7c0fa808d00420c2611c82b88607305437883bf0e261c4467187551a32113c2268540850b00241998001050a15cc5e8870308122c72142cbbf1636020c18c8031070a0c22134c1a908f105ae10082b7034e00840788139883e108c1d840e583b61502043c503010e06aa04cc09917e20d845f7409986ae0d64604405d86320e14032402d805a2d2c000800901c203945a98b4d066604e402e8b5906be2d4414286ff08ae0efc1c2809880bb0ccc09c8185050a017468b82650e8e137c5a78603053504e62b985710ada2d645ad8b6316ba09a43168b4e81cb2d34199835906a62d645a884ab030a15cc26d874919c60c6404cc0db162500b607080090666000404c8057005a2eac5da836106ba2edc5d784a90ae6120469a8d170e8e01466da84d6805b026402b800906660a143828741096e00b40eb816b0212026402b800906660a143828741096e00b40eb86ff1ac202fc04183030d6900b604c80e100120ccc0168b8900a20d7c5df80db050a1bf409c805705da2c6c0418031020619aa028c0090666026414287050e8212dc02b831701c201440eb816b06060424358405181c22ef45e28051179d00b614286fd0272015c176806101b62c6c0418d4902322dcc072802c813303840048333000202645d58bb106b20d4c5db80db175e15cc3858b1908130efc34783188133000400480e10816114c1af8bdf17820ccc20481d700aa0262229cbc106662fc4386869d09c21bd4660874709b6008a205c33306b20d4c06d80550816114c25581850ae61bd418f8cc101061d1c26d8b1e88a7075c02a8be5164e02660418031070a02fc346868b19c6114c3888d1901320efc2268217063d102e5df8b1b070a)))) (q (q (ReplayFast.packedGroup 6 0x119c2ff415181fa054413144c98e2a195421e84c90bfd1e463c886469a63069c0464d2f827e04f40fe4409819a10222dbc6770aed138638682d5087213822d7c92512c212dc4af455d846616dc2d78b528aaf155c2ae8478881307fc3af816d0041099e16784390c8a099c0994089811210223c5c5b50f1534b61e584249a570af41724b5782ba2d5a694c6a50d320492693c13b028209722cfc3b1075e0de42cf485190a2215401040e9845e03a2692cd2308a2096a5f0c43905aa32e465a8be08df70b6437d4d2384b6127412f4d218b7a100268fcd7d1905347653f8ce68a370dcc1d885430a35346665c81309a2f097415c8143033206e25c8c25d09322e4268ac2fd07a6344620d838a9a1f2e1c15c4d0b8a521902681c6710f1e1aa458d4cfd996a1912664c10119910c661c1831899e301cc0914ce3899e15f265bc06f075d0f8e2e683c702220f8a045c08b06f2102a28dc3b10a9211e428d849b072d2f1e0808124897312e465b4bab8b9a2c7e1e38aeb886e2c7a567c55319c51a2e5678bc70d162baa567cacf030e06345d54cef83a6096409641c984b207240964ceb84ae04b256ccaef185a05fc5e74acf959e060456c4659887e196432b85530bd9338e2ac875a831f063c0c18c3099c30c8c1d74cdd8792176c2d78b928a0b141423c42058abe0812665c2d50872356c3864cc984660a22649c2fd1925330e2068c6a99830bf4645406180c2045a65bc4bb0cb532561908c5388760eaa586cb0d15c1309e29b83ae97eb14dc5fa467b887e2a0433d8658983310dc16a84c30222356a60bc2d30ce1093e12782b8982b16f43244c0f8e1a1e3c3548c048ab70b6c2ad4435886a1ac2606c10904dd2ffe21d82d90bea2ffa603c2d91799301621c8d0c816f02dc2eb4c038dbe0fe2586cad703022c32600c5f50cb52ffe2a6865a97fb16d45fdc6630c792e360ae81fe95a714ac3318ad28ab7156c2aa8b8c8e3f14b40e943c18e3e0af435f83c097f30c8c1b24bf78c821d6c0d4850497eb16f432d4bf386420d925f8cccf1a0d2fbe2de8168979b15345e64bed8cbe047a5f4c43f1b612f9e294863e86a30d441d7479196b61e425f2c321075d2f8e17e838c97c31914252813297bf05045c74bdb82de13d237fc70d0dfe1a3a0d2c1a505712f5e0a785b704b92f5629b8bb1817201422f1c5e317612f4e05b812c979b10fc32c40cd819a372211ac23519911d2e07e874a979703ec07e8020979332ec0974bc38b4a181a5e0cb6116352efe16380bf16352ee665d8134976f0adc12781ca9697100c5a54bb3821e04925d8c43f0cad2ebe0878ba2972b042c5164b93846e168a5c8c25d04be010c0ab47cd8f9a1f4423c461d824a1874376450586f214125c7c23500412e366648cdb046e11e25c5c03f04c117b62f985ec970f0dd41bb81aa84d3336c13482b896f70b14161897a96f308dc15c4b77822204ba230c46108ba17fa41bc2f7106d2dce05f8d0c96c332ec16f4b5f811206aa5aec55b08f117b62f6847896b71bbc1714b59822210dc099403b80ba055c01d836a96af14dc0f24b55864a0eba5a9c47916a205bc1454b518bba179c23c4b4f8a86152423c4b4d88760ec25a5c32107f915162a2854b08f10ece31983b28683109c1eb402d868200b206ec05501b91d3624d874c8d630b4c358473186e61cc25a4c42f199904c621b81308c6b08942b64303805e0c0a20ec6350839191621c864489870b3c2614a81887e2a0218cc035063108f6128823c9423126c508405d808e01725a2c6410a5e147c21283c908f12c9e16a8cb9196a10e432281330b7a04041fd424588520eec22341b7848a06da322c2d50c89130e21a84c285d310d416485c505d20b9a3a6c74d03d12c8e21884448e631cc41cc4b218212112a58fcd0b02652c6e21b810b02652c661098778962b1114589cd010c891506164853b04261502569c5b50c75019e0fe8201010a019a540c5590bbe194a53fc0450d3d29ee299863e8cf7154c23c447d8cf604d2153c2db0a9e1952139c5df08f909c613982a704e108f6076823c9423011413a4681802a34e2186c49700820c32240c4811a3100fe01f86808f6b123431687b492731d6c12f4681893207240ab42858b1a12341424097812e1b4c34048d182fe01ea347c4390269120e3478d18817f32ec171406f80de02fa1e0c6e705bd0d761a38483031a0d7219dc33b078112de21c84b7196e343218fc055063d20de17a83aa8f6b162c276478b8cba18f23c3c55103f91e161b084f08f0703540fd47818b5a168a0adc04302b51dfe02b8db88ef713ec698414d829a072a3bbc4330545149616382e28263042c098451b8a36149423c47738cc618fa3b8c6630c7a18fc2d6875c8edb1b6437445018a0210923b3c13f027a07ea3b2c40d07f9056e12c815a8ebf069c100475d8a46146423c475b8b6216e423c44b3886212cc68084448b4f17042d386068eb310bc2188a648eab11a422e85ba89670b3c25947518d4211223a7c12d06620e72193c4e5064e0d8a3a6c49b066237043a5c0b502591086211842107f50a8e09a81bf8d4211120ddc1bf054606ea3a4ccb519720b5438681350a6e02e41da406b887601ac1da474786860d045864745991a2bfc1a38c948e83031c19683ae8e7b0f1c1eb471f857a082c38f415b893a) (q (ReplayFast.packedGroup 6 0x165428c8529005a038c09680b901922d7c12980fd1b662ed416082dd04f6096c63388d70eed096e6be8d94813b0b3c4bc402d805a089404e85810a92150c64e80ad01c60e8c1d48c5e813b00b411280ad013a162c0c7ccef0c81027601682250b2a14ac016c65f005a14dc2c085850aa215242a185890c8236fc04e83a30752317c09e8cdb031e0b043dc87a902c7109c01d409d81c60274057812b0b7216c43408d2504b62f7c0c787a10f321e5421988d7041612c201fc2d5007710c43468444805b00fc11185910b1e158c06c80df075e175c03786630c8235f42dc803b02c604b412c8bd9005912c66e4844489231bbc17340e7919a231c68188ce807f039c24880ab007d124617a86371a4e124406380c301a209da248cae901c500fe0738663007e165432084bd091e16c424880d1063a04b40778a1103f22fcc278449181ce19042ca848f05ea12f42828d2501c5075e1648c2e81cf0ebc06180c7007e197c068812d01fa198c073858b0c6e2ed41b48adf106e10ec4cc883d1082340c41c40e78156198c1d780c70186034409680e70b2a19042478a1106ca13c2073c46b08da2f2a045c1d718e6309201fc08b007e030c06386630b1614a431b8d27081a101c343843b0961022e01f80c9017216543158d7d01ce1034203864109ca139c21d8c950b6220dc657850508f2022c160877706a310a42138842807f0ebc01f862b1af900fe071859506a2188401f43519afa0eba12dc13d0d2205e41198015127100ee17a832300760dac2828a1104b502ae1b98529072e175c0558595092203441a88dc086b72b9c0bf8c2281cf0dcc29483970bae16541ad80e68d0f165431b8d2704be098c11b86871a8a0d9c17a875c86b70dcc2ca835b072d31e61638b1a95e710ec1fc46a18d42111a574c637007d14160a0850484972d341254505856e08dc28248d78852109c46b40e595d230945e2817f01c90cde578833715e52c1e63a833918f112860a784a09333266457d8cdf160d15c62b8878e96272c4c223468d8d1a1cca6e5c4491b930e4c1734add82fa062456e4c9d8276372262fc42505f236f210ec2c90765063e0c78c5e83b3076410e49999332323c19c8c9c9b9304fc0e64cdf866e2c024ccc33f068a322226dc429084e2922240c429084e266213bcbcb025907a626d8cdf0901058e0b181e904ee126c13144b1999e2f2a10ec4b10439371e3778d2a9b8b32ec6954dc38cce1bb2423c429084e211a6dfc00b001a36f63ad8640962b10c458a4dbb8f5630643cd418f831e36ec0c28ada9b77063c57a4bb58a4614a413a4adf97be097c12e813b17952b565da8adf02fa2b525dac18903062ed26dcc2d1037d0ace15982609a3310cc3bb82a305a211144c38d190e6536de05580209b6b0b444c146a18d4204ca0dfc433037e04ca5dcc2c7177132062f6865a80b708cc02d4bd997b232040c0818d15b53206568818717592f665ec8c3102fe2bd2633cc67190206040c68ade99032b540c38bb498cf3024583817f1871317e6108ae3030e313261dccb91a192e3e66d8b8f057103965b28c5f16fe319c5748c25004e03920ebc1db03ae30ea639c1e318cd317e62f8ae906863162617c2bd05c52cbe59781b517892cce21982c708f900b66178c81166631ec63f8c73096200b26d7c0bf026936b61688776854710cc16382a29b5719a422446ff996a32e40d0821f05ae1bfa0eec2d103b9338e1dc8ce299670b2465986709b4f0b1421c8da69b532a040114da784320aec367ccb30d61192621c8cb9196a1b0c099864903ca04043674da58d2627ca6d1c2d1163516de2db878c8dc718f4371863e8dfb125429a41538d7e06e202ec05d0dfa054c1ce4da1821634a458d41dd9972116c015812f03ba09aa5cac1091729361e1668d8688af005c11c845696b30b0c5ac4d9f8a6218ee2d9863a82230b3408844cb899618226cec12d0742072a662c2d71989366e475814512b9366665c8b1a9b2f0a6462b4d938576091a6c8c0430395363e15d82e49b1b03e439e4d8b980a171c6c3c6a50db230326c2c19b057e0c6a606c22b1819360e20c8d0c9a070b546814d81800e005c07f4d678172359a6b9cd7313f9090635f831b048206e26bfc5ad0c7935ee16c843f1af2154c32d4d79887e11e42f685590cb533f62e38cfc9aef03cc1214d4185aa35026bac23b05151e4616487909ae727ec25b89c48b9f0aec6b8410f821e173a146c2390519356e6ad86e49ae30b241714d6f8dca32d43384d6d85860b2451b4d6b821604926b4c4371575359e08085bd0a6e1caa6b2c5071ac716943204c0185b23002011c63f0c7a147c29780229ac316a41234d5f8a52175a6a1c3c707a9178e2ce87550bf507de16c85e2811307dc044426d8b7a09b22e7c2cf0b9e350c2614d5d80e604a26adccb90d1d331665c8cb517c20adc37f4b59998a1db63b682de8dff0b5437f4693859a2d62031c04700c50446088843704de1a4c0994d51801e06aa67eccfd0dc92d7615e81b88aab15545ae4b8b82562e2a6a5c2bd037935265c88640807f04ac01f82629a4b04ac6924d4788720b54099468f85aa1a3a6a2c4e506460d9a6a0c2e31976301269fc3730abe0ec269cc1a7014b02943964d37811e34d2601c43b180534d6079812c8e2b14dc05c81fe8a2f145c0ff45ff88de) (ReplayFast.packedGroup 6 0x11c423582f9075210ec216856105e614dc00d836508e2118c00f8015001a199430b86210c5e190429a8119043e02b409680e301e601cc07f80750ffa048c34a8cb90ff10d961ef863d0c22211c1b243df88d611d42fc83650852217c42c8d0310990d9617a84450e6632e465a870d112e217c1b283bb19350d9644b883310be220c22583bb07be32a217cc46b08e2158417b82f509050bce00d8ae90a6e0bd417b82f300d20be444b884110660d8c26687bb04360b9c37586770aee15ec28383970776217a17cc01b08662ba417a82f90e1a0b543c786a90cd204cc0808af306ca2c6c41c436585ea0b5400d843305f204cc0808af306ca20a463c887a86cb0bcc17a8365003610cc122886705ee0bcc06d839890cf006c21882f505f20b54099810115e6215658d884c8ffb042408587fc8ff3343442a82c70ff121566868b1b0ff90dfe1bf80d683ef19740fb48518bfa1ce2004c1450011208e08581be8fe3085469547e58cbe301a3d2c0f90f491f4617a82f7087e23b23d9c733089118963a88d0c87870464147418f89a615f208ec63d0b1e190202bc52b0ee500ce294877280370f0c019818f0c7e18f429585a50fa2006c3f882bf1046015c10382230f661f940a282c50492334416f4057831e18f401982f510a204b406880db10aa0474314862517062df45c08b4700ae2e1242ac823058e006c3f88ccf176a223a428c01b15a920ee0a282151779006e411818f00360f0c31f852b0fa21f3615e852480370f0c5fe800d003e006c00a840510a2063c433842b111e18f42d2803305ea0bcc37386e9060a1a6433a83db02520bf4039883b06ce12be266860a831f333c1e186630cbe208c4478893031e12bc372418f999e21541e188230cbe224c164847108d6118c23a82e705c6081c15e87cd015a14ac0c744af859232d433884ae90ab0f0c411865f11260b24331888f176a1fc2402c079025113d609486990dd20b8a19bc337160e2bd2270cc79021634a2227c0ff0259107e366841e880b0bdc17984048787208c66783c308e211ac231847505760af43f887cd087e224c22784af887621da227c3c3053e222460c8b1b100a1aa43ba878f086a1f92202c0af07310f0e4118ccf08762efc43b43358a6e02e427040338066133407982f505ee0bcc17c812d01b60d9c41d8335095e1012019c03301e6036c096433f815e04b2019c0330f65047617a82f30239098e1648b8a80670bd41798033023b2ba41b2883a806700cc08e840d05ea0bcc1b3403384c6047419f846308d613b441183c3006611ac00a82f30b1616442c287a110aa2b9410a820f0fa21f9422782db09e92b965738ae507062bb21e1c0f3023a223c231846b09da0cfc4118893059200cc2c58641025a1694056860b0fa21df410a8dc68067208c235846309da158c278833305e62be457f8b05053600cc1e18b0f0b1a2bbc10a820f0fa21dd43f2433f824203cc667812d085a02b441182c70fa204cc10a8dc484c71fc407c886682af02b4096411d81e6118c00f8015001a0bcc57e86250c620cfc09080791076100c43380f90fe2098c12f815704662f4c056811d10aa2c5c5cd838517390cfe318862505e62bdc19f8af095fb0bcc5d08afd15ea18a419f8b0a9743007c00a812100f220ec201886701f21fc45d4811917412ea600f80150c5e0a5408e8ba8867f0f444334337866e0cfc1a28c70976b10ec21f887711262e2e15d8d6f1ae12dde11585cd02212d7e59182c909792d6e1648b14964b04042254b13857a2efa581c5890dc92c060c5817d18712bee15a81ca95d30cd41998015001a02020d7c1af167d2b5600f800d01fd0cf618383d4867310f4212433585ea0bcc19c8afb16020cd4581433985ea0bcc19c833d0686322219cc2f505e6322c19c8c988d4310cc16686a093331cd422449398bfa0e2a476c54d0755234622e84670a6923361868a110259135626a88ed157e134c54244d589aa23ac26788d289ab134426a8a82890b18b4276448381920eb21e1c383090a120c1e141b183622c92421c2c7057608ac16f81dd0dc920f62138b22906f14ec1d947a985ae32023d2c1091a5234323d0c0af073900a601488d08f3300d40a54571886215c435b47959b3627e23b3c433088e34043224749828a2ef2379c43116251a4608482cd037d043e115810e8d1b356c1734655843234aa273cb23097b2d6c39f43e38b6a19021d1c57906a319dc39c42cf8cba36a2148c2e31b561bb213dc2db0ca9095628f8290849b0aec171424b885e1112073c24b075d02ae1698b14805b00b4055858f01cb190406f8cea8157198c016865f049a162c2c28641091e095c12a80ab025a029c0688275075e35f41d784bd05ea190424784f1064a0c84219827b03fe039456a80e711ae3464163844501161ccc6cc88ac84f704f45fb8cf8849b197c01682cf0a6e15442a485430b0236fc32082570b720954126812d015a02bc04382750572096c16082dd04f60e8c1a88c6700761ee21d1c5810c8216e42a185491b7e00b412b812d015e09d41b585b104aa2d3c1d18c670f490b3e01685950a5618dc27382ce867710dc1f1405780ae0cea343c2cd16ed1a060658d3082d71d9c0b540679a5e019a0dbc2bf036d162621c87488a0b0afc37944e78b2a0a6c1198b8a87470bd44cc42cf8cbe))) (q (ReplayFast.packedGroup 6 0x23744938d1c91730b1c21380b7114610cc59b85290c6e238432a86e5197232d409a8d0d163602e445c88dd02ca238c386853700a12cde05785d6963f14a43d0440985ae10222aec2950ab90f0610583c095b7081c56d4aef859a2bba58bc2bb177d1c7e112871e95ab197c56a4a2785b6289a3ccc48b0f311926169864884830afc12044099a5e1022264c2db0991157616b855c8b3f10ec2cf43c1858a0f02585c2bb16b12bf61668d8a90370b6440d4af3859a303232cc2d90cb12bb666286e48fab197c5f3456d834215b225ec4bd08891c7e058871e86a30d4412247bf8f7e04fc09d82070bf11f1e16d82b88f7f081c3e187930436083c3e983350f791846579852483fb04f409f81fc866b1f0c3c382c70fae04f409f86110faa2bb416b81fd83fa0cd40fd46118c221f1c21c813d02821efc6a080bf0f8204042f48afc8f7f2ff43df4611977e340c3df8bfd0fa9076e34781db0e190be63088652831704f417c818b185a0604636418b82fa062c620448588da11942424adb827a04ec1d4817d03122b6a1e1c21307852c1e1158d9295ff14ac64e4651827e04ec328480190021a4c43943a586420e923edc13d1866321c5b48ba303c604243ed4afd85ae0a4a404c4cf15c91ac63fa82cb0fb9194629981d0838f04fc09d875308e611b40f980d9075e141c10f82c1040e038432882d910121ac40e386648d631edc3cb87b9078710e465f86b0838f081c10f847308da07cc06c83af01c21944232813d002600740e387b509de185419083c295ef14ec66541c7838e04f4005801d02762f64574c295089d20263ee879d104a20bc21c853b0d621e343c786770d5215dc269880906422ba2328c46d08ca04f416e865107620dcc32e84ed15fa1f743ce88250fea207c4058af710552bf6236846509da04f409d829b05ce2f64372879b0f5e32e45904af78776057c2688c348b6f16dc3864af5840e0b92579c6e5197232d438a4af188663432577c10917551c5634787150e192bb63e084b70fad2ba658d88168f7f0aec15e87be95cf042409246838c0e1a0c173478785b604f409f878695cb0b8c341860895c7002c00e844e95af2b5c0c18bba85f304f409d82f890b72b8c0bf8c2090af14cc64e46d5827a050436a42c385860b143ed48498cca18fa174c84910ae202c174885a95bf2ee41734add8bea05a256ac5190c7d2b3e2f68cfa947317c443b4a278a9e196a3bdc2010ef607ea493c43b0642354a05fc0bf026522fe20d83d484ab06a412a4883910625f450588bf041e28cc51388ed88660e4e17383930615220e45f8a330866282c16380c9144e109c185873f0dde0b9c10a89270d6a28e401d85371105225e17e842b07b5224e2158d14911f300c1d781010a6e332a3bcc20b0ef12226217830a87af16a41eb471b8be217ac23c40b78a6602da2f0c73d0e362c6a17ac5e10b5a0d0c43b40cb860e0f5a00dc1a10036087c0fd8cd905ea072a051c1a10146032c0464883840e145a43dc2fd071521de21e86528dfb18fc31e88550df9219e163885f9a5204ca42cc32107591f9e0858b1e8e371c6c35243438ab2154c23c404f8686013a0e1c1c305710e9636f8d58812f020c04b83a488cf119c14a823308d211743f348559afe367c31f852108f12136260863f09f61362423c1a103990c2e2138444816b0c2c05a839890830f1c21783e08f5310fc1bc85530761126e020830d04ea126c320400d801a1ea241cc00d15bd20de0068dbc84ef003413b4833801a2e3a414c00d17950b3e00682ce903700346bc4813801a35ea011c00d0045102600684088abb00342ae4557801a155a2aac00d0aa91ff60068ace8a37003428d459f801a167a3fcc00d169d19ee006867a8cb3003432c40cd801a03322adc00d0ab509a600682688bdb00342f64067801a019a139c00d04e51dee006877a8a3b003428e47e7801a2d4a3e8c00d1689151600685448ee300345a8475d801a1dc23adc00d0eb91aee006875a813f003404f416b801a05aa359c00d0d6517460068d3c89b300346834479801a11e2010c00d004111fe21e85e10ca50e5611181fe8607129c23f84d8809f0c0c2e883948053013c01445279b0a1b9a202c0db03950e26195806a837705140dd40a1801a02846db4365801a029c35d42f5801a12643bd4137826e0bd459c8383166d0bd61c38389191504de6508b3f070a3242034c137091600d4293401b8342087c100400d80d2006c00688131066109c21884450e6632e466782d5163610ec40d400d8036333c202800d058e06fc0858364801b006c59187331972003417a83af01721a3a3ddc2a31aaa076c01d4405880a211a3a8c2d50ea22c6a3a3c4310d611d0e16988368c432d9c61581e318dd17e605681ca89070424350447585aa2c6a0c6cb0d02fe063462042f78e860bdc0c5817d186111c606481fe88d7134c10b857c88c713a42cc43df81920eba1adc00115ba0d6a006c00d00350ea65d68bbd03062b4217bcc2103023132006c00d0862101429b82f505ee1c3416a878f0d5204d405c83ad087600ec2148854874702e43bb43658876220a006c00d0fa220cc00687d1080a217c21484330aa21f9c3dd820f09610be65e78c1b030a2eea179c2c70ca90036034800c8247084466a401f87461122006c405001900563a38744801b) (q (ReplayFast.packedGroup 6 0x18b40da81ef01ba04f400a81490d1601cc08b82bd05c21ba434c812883df04f400a8470829305243df41b5802a04fc09d8537036a07bc0f985f90fae303c3e041b58a6e05f403280d305361864316862f002a04f40058013027605243458081036a0af416382e10dca32e465a81ef03e603241d288010866191c0c441f380ca0d4414b41ef8026002c0be8065052e11cc236813f003215843278832836b052408bc0650fea05f4069829b0c5a005409e8013003a04ec08b810917122e5c0c08b98829306d4069406582fa034c00a813d02760bdc0a4858500ca1efc0dac2e5042e20920a4c149031a019600a813d01a604ec17b817d00ca18ac6254149802a04f406981ff01aa0e72032c1ef002a04f4069813b05ee13340be846d08ca004c00e84ed09e206d42c585850f0e1b5469788470582045c19a839d00ca08541ac836107fa05220f7c015027a034c09d82f702fa11b423284770c2a13b42c281b50f0e34bc16b85fa836b0634032c0d3002a0e7409e813b05ee11b423284f106be0ccc0be84ed0b0a162c5de8c4f189231440328c46831b0b94161418b81a6005409e8d1a82fb05f4069801508da11940f781b501a600540c582e5031a315a0dac1b501a6036c0be801508da11940c584ed0c7a16d457141ef89da062a0dac17d104a034c00a813d027606d43e1821715b106d60be80d3002a04f409d8857036a0d6a0bec383002a2bfc0f787c301a605f4104820503e60d720bec01502fa31aa1facbbf10f905f61c1817d002a034c0c5846d08ca1e121c1c01502fa034c0058013010213a40c54189857a034c10a8bc110fd05f600a80d3027a04ec56c80d3027a0e0c0be818915c10e0e069813d02762b5a1aec0d3027a04ec5ee817d186507be0f782e585ca034a1a8c00b027e004c00c82db10650b9610a87be8587034c3ee82090f7d0816069801508da11943df818b042a082427687870fb907ce41787dd002a0a6c16b81fc83df034c00a818b18ae07bc3188c6a83df034c09e801502762b640c5846d08ca13c41b08c6a838f0b4c65e4149905e20ac1c188168117005409e808b16c9047e417882b0b8a205a06ec2c30d61034e3ce8015027a037406987b9023e1efc10586110f2d034e08f80150f7e082c06987970f0e1eda08fc7af114610cc06e82c70825037600a813f02760af42fc879281a708643df404f9a1a32ec658402988521a8200ac0e1038e034c027846d08ca002c08f802903de13bc3d18745002a32941a28b048053034c0e380df009e1edc08f81f30f4e03640708207027a0ccc3d783bb186e2cec5b58b050052037433f86ad029215e4219835083e71e9c232800b02760004594838504ea2faa08fc11f01be013c3288226823f034c0e38207043e047c3c9879d0f720af416482e50dca32e41fa41c7838e0d74027846d08ca11dc0a0822704d2034c06482050f72071c239846d03e60b5c0288dba87eb336c16b87af16421e6a1aec0b10ca1071e02781c706ba089c064820486bb013c06981c719b61e7411387930f720af416b8d410f35071e0e3813f02761d4a0e3c47308ca14d40e38cda81a7038406941b5904a207c1dd880a81a7036402780d306ba121409e813b036a1634332435d81be11b4232813d0016004c00e813b00322f64276861f1072113a0dac20519b6071c113418d8c4e18f20bfcc3317ba05fc57c40d381c2013c2368465027a04ec0c684ed036a034c5ee41b5836a11b40278465027604f40c684ed02fe034c61941b588da013c232813b027a06342768af901a718c41ae404f81be0fd40da804f044a088c1ff80e101a61ef443787e087ff038443043f5809e03642328373015e175c1cc858310c20ffc1d740d3836a013c06c822308ca04f409d80e110c2063434e8587075e235c1fa817f06ba034c61941b581c2164409d804f027a2f642c78663036916363178c6687eb04f409d8b63177621ac0f187e086bb04f409d8267987e304c0bf8b08809f013c1ae86e504ce197c3dc435d8f3a08943c982bd04461e5c1628af484cf088c3cb82250f26066c3ce82c50c660af40158cb51972013c2c7813d04ce1e6c1d48773036b039414e404f8f3a088c3cb82c5044a1e4c06c8207027a04ec07080df1a561b9465c8cb511c2013c1fa87b90d1e02f40f18ae1177630dc59581b506ba310c2c68c4087eb0ebc5e68ce505b21e6c34987ab0e760fd414d87da809f2384232813d001604ec6228c1f194e2d0c5b88b110e1a015402787b9192e18e413a48e18a6e153438687b891af04f409d8c45183e05fc588486f827a04ec435886f02fe310c0da8b2a90df2b2c0da8b0e90d7000459483871839218609e813b0b1e16340c6c18d161a2eec0c38c1a840b04f409f82db0409216e65881091791016602a8058901f0b6466d469d827a04ec5868ae1159a161c0f18b108c7315345f443a9996a32e421c83a90265159e407886110d632cc43744cb820234821d4c69d0c890e7609e813b07522b6c42d43838b8a132c3384319987a18dc61f431580a6020c18a40f1847203c2032c3830632159c0324309844233620fdc48f091a18e2031c0630739006e16b81a103f605b400d8309013d006e16b81a119ee006a45cc0b90202300a451c8d7084e0b1c21980af067e02dc45188b90c82342c47086550dca32e409a8b1b0172) (ReplayFast.packedGroup 6 0xa9424280d6854b07d41778431054a03cc178833d05d602bc164843b016e0dcc2eb8d5f19ce1f1453f886906422c0c32a4331808a0cc434f8640867b03cc218833d05d6211219ec42908d90bc615280f303ea0bbc21882eb10210a960fa82ef0c660a94178833f10190a9619f81f505de10c41fa82a4864f03440c542f18852035a175c2eb05e2109c19e830a85df07d4176887510420b5421c82ef0a4a0b9c12682bd0fde1f3c056812d01e6219c08488030eea1f8c10787b085df0b5421c863305e20bbc3728cb9196a0f34347864717aa119218ec10108010c361868640855f0c7420041f585da0c9c0fa887511222084163888d05d60abc20783d301e6219423284050fde219c0848101023e200a202c2bb0b52101417143d3825a02bc23242af90420abc443845107a5119e2fa84a518010f4e17582f107a603cc23343d3867e214c43282eb05e20bbc1e983d50b4a03cc320812d0a0e023c1c880ad0e1e0f643e744518e421bbc17982e70f9e084c22842af904210f417582f10faa0d5c32f871908ca1f3c31e88650fc6169410583d309221c820fac32703ea20b44368433084e0a920fac497055e103c213887110220fd43ea8869067e03cc1638867020204243fd811f0fd6093437286ed197219a409a844901720ef44938834823f10f460082d90bea016c119817b0526095c26281f519ae2e1c08f449b8a8e28e2157c497093620c415787e90866111439a830505d60fb440844a5873e1002157c43d0866035c3488445055e0aac3fb8733037e05942fa82d900b608cc60086c30202197c1498537104e05740fa87df0c361e7a24dc4330549125e176881908660a94242c42710c511e62668608864f0bb419344518d6a1f8a06bc2f105de10cc06b4327864e114432e885d10e2224421982eb05e2109c1858735060a0f54079833e88a30c9c31f86f108a2224442e87f310e2109c53d85290fb2225415f8831112208646aa44518c7a169419382eb05e2114423b887510c6212c21383d314f61f5439087c907b221e223bc63d08ee18fa228c63d0c7e12541728818864f0c9c228865d112222541dd887108520bac17882ef08f20e2c28386410b4a0f4c183844888f3121c4cc4451864e0df431f863d0a0e1694466846508f211dc43a843308a111e61be846505d60bc4177889110e222541e983bb12721c7223bc49505c90c9e1be82eb05e20bbc3b98bfb01a6198c283827508ca169423b83d30e3a17f41c5832710ea11cc448447790c611cc4384327876e0c9c5408880864f11cc41f8403064d11ce2a3847e88db10c4152446787aa2192232c3f510ca10ac42943f5884e10a442242a585e20bbc22283f50e660a941e6445185d60bc41778ac701ad0fd617882ef097a0aac06b42ed85da0fd44084275893604b40228a1104ea125c32044378c5218bc31e425f852a097a1ffc15f04e10fb607c83fe85db0bc417783f5086e042c17687270e4a19bc09982ab07da109c4104383860a0e0a202cdc307050ffe2d4838287fb360409643f5886e0bb46848c788017087c00543d98dde0bca05fc2c7017d0e76190888e85db0bc4176810b07c10e0e1ec841107b50d9609284a50c0d0d860958d9101fd0d7e58086c886bb1694305435b84661144130435984360b9a0edccb9196a076a12fc23304bd07ae0f58cf286af14ac32f863e869f02bc2948d0b163e1aac1cd874f084610841a784008037125427e80188017002c00d435180162b3a1a1c00b06850cd6005871a85ef002c42642f580162152174c00b0df90b9600582f485c3002c23342cf80160d92050c00b01410036005800c8587002c41b4277801609da13ec00b105109e600582ce84e7002c40d42058016204a011c00b004507f6005855c83e7002c2ab41ef801615520dac00b0ff90636005851a8317002c2cf418980161fe20bec00b0cf505260058658819b002c0664141801617b209fc00b17e104f600582728277002c28e411f80161f4208bc00b0a890376005877081a7002c3ae409f80161d6a045c00b0d750206005809e80cb002c3594021801619ca00ec00b09b100660058478802b002c010401391aa18f2005c00b02fa0194316811708da1ed414e84850c82169412b812d01b6004c173802d103d004e005817d00ca18b414e8485099a1ba433a860b005a222a005c01501a604ec08b813d0d16036c00980dd02fa002c40786648017002c06e8065003a2ba2009c01301a604ec08b813d002a1a2c06d801901020b9c3e1408181a604ec08b813d002a1a2c06d80730dd21a6469a81288033005409f813b0395004e069813b022e04f400a868b02820374032817d001604fc009801902920a7406a80db106609e402d82c104fa04b407982570c82342c2c0811f00e6020415e84f48103004c0058081022e1f74045835700d5047e08b8015027a0ba40c4818b0fba047c310418b822e0af417383f50ace1bb4659842b0cd22c8c4394189831220ba0a4c66302f90506069813b022e04f400a868b01ba04fc16b8782822f037400a82e5031a052416b878703fa20ba06ec065053605f4331801501a605f4032829b0c5a04f409f813b02921a2c20280dd02fa0194069829b0c5a06d40f7813d002a05243de87d30f82062c0af8c290ad2308a06ec14102fa0194069829b0c4604ec14b826101e6))))) (q (q (q (ReplayFast.packedGroup 6 0x2344b3439f81fa00a42198429088e1cfc377861b058e09343998cb916420e7c2f683310f1624221cfc029086610a4223873f0dde18a430d839f05ce084c454439f805210a459982c70866111c3998cb9164204cc08080b9087a15ec040c165180217d42ac844d0eca1034196839f07f634b41e4808109b209d409b457b87ce220a046c0ad01de023227fc10106a7331c09640fd8a9a2b5432f843d01fa21da1a0c20b1b9504fe6868a02805310f40148983085210cc2238733197234344bc81651802197c29b898b027e23e4289801f042e22aa09fc4330852111c3998cb91a1a25e42f6898d087a300439b86990e6a0c144c280ad01de04b409f8968805310f401485ed02ca30042fa8bff05a20d04527842908fa06fc05c8101089a1d94522835314b209d46604341868200a421982d1087a300429b8bff02ca17b427f892d14a2083422487330e7232e433b8133026a15ec08080b9099e113451e44ff88660b4429b8429048a11f439987390e6e02e465c86770cea04cc01c8101126a113449584cf0aea141c1e2cd630c150d0601482d1087a30042ac82d917fe17d40b285ed09b611f40df80b9020211343b2840d065a0e7c1fd8d2d0792020426c82750b6604dc64f8a4f0c46294209fc0f3068204941e2810108ce0ce2014c43d0052153432f8ad519ca03f651c813e805303f427f8a4f0052282a27fc43309fe14dc2c384db088d161e3998739197219dc686891b0072280a27fc4ff0b0e28345288029821200a22c3c43305a211243998739197219dc09a8d0d0172246c5018be50a2608346718a0089ff197423f40fd81fa103c2148625140503f621984470e6632e407e8d0d141503f61688433088e1ccc65c8133020211f405c833101fa03bc14c8c7d06f20d4c63d40fd85a210cc2238733197204cc08087370cea11f405c83311a1a2834056808d053213fc1c4806b0642280427584cf1afa31fa046c12d0b0e03f407d832d011a09da27fc5bd0be217ac30384d91ac5124e15e829087cf084c6e5437f8792108c1e28c5306560f9c04f8c8b06fe3282237c6650c7e18f424a853508de13fc24946218c422752317ca530e86293a316ca0b0e86283a2cbc52b044a198c2cb462b8a2608346714629841e0b9a313c20b1a55188e2678a3c8c431d0c4e8461f94da1d0c53840398a2600e230dc2bd0ef10d7e190835e83bf077c1354039841a15e201bc0370071137e21d84de8b6712e427545ad8b5a16cc0c546198a6e2f9230bc53b007d13ae07384ea8a030c8421d8be50dbe1402194c16f065118562148427152517961d081d28ac310f4600444d86420fdc1bc43298bee0a3a038c32900e10fde21d83af075a1b7c20084670bee14021bcc43b075e1b7c6c4840081e3044c078435f88760ebc1d683f706f2130469d418186be2f14612818118c50da62f28c68807b0d8c1b4803d0899061e6428af9030e30ca0c1cc6b1612060c61f45018a021582308c1cf0932072a306c16d022a0e9a1fcc4010c2e0fe2302c01119d117f61dd8742894315640da82ed0686136425045fb887a1c622adc43d0a4214c42ad833519fd17b621e865d0df50b9621e82e48bcb2dfc1e88c5886a70e7c1a945df879213622edc1a10f8d17660e781d30086174223ec43308f9168e36f840088cf10f4233459f81ce096a2c6c521077e1902077c1b50ab2190426c80ef05d9161e21e806b076a17ac2f8837909b20b0a033c55b00cd155e08a811300290bd62f2855705e9161611982928adb16d466b4567873229fc1cd455d865a09da04ec2c905a60272157c3cb055d113e1e5844e8aaf176c3068556807300e4096455789b219022aac3c90b4515161d782a59afa0a92184c52b0611146e213851a8a3b18f4320852b0cc9146e2148a9482bf057c135440b8a9216621b0c141054d0046008800501fd005e00b82b90356001c07f40ed834233b41b04017802e03b420543ab853a2f82067c5b1011606246a28ce10646033c02f83ab025a0dec13e44fd8b52182a278c5bd0d05110e27e83b0880b03e4202413d99ca2a0456a85d9027a027c31d438d88520bf42218851071913be1858a8c89d3109c2148a8c83df19746cf82f51afe07bc2ef827a8663197419843418b5203e41a044d98a62148400c43f18b5203e46c9431186220fc2262c9590b8e248a257c0f3178d1296163885a892f144c1e0431580d2316206bc0d7062901a606b80688007035c001430f81ae0c3a189c0d706250fc606b83f087e7035c1f9431181ae0c42248c0d70cd50a0e06b8282844308842b6448d86162aa2242c4d10af911b626886790e0911966c38d0c82fb19746cf817c84c3141c31b826082fb195c2ec817c87af03e41eb44518592084c36743f58b4a12ba1e9c21305cd0cf6109804e86632a0417a41b78416013a046c5d10119064e0a281930c0a1c1469b81b684c309840a18b5c861b0ad45f042f184761e02177c65f0c790bb61e48b9285d704fc21284fd0c7d0b962fa8a26816b0dcc21d8927016a109406180c707960052152c421169907e625d80e709d9008e32e847f0046034c27d82e883eb0cc43a6830d025903be32582f681cf123c2468640803710fc32e82790c7a18fc54082750b5a16cc00d834305ca109432981f90c1e0044077812d01a2036c1b580e681af07d4177863305da) (ReplayFast.packedGroup 6 0x2fcc30780d507490d764c582d114de29b425b81bf0eee282c08080b9073d0d2e537866508060e8c1ce43498f1e19a4193c30b14910a0e00f80fd0506260c1dd898a8507007c14181650692282c2198d0d02121a9434c812514b203cc07c89d10c7a04b42d885b9036a0c9a1a4c3bb05a7280c26d8690850719741418a4f05a20edc214821d14890a0e32e83bd077628f416884db043b06fc3bb8101017211320cac429084e2a42040c43b06422f9436f82f7080101ae06c8598805301ac370855c803f020400f8029032a12041638433088e1cd439f8487060a1bbc126828312ee25b410e853705a625d4331805717f61dcc4b788f50b4a141c6958893040e118c4b542d3843a14dc1638433088e1cfc377824d0e6632e468689670bd204cc08087390ade2ccc05c806b169625bc18b896b05fa0d242b582e685070b1c21984470e6632e40998b330202343439f86ef01722ff41f182d3043a15c429b85bd05060e9c2bd42d393720d644584195803e120404082c70866007c2238b330e6e1cfc05c86990dde09340ca8dcb0522081c15e83f711e9065604082c7003e00a40ca825905a6124c47e42d3803e0204014819504b20b1c21984470e6632e46868b3301720a4415e835d11ed06560408b33032a087429b80b90052199431e85b10b72062a12cc0ad0a3a08942958cee832b0204163801f005226ec4d08dcb052210a410384490d220af415d873712fe241c4bb86990cea08cc056851d025a1694079825704b22bec1b24081803e00a44c782d50866260c21484470e6632e409981011a1a25e439b86750e7215bc39a8305090e1bcc2de83b30a6e11f405c808105a6007c014898f05aa10cc4c18429088e1ccc65c813302021cd418286f30b7a0ecc29b847d017226340ca896900d60c844c0898506070bf41f64195803e00a44c1898f05aa10a421984470e6a121c18287390ade1cdc33a8733197204cc6868979010211f405c835c810304044c782d508521bcc2de83b30a6e11f405c898b00d60c5c190898101020e9c4b4898505fa03e41a483d50aca3442040c98b131a1994267860b0b4a18f200fc0290102065400f84270852146c18186630ae618f406989410a92082c34680b90b590c0e2138429081e0c0c548845105762772181c3e30a0e1504548401f832a10cc22387330e7e1bbc303801e85a70e24069428399ba0e2426c401f832a0b1401480810866111c39f86ef049a186c00f8bfd00ae246200fc195058a00a40408433088e1ccc65c813302021cfc377824d0c36343459980b9003e0f4c4ff401f8b6a1904283828312c624a410985e9003e14dc1d34283887616d4320863d19ba136419586df07f1065626d8195005210cc22387331972351c081810105a60ecc23e81e30172343437985bd0a6e1ce42b78735060a020414186630a890a0e169847d017602f405c86f30b7a0ecc29f85370e86180c1ee862f0c5a0e7c0358a45062e0e9c3108a5905fa03e41a5834907b601e403b828306050e9e035829500de0e9a0cac0290866111c39c84f90e6a0c142438733197202041688d0d0266283c2f481011696291c52981950cc6297417e8275191906562f481011696294c0ca8a6e87170bf41a5838b024222fa0caca4714ba0bf40ca89d501f20f6c1ea85a50836135c3204195852a16d411983a704ba233c0ae81430422134c03c8194810300a404085eb0a36372c0ed87b28bd7020431185ea87eb14ac28e83f50b29188e21884470c3f1cfc37787330c0f076c17345eb8052020416285eb08662ccc22380b90e661cfc65c86ef1a1a186c31488f3088e1cfc377824d0e6e19d434c8dcb040e0f9c4a5892906ba24621f3c52b07ce271c28e80ad0b4a04b407181cf03a603cc68282b7056a0d922f5c433088e1cfc37786291b96084c478408189b602022a2c06b08ef01bc61b408185a200a421984470e6632e4099810108fa02f405c8d0d010211dc1d986f30a6e0c462de854485ff0c0417f831088ef158c21984470e6e19d434c8735060a1b345298a71141e11dc49b835d13aa29742a1c2bf0b5203e41f686070c1609240948705006a0bfc17e84a706a90d761ae85490a86161e161808b0b0218f21aec35d17ca10345644477844a0fde056812d01c603cc6ae43e78a3a16e42d881890315020616880290866111c3998cb90266040423e80b91a1a1cd418284870cca18bc31680810e860e7c522863f0c7a141c2d2889314b102060148433088e1ccc65c8d0d0c5a18bc30f82d10266040423e80b90e6e19d439c867714de0e7c52380810c5624da040c61f14de291c2678080873f0c841fb437f8202044c09282cf1a690d763a0843b04ea0dfc212837b01df09dc13e80f1059d02061ae851c805302040778029058e10cc1488449057a0aec39988fd12da32e40998135020202e404640ef81fa03ba1a0c65d08ed03be040802901de0f9c1a0894681df00a4040839f058e10f41f38a1d18020a4415d80ef13c50e7e2198624810300a416384330852111c399873f19721bbc590824d073e161c040865f06ae059424988f68b0f17b43c5896681030e7c2198429088e00a4163873f0dde02042c384931209161e17982e7043622622bdc8f70caa25f2040c39f00520b1c2198429088e1cfc377824d0e6632e4590813302022ccc05c843d0102)) (q (ReplayFast.packedGroup 6 0x137c6be810108410d062198429088a0d0416380f10866007c399873f19721bbc2258135049a040405c800b069217a403a835b122e0d6444d435b9a56195410a88b48693007c07882f6868310cc2148445003e0a9407883090bda1ce433b834114de24dc46783bb0a26085c2bc857d0a6e134c1788a4686831cdc34c87390cee1cd435f8733197217a421481d51a8e1a3c04b810102060c5c190807506920d6c289834107760e241ae43418a26201c4e4834111810e2639c856f0e6a0c14243838a86bb23142358a3e86b729644e888cb03b229121a4c92f1216227c0ec892a8683085c19ec1bb01af024c06b4309803e0bde16b80c915ba002c23742cf8c7e23441a542a585ae02b410f877501da04b20ecc0f9100903c600f80f1022b088c06986630a96138c2cc40f1803e03c417b80ef086610a408a8445058e10cc2148733197234340a78311125104562198429088a0b5c07782c7044610cc399873f197202a4377844b026a040405c8115046617540e683950526152c2f7809f0585073616b82330572069c2ea816f02da0b0c045827704fa148c1ad4115858e09342198311123103c600f82f7003e158c2198429039a076453887350e6e1a4436683050d3219d450782d701de24dc52e821d13aa08cc15c81a701e209f4062816d022a1ae41ca829304ae152c2f7809f0c8103c609680f101a20b3c0b685510729087607c8543020e04920e6c21d0e66053e65a86450b7a1c3429b8cb91a8e040434780b9054a025a077c0ad061102a665a870d0a6e32e434780b90e2a0b5c662816d0ebe03bc14e4075852a01d2033c2db046a0b6c10f81a10ab633640e680a9029e019a17bc65f0bf50bc60648be485d310cc3d242e1842e121210ec43303b310a422241b7884e25020c1c32b012d02ae635818303b230fa04bccb5197210ec2c48d470c8a108c265406b81162e4a00fc01f00d602aa012c025012d05f6211846682c710fc0be413d8cbe04f207ec66108e503ae2ee82f081030b5c170403d81a60ba200fc0ab010200f400f80eb05ee03f40db821d02c60ef40ca869100761eec5ad82a3037e287429b82bb0b7a02e408083a713c5058e53b8a730a76058a10eca79077a2a920dbc991077a267a07ec0eb0156100c099827501aa2fca075c341015700f404081b7015603f4163843b081a10cc0f680eb086608742408348843b10cc21d861f107a250415e820b0c361e4434686e50a6e02e409c8b2681d7089429580ad0a3a096409681d30022176424e80eb079616ec2ce83fa83db146c10e40ab803e00f404081b7058e10340fa833d133e0654219869103da12f450e832b057a0aec275894713c60d740558aa486bb17d42508560867b0ef44c88a73042623b20dbc03d01020b1c0db80fd08660cf421384810a36077c372824d0c36277412c8940867b10cc07e835d043b12f415e82bb129609644f341b7810200f416381b708660874240819504260b9c56f86e5017232e4592839e836f0b1c219821d036e12040ca833d142d0abe06183a2836f109c10e4081807a020400f82af036e1cec1638429076e198c378838916461cfc377824d12d600ec59185370e7e1bbc126861b0b2e24321c4c9db08660a0a0dbc42907760edc1638995086606dc54482a30d2206fc3dd803b16b602e450a8101057614dc2de83a713b106de19885ed127a06dc50a42af810210a401e832108060b1c0f6c2a3117206fa099cbe50a0213041d240818852007c1db803d07660204099899701fa02ac5454133885203f41638433097a111415e8133127e187c47d41338866111439f86ef05ce081c39b86750d3212f415d82a301721a44099803b0a6e0fd2099c2e7040e0f9a040c081007a0ecc07e842908660d744dd8275088a1a4439f8a3b0dde07b430d8964810300f41638321076610a42198777037e111405c81010e6e2f9409980810cea16041c441ed864210ec112852b0a3a096405681d3026e04b40f6849d00860fac30085ef055e04ca1d9c429003e0eec1db803d058e0ecc4ca84330eee06fc22284bd0172040430f82bd05762a2449e808d13b10ece01e82c7085208721d1c0d104ed0d76164835c86cb10cc25e421d843a0fda1a4c31111f90c7632f8ad506950c4615e84bc85ef0b1416489a085070aec25e41df85aa0d92067c2d1180a042411586a30d4a332c18d86d903bd00f61a48283007a260c52984db019d04ce21d85a2807b10a400f83b706920a0c01e8981148e033e055806b8cc6034c234845d09c61524035818a81570b5401d8777037e02ac29b80b902020c4201ec349019e198c01e40cf850610a41a483a3076618f41a4863f0a46033c26f8423064210ec1418433131e0b4409980b9026a1a9434c89d514ba16ec07c859d063a0492099c0cf13aa18fc5f2808105ee15fc08083a5026609d452e86a504b603e434c8cf0819f18fc28c85230c7a10ec13a80ce87ef1ddc0df80b9020202021d1c3a307670b541ae43a3864210ec219898f14e20b443bb81bf088a02e4080873717ca1b7c33a858108020e2632085bd17850d96190843b197232d409a8133017204045f286df0a6e3054200435d8eee00ec05c86188697022c31e4349850610cc1a5898314a6293c1a4871086970a0c00f83b7077610a4522898b05a20d2c1ae803d88060c8431e8275007a) (q (ReplayFast.packedGroup 6 0x76c072801f03260a7c0ed80e5003e08cc164830906260b5c2ea82cf0cca0c8e2da82951a910c66105819b04c1064e18c82c9085200ec29b819312020af45af43198852187c5914313920219544d743098852186c2fe895685a7076c0728429003e0b4c09f842904b20c2439f86ef06260d6434888ba86271a4451742d383b60394214801f027e096415283090e661cfc16986ef05510c262148b2285a722b465a874711cd0aa63148359135d09665698258853f10a4146c6ed0cd22c8a0f9c08f07020c4a0edc0e5003e07cc14682c9086210a40ed89f507761d0c12289710e661cfc0648cb90dde1954489800b1a1a270a0edc42916be2c8c15e87330e7e244c37780ef05ce076c4b84243857608540a28b5d055a090a146c42904bf0aec5af41e38c7a114c31f41bb8c020a3407f41138b6a097a072c01f01ca06ec3ac8a65085229bc1dd84410e6e1a6439a86bf0e6632e408988230d2204c4154829f141e02e400589370a2635ac079812d011e06f410b88ce8377039400f81bb0852078c1dd813f0906281a0ddc0e5003e10a40f1813f05a503c615f8217028a06ec0dc808f055a03c20ddc21703750b4e1dd84310852205416a8767048a1d0c23e85bd0e661cd439c898719721afc33b86ff1a8e24c408081030a26231c10b82e114c601d419e89cc83c704fc53040e581ca04540f1421d8d22281a0f1c0e5003e10a4089813f03c5000e22c800283c7261c16a8429007636b429b81e301720ebc33180d308ee0c8c1db8a4083fb031c0a8c07d01c50396214801f01ca1d6422287331972054407781f314e2208c34881310582283c05c81fd046607342ea83950a96161a0fec429088a1cd449b87370cea1a6418286cd0ac6275410e8a5c83e710a409f419386b607340d38395018a0e8a0a8c4290eb211143998cb51972088c5328a6302a212cc38a81ad140e33140e6829c81cb10a400f8759088a1ce427c87350d9a1afc3998cb5022604fc531898709660b546dc8dad03b619143868a070206041c05c80bb0b7e170c29b853d03c60ebc0f9893103fa0474463806f0b4a064c1d489cd01ca101c18c41fd803e2054203827514aa0bfc62c41f3815a08942148759088a1ccc65a89871b5a1c3405c853701c60ebc24f852b0b290546531893109661bfc503413f85aa208a089c98f00522992033c691146100a61688822803f019c00f872f03e6007c03382d30052044c193813f12960af40a8413f803e00a4169806703e6044c193843103fa0af409f830b128107f6218802905a6007c0f9811300ce0c9c16381fd06110c9e1638081036e0c9c4a58aa50a3610cc10c8412864f06dc21882e30f22139c3768537084e065433482f114e60ef422441fd884e12f20a8c2c7144210cc5b94113803e045403340818bd20b5c14a80810466337403a860d0baa006408981fd1a46054400a825d034e093a0f9c01f00ce1cbc00f81a1015a087c0e7834900ce0b4c01482a5025a148416380f3064e0aec06480a302e226fc219810910bd05c666e8277003207cc0b84327858e0b8c37286ed197219a41a6843106160c266a08a16836f0af415d890e80cf0b4c014801f00ce0c9c18482bd123e06dc3484309858e0c221a6cb2114410c9e0d0821f0d6a02b46ce851c861310cc25e8b73084e285a172c14f0dc90a464a482bd143e10cc0f6c2c716e5019e00f806705ed02a615e82c70521019e00f82d300520b940338433058e07b2033c01f04460b4c03382bd0611019e00f8223054a0b4c01480a90d2a1b9403385cf121d0c266b880a90dc90b4e00f802905a610cc08a8a4f0e5e294c26d8a4911860c2c01f87330e7214dc04b856f05e20c5c51e83bd09a601e41a642d380520b4c184802905a6007c111843300520b9452980a90e660c9a09fc7330e7e32e4377813f1a1a0d741798a1c86ff100c1ce435d9a1a247a136c2bf045603e46b041a98abe1cbc16d843d19fe08042f882b703520a6c0458d4883ff33fc13681fe86b70b5c699417182e207fa1a4c1a1015a18421a0c1a10bf107be2a881ee86271bd409641ef8446032428b413b84460b5c0d080ad19b2184467b813b022e2f6a078cd77025901ae189867c80cf0b5c11981cd0baa019c161809f079217bc035406785ae152c2fb83950b0a03141bf4029885210cc222834101e210cc214801f0e661cfc65c86ef1a1a220c1dd806706920b1c22582f31666093401489090e5e0f8c49489210a0e025c18b832107122472014c0b9020210cc3998cb91a1a220c1dd81a1015a087c66c86110a0e07bc17a8b4b06b633740f9802886b710cc3998cb91a1a10a44e389c1137a025c18b83888693019c078834108661ccc65c8d0d11060eec214801f06b6246c289872f06910d6e03380f1068210cc3998cb91a1a220c1dd8429003e02b410f8cd90a0e07bc1a4ca0f06ba2812033c0f1068210cc3998cb91a1a220c39f86ef06920bcc03383591139019e399873f0dde007c0d080ad043e17e466c835b00ce072428e435b803e0b1c12684331972343414c86b506b6271a1a4c0f1068210cc3998cb91a1a220c1dd87390cee28341a4891b0a260b8445b435d8e6632e404b8d47062e0c841c48a0086b7190c04b86651a3d0d262198733197234341a0801f034202b410f85f919b2184435a8a0f0a3a025c6a381c90bc6) (ReplayFast.packedGroup 6 0xb1c6c786e90d321b9c36686e50d8603e41f88125055a08a4193c10102190c9619d8d090d0d08de15b82370ef50a9e577894e803b18f43aa8ad5003a0a9a18ecaed05c50bae32f843f19ca04e41d784c705d50c5e32f849b06390c4e1e8870a831f0ee40c7430d8c6e2e42184c21b0432229a17ec92512f6369c4e241e38cca078a17cc9b312ba27e414f8a3285df03245c642e9856e0c3201ec3b917c5006e32e8a810036154c01e42e18aa606d41a1833505d90b4e10d8213115d048e4fd8973024622ca165c1a30dc10aae20c884282471344091419f86de14e4284819f0839087625c821d09d90aa61dc84cf0ae90a96562829f858a08ac293861a852733f42e740e58cbe0392148ccd1049107f610f8cd88383055c07d8005087e02b43d4828d0c9e156416184d916f207040fe85d0851b0ec41d7837b064a09f200dc63d087e0be400d425f818a157c5aa425988560bf42838d6307b5092e31e863f092a14d427d8442824715dc1c38122848b0bf463a421d8a62123c32041fb887211420dbcc5d16620e14630419598ee2cd41c28c7c83270a6436e4163841e1db41ff415f807e01d40af8067003e064c217878b021606540db81fb015a058c14841fb825a03cc43341b782c629420caca03177e138415e80f302ae247a0c9ca1909d21a420b1c16308221a420afc075007e019c00f80a90866057c0c98775032a109c26d8b13128106560858433088a208c39982c70e4629245f78ccc8327054c65c86e50e66092c26d819507a612020afca4b153213a40af84b08153197c56a834b08ba02a2086c2d90cb62d5c149407580ea109c00f8067021a292458b89dc82a731e46da8b1a80eb007c033810d04961ccc65c8075003e019c01f810d0e6632e409880b90e460a7a086ca4b13be0b1c21981fb049902a62a3835080eb31e40148982807f00fc033801f153a294c163851b104500fe086803f00ce007c0db8a9914962864218815f009d00fe086803f00ea019c0548153022603cc270415380ce054c0338b17021611d46658cb90a761b944b682f306b20a944504153962e278a054c431149e042c23a813f19961a9420885370a761c941f08193130501d601f8153027d00fe033810d003e2a6452580a90592019c00f821d13be13a401f81bf16b614ec08085bd00ea266a10ec43100ce007c2e781fb8dda19a427740a9803e019c52582c9021a2a642188a9b0cca18f42d283c313360a944a180a9057a19543c886e90ad212a20dbc067027e109c60c8a1683270c5c1ef415f84362362086c15f0a3604320b1c2cd0b9a2baa0afc10d084e019c00f815f0cc61bc44ee84e908ea32e437285cf09b5057e086801f09d2054e6818614827713342c583c4821b007c033810d153a092c3998cb918f2294a086c13f02760434033801f16be0af412c894282770434033801f0276015c0db8b5e827704ec1258b5b0e7e171437785cf13c904ee12f89de821b019c00f813f149504161748a0681cb2b542a7822306c2148c0fd859281ab066c11582bf028a057c10481530dad02ae11185510811024e163831280cf024c0338429003e02ac1468429016610cc1638445097a1cfc15e86ef12ae0d6445240b38cbe1534177863f19ca167404f84bb098e1a142cc40ab88520d5c14684290d6a10cc222873f0dde0aa417388e7042622b2002c007000a02cc13b4093803e10a403381930f16024c05580e5085210bc2228733020a1ce433b87230f16042c08680d50776144c0b485bd199a296c17088c481ab1c8c06a8a58821b10a441182ab085e11143998cb9026200a40858735060a1c8c4c6813b13160f1c5a488410776144c1e685c906e207cc1c6877e820b1c8c214810b005223e449780d597de2d22055c56315aa197c1a5846908ba151c2038351195a046c0b184c9174e088c1ca810d01aa02aa049c01f00ce064c3c580e5085224c410e8a630866298422283bb0a261ce433b82e1118d01ae28986c1041a023c048809319c604b4079812502520434082806a8327019c21f842901ca091421784450e6a064c39b8699090e1ccc3918cb9005204c405c829f13160eec165429f821610bc0b4855f053d0b2e2148029021610bc4c588f91ad6144c079812d011e0e3c1b6841b075a0c5c1f04193848a019c214801f0cbe18fc291813d17da052408d8299175e064a14fc3af0b7a0c5c1f2424581ca019c00f89cd126210cc10e8a610a26091439a86bf0d9a03c4463421d8852197c31e863f092a052410e415f8596057a0b1c691032503960728067003e058c35a80ad085210bc22287370d3204b40798bb3032700a44bc4163940e10a4348413b80522612072c0e50d6a019a072c067003e03940568429085e111439b8699025a03cc6b540e585b2261c07282d902c5039653184290866111421f835714c20eec07288c680d701ac03d40e58e6e19d439c867709a2048c5fa860880cf064c072801f0276019a0ebc2bd05762462033c429058e208c033413b83260394214801f02760a344ad843303ae1f3209dc42902760a3621784450e6632e463c41db858e093209dc43315560c2c39f86ef11d218a41ac89b102762af20ebc6ed0cd20c2c5554193885204fc16981db01ca007c0c9828d053e075c21889571246091461d8732851b10a4146842903ae2ff42628b5a8327)))) (q (q (ReplayFast.packedGroup 6 0x129420b840f157602e413a8ab101ae2a1c201832117ca1a241b140558e22015206bc3b910f500ae6b68513031e075401586550dca1b9c65c8cb5090e01562898c051636351c34786450ffe28b408081030b7a2d2c51280d700b100ae6b68219057a28dc4fe81091b1e08ac58586e50dce32e422d86bf0d9a3434097826b01e2106425a80550056059c0ce84f6831f35b410c81330caa1b9465c8c0505f904ce6b68a3713fa26dc6c7829f0dca106461d412999a6363a088cab10786269203dc02700f603d6119832280f7022416386550dd619dc37384870d9a1afc3728cb501ea0f7410c85130222075409480f113fa1c3429b818f00f504a665c851311de237c3d68d470d1e025c081832111a6035e06b803c822302240888128824f100c0994111858e195437386cd0d7e144c07888af01120b1c32a86e70d9a1afc28980f11b4e23ba07ac089058e086428982bd004e195437286e719721afc07a82330b6a0a5468b825d05ae050c5ae819b136e11d44d640f5858e195437386cd0d7e1b9465c8b1b060627ca044c02706fa006a013c089004e16bc013866506fa022415e8bbf03c6012c120840d00c30a6c641405994263014543404b957635045164027811201640308abf13f228cc084895d057a221416382e3177e1b943748ab719721a6433a812f155a02e42d38127024a009c02580f301ea04b404787a901be04440d489b282230f0405d85070a1a1454187812280c3022403081690abe16f41138925022225542f882f1127607d42758245129d04465df82a10221089e030808900b20b1c15e8513043219545df86eb0dd219dc33a855f02d2089c55c85f105e207d42758a85155e091614d84d50489089e0b485bd0abe03241be8ce300f6089c17884d50c11089e53e85ff08c214d467082c280f727cc17889d680c3022402c806112be240c4928915028e013c08484a51962105c20780b9017a02ec37286e70dd61ba40cf84870cee1a6433a87cb129e169c0938125004e03cc07a812d09220c3c04787a90cfe01ec283850f02470b0c25183f280f7009c6718391062601ea030c2c70caa1ba434c808900c228d44da8109044d018616386550dd21a64375867701120af45df82190a2610fc67181230502018431e85a5036a13c443b406186fa0af45df82c70caa1ba434c828104ea144c37586770432338c030897b1326042425280b9024e0d7c5f280730b3e0b82030c37d057a2efc16386550dd21a6414082750dca1b0c10c8497011e04b4079806115ce284a030c12d01f601845f28741018609da030c3210a6e0b846a680e701720d9c030844c85032e544d68227892e023c1a9412386fa022415e8bbf043201644b989f3138a275c24b84a5011e02e4125812d0c0a1132044c0890cca0164163837d0246257455f8ac113f20af468182e3156e2ab43728097048235f454182751925048e044837d044e048c4af89611a060bdc4aa41238112089c3328059058e0df432a86e519722c6c17b82d713e608cc09142278cca0164163837d0252089c15e86550dca32e458d81bd048210340fd83b91945090621d83210c7e0a04167422792060f0c4b041fb950e07ec4c941bd860226b2094c973122a27f415e81fa82471754167408980b20b1c21f808912ba27e415e8bbf04660b8c55b86e50dce1ba456e81650ac217d436186bf0d3226cc0da8641028e066c18c84af02190226163808902d22b742de830905ce1b9465c8b1b12aa239455c82bd09a22b92044c43f00b20b1c0448903122a051c119805b05ce066437286e919721b0c34c8b1b12aa15842fa808709fe0432044c43f00b20b1c1be82bd0a26086432a86e50dce1bac3748cb90d861afc33b86990cea2c6c091823300b6066413a81bd011e04b407981290ac214dc2a980890aee06ac1bd885909a904a621f82c7135a2ae42038ce3024a04a453e810100e604341b585bd08f1048e10c897313e6125c2b08537024501661be823f03c6016411382c705760b8c37586770dca116c58b80c902d2157c2de8af31466249451a8a2d0a2608646718be51425089e16382bb05c61b9465c8059047e089c4418d8305f1089e11f8059058e0aec17186e519720aac0aa822704810aae48181470555090602c823f05320b1c15d82e30dce144c10c87491b2e2b143838241033622ba155c903124a343408482aa80b30df411f805903c50c0e55b89550a260cea02cc30300b1055637b815486070aec1638add05c62c5c37388e5156e255435f86cd0a2603c202cc059047e0df40f14301957607ec55b41478426082c4ae4059858e01644d989030a26195437386bf0d9a03c4457405984ca0b1c1138301157e257c28982130c36066c37286e70dd632e436186bf0d9a19dc58d80f116ba2ae40a385610a6e00e42bb81e503ce0ee402c4301860210fc15d82c705c61b9c37586bf0cee0c0c2b085f50a6e01341be8aad129e144c10986c1007209d41c28c5a809b0b1c15d82e30dce1b342d4840501f20134245824886072c5c55b89550a260cf2180c507087e0df419e85610bea154c344853508f612640268aad129e1c0446f404d858e0aec17186e90cea1a6437383050b52101407c83030b420ab41808129024a182c2538213041e01341aa433d858e0aec17186e70d9a1afc58b8ab712aa0cee07888e4855b) (q (ReplayFast.packedGroup 6 0x29a421e82db0abe0bc452185b3081a133c14d8c7e80b7001c0068a090036016c13c804714d2003c52f405b800e0834504881d149a1e2c534800f14be295c02d80f30071016e13a878b025a034406f80db00b6039c2dc825b06d1016e3d4853505c2062c23482c2807310ac08482cd10be049401c84150d2a1a5c2e085cb1972067c182812f07aa02ec05e80e905fd00e62158109059a217c09284150d2a1a5c3368cb908b6067c182877d025e09bc13883d50b4e02ec05e822f02c20bfa007caef14ad003621f800700361e2c534823305b2003c2af816915ba175400681f91192297c20385b909a2042c6a487571749003e52b802b00b608cc16c8989041a00e42b085f5036a154c2ac82e10c8206ac0738499001e0dec35e88c902f216141f48180807326241688199087e0b6452f8b1b0fce1a9c2de86c70cb604342a984571aa2046200dc01b004702bc19f843f06e607ac1cc401b800e24cc003801b1412042452689cf004600e4534865d0e5e1b8c31f863d023609ec4688613174500e65048513057e2ddc52f843d0072081c16d822b059a157c0b480c903fe08042de86d90332119420c82b080732ddc52f855f02d20bc42de8a4315e6338c33b86da8047001c5048109149a144c4c480d51191006e00389cf000e006c003802314d219743718d568047008c56e8a5e8047293401182171191008e085851300461a5c3518763024a04c467180f30172290c09680a701be0b642af81690406097c143816a8047144c35f86cd01e2232200dc2bf103a29344c48513041a066c00d8a690046297c2b0853714ae03e42d4806b0d8a1b0c18285050ec20fb41c2803880d703e421585610a6e17d44c4843f05a2079c05c806b0d2e1d8c0928ce3020202d61cf8a4280d716a407c82d10d9a0c1412383d704521054086810110bd008e1688513057e2c6c35186a70d4a1afc36686770d3203c40354007800e008c519814112ba2b0415e8d408047001c0a08ac1087204e416b8023153e0cfc07980b5046603d42ea8665069618f4433816f04ae332205ac00702822b0416489f9049a001c0118a9f067e03cc4ae86e70d9a1afc05a88ea828304e4003802301ee2a7a09cc00712ba26cc0a382bd00462a7c162833f16c22c6c0448ab68247054c54b412187c62122075c4391ad1028600c813901d5011e21e8373024234b406180c7014200542eb83990e62011428f804705c20cd443b865b0c6e0aca090c43d06e636c46a98d2d065a0284398834307920ce207bc43f019234fa06bcda5138902d61218d650e09015628f852f028100ae31e863f092a0522003c0070046251419f80f309c202244aa4007800e00ac16386550dca32e419f8b1b00aa02245ca8d471575015619f808900a901ee078814500f5015616386550dca32e458d86e70d9a1afc65a80af067e0af455d81bd0c8a1c346a3868f0b7a14dc08080b9166e1a04395850702da239413e80f113e500ae003802315460b2415e843905e6350422886e50dd2286c4ce8cb9196a1a6458d8d470c8a2a5c08085bd05ee2d2c07a8a7511b62a3c0ec89e0800f00ac19f800704320af402a8089815e0dcc05a856680ab0cfc07982c7172a187416f402b858e086415e802305be1b9465c8b1b152e006c550802b133a157c0b482f10b7a202453a402b8046001c50d82c704320af416f86e519723434084812f0172106421686e90d321b9c35f884f108602ec05e81dd13c208a4118822f151e049407980f7025a0c3c047824b0f521b0418c850b0a22048a003c02b04f2015456e802b00aa17d421e80af000e016c5c3842507920222003c0550bea158421e802b015e0b640038cf701131cc41024007970e140c21281ab000e113a02ac2c700560cfc07982d9057a0bcc02a86e50dd232e434c8b1b011208cc02d874b01f6101c0d38015024a13d40b6810100e60a242c2825311ca07e4633408985e61ba433a89f302d22ae42de85a1154d0156163833f01e602bc10c82f30dca1ba465c86c30d322c6c4d6819b087e2cdc398851f0282081411d8327024900ae15e8023005626745df8add152d00ae16382d904320af40cd843f00362a845df8b19152e1b9437386e902ca15842fa86c30d7e1a6429b85530ab207940ae8a8f055a27841198585058612bc18c40278a5e0b0a011c02b12ba0af401382c700462b0402a8d4114650156013802b058e008c07a8265158210e4163895d057a27e458b824d0f2202fc55b86e50dce1bac29b81010bd232e435f86cd09f21a3c05c80550e5623ac3ca815d042a0644090824300f735941244055958210e415e8791058e09343728cb50c8a12b465c868f017e040c08381010dce2c5c55b8633110a180c4d98d8501762d2c1168aad1506174c07c876f09ea01dc248402386fa19743c5863f0c7a27e455688d10046169421580f90bc22ada015c02b00aa258403d8925059210e46a08109180a0f0c02782a119961a9448182070a6e1b64177826a80f700ac02a8961004e0b2421c80f5122a0aec58b824d017e255437481010bd21a645a5894f127607644534055804e0df432e878b0c7a1b8c48a894f0b4a11fc07c82c7085617844aa402b811201ec6b682190a260af4013802b0caa1b943738cb9196a121c02a8166807b10ac01e80d7083607ca0b3c3e31ada0df451b8b731636) (ReplayFast.packedGroup 6 0x297c007c00f0c82148c00b85ef05d9003e2dc85b1002d0036006800f006a0b1c15e82e300b61b9465a86710c860af400940358002001c01a81ef000d00d64da89b712f60c5c4d68aef1349003e00782c70c4e1b9465a82bd00b6305c3218013829e012a007c001000e004c31e85b90b6202cc007401383aa0b1c15e8001000e197c31382dd158628dc37286e70dd204245b986bf0d3219d420c81dd04520ae409d812501e604b418c80df010e1652006c00d057a00d4000800700262efc0348524806b001c00080a9136e004e0e682230aa211c2006c00d000e000431e85b90b62005c31f85070c7a082c0cd84070c361b9c35f8d4b011e33ac641400f8002001c30d86e5197231e400b8aba801b00340038001058e189c3728cb903aa09d400786410b7216c400b80130245005e0c48741055e062a009c6270dd219d43728cb51972101c63c870d157214dc09d813701be1652007c007058e189c37386bf001a1b9465a82751972082c0cd82bd0a0e163c6a581b9002607540918091001d004e16382e50c4d003e105840718f21a3c322870d1a8e2ae402985bf0b8614f40818314801b001c00080a9058e08cc15e8ac3177e186c55d86e90cea04ec477800d0c8216e42d881890b2a03640c5400d8c361b9c35f820b03360af4283858f04c2160439480f30e82023c27a827d00e6030c07140018002001c006803301a62fec2d2800f126624544928945129e0aec11580f90856091c36586d11972199c6c6895501fa30144b0400f800e003c111800d01a6138c331840a801f001c00680d30002003c4e789c512e6186c08486e51972035c6a380fd13f9003e00680070ee614645fd8155000204f416e8013025a003c06f82970101003e09e80790ee6141c007829700dd004e11e8016801f027415f8bfb0b4a1dcc283820705be1b9c35f86cd01be04b407981290486003a006c00d0002001c4af8925122a24cc14980b312c100360008155000e00345f680131ae500764fd84b713f9004e14c8bed04460074053883b14122bf4534400d80020a640aa800d002600d4040c989119208243a4406f806a28244c488c90212035201ac83b00de020415288bc801b000400389cf138a22cc4b989fb16f60af408481630b8e02cc0064013800202f416e8155000e047414c8755077e05dc01a863f013e004c06f83fd035500d62b18591006a03845ec40bd8166001a00ec563003a00d615f80a7006a29a402dcd41146900d602d8d6d057e0b8c37486750d321b9c18286cd0dca32d465c8afd1a8e191451281070b8616a407c840509fa150c12484f5006a0d140f440a7857e2ac45358ac3146e09b46b6841e803b197c00e407994d626dc105813280b712dc504400180f224cc4e788c9028a001c02d80e514d60b5c08a8155053a29a452b80010b5203e458f833f0e0a33cc36582e919d900065268a5704ea03e45e88b7502562c741c2800080f3001c02d80e500f2258411181150592245415d829d063901e615e800700b6088c072811502aa0a74163807910760c744fe4079863a23ba02dc05b1266273c4648145131208240cd800702aa01e415f877317f6141c2d28a57037203e426e40798fca29ac4e788c9028a082415f829d14d21d2407080df023a10e46818ad1025a169452f807901e6092452181df0d9501be10a820b115d016e02d800701a6138c331806f081502064b9883b115d01be00382c717f616943b9850701a600cc06c858300de10dc0408915129e251407c842b0bc216b44aa4081840e0af416f86e70dd21afc36683050d3209d407080df17f204b40798081048620144eb408191b6237c44b88d280df001c5fd85a5058e1dcc2c180d901a6179c271803304ea0554070806f114e32dc5ec406f840e0af416f86e70dd21b3434c80e101be04b4079812502020a3c0378367066e275c38188d280b7001c3f2800d00b6036400382070fca0034163829d014e24540408d8e814f0af416f80818dca32d41d4870d00de309a006c007136e25844fe800d1585016e02d807b92e626d413185cf00d30b944d6405b82aa016c4af861b0dca32e463c814f1571016e681805b122a255417285ce80b7340c21c82c904160af430d868d0f2202fc37280bd017614fc29e8103196a19142df814f080e27cc5538bc500d21012006ca6b0c361ba433a86990dce0c143668563156203e41f6812505f6041c58f85431545001e006800714cd003e459822b117900360068007126500360068007001e016c504806b94d63014354878f0d460c1424381090242141c38889891832332c52f853705e2032452b8a4300a200f4526405b801e0034119800714d6016c16b85d500d6297c04086650c7a0b3c1a5833f0bee05bc12b8cf480d7340c07a8a6880b70484283800714ae29ac21c8989041a066c29d805b14be10ec03582950226192404487090e2e293446881c7007a09fc05c828d148501ae53589890a7610e45348ccb038e16dc08080b9099e02d202dc10b1995003e003800d14d6003c00389cf14d6016c0038a5701f201ac4c480c91192085c0a2837f1486201426980790d3613e40cb406b857e1c443c486bf0d9a01ec464405b83c6006e044833e801f273c52f810b08720b5452b80f910bd00360038933001a006c003805b1312001c504878b14d2003c52f80070f16))) (q (ReplayFast.packedGroup 6 0x3e0bd828f056a05cc0074035931a263c6818089130d00c6057833f01e6011c67382fb006200d201bc4271aa900c6079803109c2268a01ac985130e10cc213830b060e350a018c427058e10cc18588230e7e00c4377809280631ccc39f8cb90dde2bc4225802f0202047a017c97d05e623da015c0671305007621389ca800f14cc0904005816214b4031871e800701fc03e80148003000405b8001003a000c0d0821f015a367431e4003803a001400080ef0006087c056812d176e176c33281a10682093c160825303fa0d2400380311411001e0968bb70bb6148428380f304ea001c084802b005e10e442f402f9582086c477402b825a2edc2ed804f094a03ac05c80a302e1001e50d8a33144a28dc45e86330872086c0038b2c803b000c00e85b50c7a0074000800315a600ac0028001015a04b407980030cba2b4c017803105ce013c25286e50dce10e407580b91972121c1828ac115462ac4093803d00b100c60358a66805f28244bd8a33078628da00ec003005e001414d823f000206b405682750c7e18f40e4801c805f0004056812d005e199428e852b044a1792017c65f00560004056812d01e6000c002802f05ce1ba434c803102022e5404682cb018e09da018c001015a0d4a017c81d149a26245348a0914ae00e453340058002000c3ba8003000a16d4018863c805700ac0174031800a00040018233052a2f5c2da86410a42037412e81c50a0e02b413a878b15a6180c132823f035a00c40378a6a806300ac62a8707165a311c173859b091200c437285ab19721da43b58c791a9e1b4c04a845501061a32015c2d31366083c475400788561c1c62382e707020f3c1f74005800a001c015402f9312299c10888c88057000c11f8001035a02b4096851d04ea095c1d0801d98ee2cd45ee80310f321abc36981950135001e00080050cca089429580ad025a179428e4005800609d4015800105b208cc056812d0572069400281a301f6005400381c30a6202a411f81ad00a610fc06381c1080e087426a8b6d167a323c6048083005e122c0a58d130129001e32082c304ae17cc0b980488007000c00080ad025a068410f85f900860d240ac4003800e000c504801d0002015c1ab803514d100760038003131229345338a090002042400e833115ee29aa00eca6714d2282400080ad025a03cc40e803914ad000e003800313c2271401b800100ae0d5c00e4037938a25cc4fc87ed000202b409680f3078627f419889fb007227aa001c00716f6000402d8007009a0004056812d01e60aec1988b1700d2012c01b86330786033c0014069936e35044bd403780020bd4198803715810136026800700022dec02dc2250a5602b4096864103a603cc02d404d800202b409680f3000e2dec02686410b4a093437386e90d9a19d45838a33146a289445e84d109f901360008007015a04b40088ce9009a0a640348001000e02b4096801119d2163414c807300ee2b043328193136d01de21d8531066a01dc206876507f60cac2ef407788760c84200842307920d0c64a4073800202b40968ce904ea036407081c502ea01cc0ca817f11b501ce2268379081a0a1426a8c7e80d32e542038b9e800f001c0008057000e0004112852b015a04b41ab851d03a6010c04c405b8b4a050c15d829105c5001e02d800700d201be526898914ce0004056812d01e614ec3888ccb0f1204040858487060a297c2f48b4b14ae00f45214069800e016c00080ad025a03cc132806913f226cc001c2bb110a0b5421c86030c66093458b80bf0f221b943738ab7020e040c29f8cb9196a025c3478645064202ec0f08a83063608b427a85d300ee000a034c2d50872190c1e1899d12e60aec1268b17017e06f437381010bd2121c1828b4b022200f40fd405b800e013452686431312299c388878f0d521e3433b853b14d2199431f85071a06332c34782a914be040405c80b4809b01341e1807a809b27e455f85cf04c61b940a78ab6800f001c02681f714d5013616381f713fa26dc56082bb04260b7c3728cb9163606f42f48037858e27f415d89b704260b7c3738305090e2a8c00080ad025a03cc13a8ab1007a07ec2018b4b0c0200dc5f9403d84b200f2003c00714d62624168843f149a0004056812d005603cc2c682751b42013452f4007800202b400082c7000e2b0c55f8aa113f626d421f82131b1e1b9465c8b1b157205942b08553025a09d4026c04d00b6010c07f860102fa34b202dc1d3039614c415b8052800f001c21d805b153e2a8c4f0899d151e084c2fa82ac80b704b4079800708760b1c00082750b1a013402d8143008603fc3008d2d02fa27f455882bb049a16a4148405b8002074c0e58531056e014c0a489b71582084c0db40538cca18dc2fa855504e501360968011053a065433282d90ac217d42ac81f1037635d4024804309b20742003c12d01e6138455d89ad156e27cc54b843f04262a9c2d484f1009900060038001002f14a459b40139a1616c42dc8529022e0ca412a82c2801f1cb400a400d8dca1fc2000c001000e2ff400680070002004c2d7800d12be001c000801312c2340c00789548027257c0548317124a0a9c4aa400d800e00045fe800d002628245348017006b12dc53540178002001c18b8a5f14ae0c9405c854d05d5004e0068a69000e00040548a6b1a06) (q (ReplayFast.packedGroup 6 0x9c0a288c48043004c00f800d004600fc0198529000e1e84008833f19e6295411c80288027004c0108023007e006c00cc10514a9004e0108019004600fc009801b14a9004e011803f015e007c16a8003084e004c01d877702de14dc05c801784aa005a00cc003000e008c01f82d7008202bc00f80230cca00fc003863d0c7e04b42d283bf0eaa14bc0798019047600a452c8a5b125e11b4462402980060b5c218800706160eac3994021803e043c010813f084e2812010c01f004600fc001802114b200c40858751015e332c1de8537147e09540648ce1002d0086024801f804600fc057812d01e610cc00d8ce705f62974213830b060e007a00bc7310141003e07c803c8007003c00b82d50042057c00184270036268a001c2d5004210cc0af801b00060a0c4c340218006208c58b84271309005e00780230006057c00d898f162e26c2008c0af0a522c7c019812d1a1600440228755077e0194010834e801f00a4007801702bd003e007815f005e00e400d804313d200ac4fa404388660aec228861f091900e6017815f003629840158a54805f00bc09f8b170216109c665853b13d900be011813f1b46109c354878f005d00a6007802902be02bc0118043008e00e44fb404782be02bc219802303b61bb4334830b00722aaa021c15f015e008c5328039811204b2014c02300722c5c01489f08073008c52e8029884e00a2011c039001e008c0af404182ae087c076403d884e22241e380ca807303dc0af40358b4a1c12016c0b10a6607f2006c02d001a001c0af803513aa340c01989d2806b057c019815f000e00d45df80b703ad00d60068007027e109c68189ee801b00b40af803302be14a458f864105f616940068031162e2972018cb171a06296a016c7d502bd0016002805c801f08fc00740278b8a3042012c025165e06cc0d84025981606bc632401f94ba350c5324015858e0af41b2400d884e22241e3864c800f0034003823f001e0b6c11a815f0bb6068410f80b1008600c40e7861100820052003c15f001a08fc00781a10c6a0034003815e801b00340af401380762c543bb8d67037d00360128013003e08fc007800d006a109c5fe87d5156900360128013003e08fc007833f004e2ff421382c712a2342c15e825104ae350451482d717c200344514027847e003c00f8035004b004c00f80250faa2ff453840258026007c012842717fa296a009c02d0866007c11f800f004e0cfc07984e110ce04040848035084e1f546858a2b1556095c0094035806a0a8a013c02d003e08fc007833f004e109c3ea8a5c804f10cc34884450e6a0c1407987d51a16009c5078a5d0b4a16c4128825705ae073439e8269051617dc532402d803e08fc007874b067e03ec01c8427015612dc681802d144500e616a8777006b02e401a4025867e03ec3a582d50c8608fc00781bf0eee2c5408080b90b7a34e400a8025005a00f2012c2d702da161200fc15f003e009c11f800f0b6a190428f80f50f160cfc07980fb007200f40238883009628ac4908a23004a11d2025c2c70866109c18588230e7e0f64491403d807a281c5028a0f0093109c09f403d95e21a4435484270f1e29542618a5c807310cc3a58cdd003200e4024803d110501263a58047009228ac49082f303061b92024c433084e0c2c15187330e7e02e43778d3905e60054494832f012d011e219803d8212219a01cc43300722814507830b03061cca01cc43302122bc465c873306162974665853706e60cac21d80cd0769009665d82f2803f057c01e823f001e010c1be801f0e9602bc19f827d018a05b402380e1007210342798ca3161200941a38caa80730ccc0248407004b2d045b78b09004a00e412982668093155c038404782da03140a8840d19862d045b78c3f010613cc65584ab030a0c7a00fc03d003e101c030401f847e003c021833f04fa031400f4043834e03040524041818a08da01ec23f001e03dc332402788ba117c0134039830e01b40bf4035844614a468585b90b62045c12a83950b2a12fc0454031843e06840a6402f94b210d452e400f801e000c0af833f01e60b44217810b10bd003e0af8017001d00b61b9843b17ce14a46af83971a1600b469680410b62063402f8085002900ae2138616801f000c00780b702bd007e21d8712801f003c015815f0866007c4ab8aa904160e4a00fc2d10866084c59b8393129a013c0cd861b057a288c05f83c30dca08cc0808aab0d86007a015c2d1086624c4530819b02be083459b8a55084e0c2c0df86910e6604045038cb50d8608cc3a38a65003f10fc02a810c801f006c00f4003800625a403a833f01e6138404489708007000c5fe815f00060cfc2b686f107c600ac213800e805726144d388ff05e61b940448cb918f2268a007c4330ada1a44222873f0dde003c11982950619003e01789788007057c007802b016e1f541638d0b0a5202bc19f874f073603ec128825702b60ddc1ba8d0f04ee000c16182dd09ca05cc5ec84331132228c188402b801e10cc0158d0b0b4a2614185833f163e1cd407982fb0705003e0af80b70062048428f86650c7a022c19f8257006a0b1c0074037843200da007c43301f61d2c057800f061626ac4d48d030112268a007c4330e661cfc65c8cb50dde112c63c8af1026a040401780b9001e16f42fb86451361) (ReplayFast.packedGroup 4 0x4011803f015e00140038003005a05540048223001a14a40198011080e00944894009804600fc001802d00120014003800b0592003c009842713da1954372801b197231e44f44013802a0022007c023007e000c0168005000e2444213813f0036244a005c02313fe24640eb803713e100260028007003a001c0028023007e275409f801b139900160018023007e002c1108433001e0aec29286ed0cd20c2c1638daf01722c5c00380af0446038c009801f129a001400488dc801710cc00782bb0a4a1bb4334830b058e36bc05c81ed162e008c01f800b0f2214dc00b80511445005e00782bb0a4a1b9465a843300161adc2de87910a6e006400182c71b5e02e405f81010e5605bc00b401f801e10cc15d87910a6e008c01f82c7176236ba00bc023007e02bc00b8002801710cc00782bb0a4a1bb4334830b0dce1b3435f82c71b5e02e40f68023007e000c5598a2b11c602bc005895301e204b428380f3006a190200cc433001e0aec1638daf0172001c011803f0cca004c3c8853700a2101c14e8c828027008c007843305761494376866906162c5c01f801b1555003e00980210006008c01f8221003e001c685803302aa003c011803f00220062007c0070eaa169401183dd001e1be4203892f14b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23491 : (runProg 6 (evenMask 217) (s23491,get4 s23491 0) p23491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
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
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  intro h12 h14 h15 h28 h44 h64 h72 h76 h78 h80 h84 h103 h104 h106 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s23491 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4494 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1198,(R Z5653 u96 96),Z1198,Z1198⟩,⟨Z2241,(R Z7542 u104 104),Z2241,Z2241⟩,Z3050⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z4691,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1394,Z5776,Z1394,Z1394⟩,⟨(R u49 Z2525 49),(R (R Z7714 u28 28) u44 44),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3353⟩,⟨⟨Z512,Z5425,Z512,Z512⟩,⟨Z1730,(R Z6849 u44 44),Z1730,Z1730⟩,(R u113 Z2719 113),Z3647⟩,⟨⟨Z993,(R Z5532 u96 96),Z993,Z993⟩,⟨Z1931,(R Z7239 u28 28),Z1931,Z1931⟩,Z2868,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4535 u96 96) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1231,Z5679,Z1231,Z1231⟩,⟨(R u109 Z2319 109),(R Z7567 u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3090⟩,⟨⟨(R u72 Z277 72),(R Z5318 u84 84),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u29 Z1469 29),(R Z5808 u112 112),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2574,(R (R Z7798 u44 44) u104 104),Z2574,Z2574⟩,Z3460⟩,⟨⟨(R u12 Z567 12),(R Z5447 u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u103 Z1796 103),Z6950,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u126 Z2769 126),Z3715⟩,⟨⟨(R u93 Z1070 93),Z5558,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2016 103),(R Z7347 u28 28),(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u113 Z2928 113),(R (R Z4272 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4588,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1316,(R Z5711 u96 96),Z1316,Z1316⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7622 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u72 Z329 72),(R (R Z5363 u84 84) u96 96),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1553,(R Z5865 u112 112),Z1553,Z1553⟩,(R u113 Z2612 113),Z3530⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5474 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1830,(R (R Z7021 u44 44) u64 64),Z1830,Z1830⟩,(R Z2810 u39 39),Z3767⟩,⟨⟨Z1125,(R Z5591 u106 106),Z1125,Z1125⟩,⟨(R (R Z2055 u8 8) u39 39),Z7503,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,Z3003,Z4322⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4650 u106 106),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1358 u94 94),(R Z5739 u96 96),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u113 Z2508 113),(R (R Z7666 u64 64) u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3295⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R (R Z5399 u84 84) u106 106),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6817 u64 64),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2654,Z3593⟩,⟨⟨Z954,(R Z5502 u112 112),Z954,Z954⟩,⟨Z1864,Z7093,Z1864,Z1864⟩,Z2835,Z3826⟩,⟨⟨Z1164,(R Z5620 u112 112),Z1164,Z1164⟩,⟨(R Z2211 u44 44),(R Z7523 u104 104),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3031,Z4386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4514 u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1202,(R (R Z5658 u96 96) u112 112),Z1202,Z1202⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z7546 u44 44),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,(R (R (R Z3077 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4696 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1407,Z5785,Z1407,Z1407⟩,⟨(R u49 Z2530 49),(R Z7734 u44 44),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3375⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5431,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨Z1737,(R (R Z6868 u44 44) u64 64),Z1737,Z1737⟩,Z2737,Z3671⟩,⟨⟨Z1001,(R (R Z5537 u96 96) u112 112),Z1001,Z1001⟩,⟨Z1943,Z7308,Z1943,Z1943⟩,Z2875,Z3882⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4540 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,(R Z5690 u106 106),Z1254,Z1254⟩,⟨(R u45 Z2331 45),Z7574,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3094⟩,⟨⟨(R u72 Z285 72),(R Z5323 u84 84),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u29 Z1474 29),(R Z5839 u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2578 49),(R (R Z7817 u64 64) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3465⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z5453,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨Z1800,(R Z6958 u64 64),Z1800,Z1800⟩,(R u126 Z2774 126),Z3733⟩,⟨⟨(R u93 Z1083 93),(R Z5569 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2023 103),(R Z7387 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2962,(R (R Z4286 u84 84) u106 106)⟩⟩,⟨⟨⟨Z88,Z4598,Z88,Z88⟩,⟨(R Z1333 u28 28),(R (R Z5718 u96 96) u106 106),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7635 u28 28) u104 104),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3237⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R (R Z5368 u84 84) u96 96) u112 112),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 Z1557 29),(R (R Z6603 u44 44) u104 104),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2616 113),Z3545⟩,⟨⟨Z906,Z5478,Z906,Z906⟩,⟨(R Z1839 u44 44),Z7054,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u103 Z2819 103),Z3794⟩,⟨⟨Z1140,(R Z5598 u96 96),Z1140,Z1140⟩,⟨(R u109 Z2121 109),Z7508,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3007,Z4347⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4659 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1380,(R (R Z5744 u96 96) u112 112),Z1380,Z1380⟩,⟨(R u113 Z2512 113),(R Z7670 u44 44),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3319⟩,⟨⟨(R Z429 u13 13),(R Z5407 u84 84),(R Z429 u13 13),(R Z429 u13 13)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6822 u44 44),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2671,Z3616⟩,⟨⟨Z960,(R Z5510 u96 96),Z960,Z960⟩,⟨(R Z1869 u104 104),(R (R Z7127 u28 28) u64 64),(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2846,Z3842⟩,⟨⟨Z1175,(R Z5632 u106 106),Z1175,Z1175⟩,⟨Z2219,Z7528,Z2219,Z2219⟩,Z3035,(R Z4427 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4527 u96 96) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1208,Z5666,Z1208,Z1208⟩,⟨(R u45 Z2298 45),(R Z7550 u44 44),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3081⟩,⟨⟨Z257,(R Z4707 u112 112),Z257,Z257⟩,⟨Z1411,(R Z5798 u106 106),Z1411,Z1411⟩,⟨(R u113 Z2551 113),(R Z7749 u44 44),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3390⟩,⟨⟨(R u15 Z531 15),(R Z5436 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1761,(R Z6880 u64 64),Z1761,Z1761⟩,Z2747,Z3689⟩,⟨⟨(R Z1010 u28 28),Z5542,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1949,(R Z7313 u44 44),Z1949,Z1949⟩,Z2884,Z3886⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4551 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1267 29),Z5697,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u45 Z2385 45),(R Z7582 u28 28),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3098⟩,⟨⟨(R u72 Z289 72),(R Z5339 u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5846 u106 106) u112 112),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u49 Z2588 49),Z3498⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),(R Z5458 u96 96),(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨Z1815,(R Z6981 u64 64),Z1815,Z1815⟩,(R u126 Z2778 126),Z3756⟩,⟨⟨Z1108,Z5576,Z1108,Z1108⟩,⟨(R (R u103 Z2027 103) u104 104),Z7492,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R u126 Z2979 126),(R (R Z4295 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4602 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1343,(R Z5722 u96 96),Z1343,Z1343⟩,⟨(R u49 Z2492 49),(R Z7639 u28 28),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3247⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5376 u84 84),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z6795 u28 28),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,Z2646,Z3569⟩,⟨⟨Z929,(R Z5491 u106 106),Z929,Z929⟩,⟨Z1847,Z7085,Z1847,Z1847⟩,(R u103 Z2823 103),Z3801⟩,⟨⟨(R Z1146 u94 94),(R Z5604 u96 96),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2156,(R Z7512 u28 28),Z2156,Z2156⟩,Z3022,(R Z4352 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4671 u106 106),Z139,Z139⟩,⟨(R Z1384 u28 28),(R Z5751 u96 96),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u113 Z2516 113),(R Z7688 u28 28),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3325⟩,⟨⟨(R Z455 u77 77),(R Z5414 u84 84),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6829 u28 28),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2678 u84 84),Z3620⟩,⟨⟨Z981,Z5515,Z981,Z981⟩,⟨(R u45 Z1880 45),(R Z7169 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2856,Z3854⟩,⟨⟨Z1181,(R Z5637 u106 106),Z1181,Z1181⟩,⟨Z2224,Z7533,Z2224,Z2224⟩,Z3042,(R Z4452 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4531 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1216,Z5674,Z1216,Z1216⟩,⟨(R u45 Z2304 45),Z7555,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3085⟩,⟨⟨(R Z270 u8 8),(R Z5313 u84 84),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1462 u76 76) u96 96),Z5803,(R (R Z1462 u76 76) u96 96),(R (R Z1462 u76 76) u96 96)⟩,⟨(R u113 Z2555 113),(R (R Z7769 u44 44) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3434⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z5442,(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R Z1787 u39 39),Z6946,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u126 Z2762 126),Z3708⟩,⟨⟨Z1042,(R Z5552 u106 106),Z1042,Z1042⟩,⟨(R (R Z1972 u104 104) u110 110),Z7337,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R Z2891 u104 104),(R Z4260 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4568,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1292 93),Z5704,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),(R Z7612 u44 44),(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨Z300,(R (R Z5356 u84 84) u106 106),Z300,Z300⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R Z5854 u112 112),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R u113 Z2602 113),Z3505⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5467,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1822,(R (R Z7009 u44 44) u104 104),Z1822,Z1822⟩,Z2791,Z3761⟩,⟨⟨Z1117,Z5583,Z1117,Z1117⟩,⟨Z2042,Z7496,Z2042,Z2042⟩,(R u126 Z2990 126),(R Z4310 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4612,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1353,(R (R Z5734 u96 96) u106 106),Z1353,Z1353⟩,⟨(R u49 Z2503 49),(R Z7645 u44 44),(R u49 Z2503 49),(R u49 Z2503 49)⟩,(R Z3261 u125 125)⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5384 u84 84),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1592 93),Z6806,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2650,Z3575⟩,⟨⟨(R Z933 u84 84),Z5496,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1854,Z7089,Z1854,Z1854⟩,(R u103 Z2830 103),Z3821⟩,⟨⟨Z1155,Z5613,Z1155,Z1155⟩,⟨(R Z2160 u44 44),(R Z7516 u28 28),(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3026,Z4367⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4679,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1390,Z5760,Z1390,Z1390⟩,⟨(R u113 Z2521 113),(R Z7699 u28 28),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3339⟩,⟨⟨(R u12 Z475 12),(R Z5420 u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6838 u28 28) u64 64),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2705,Z3639⟩,⟨⟨(R Z985 u84 84),(R Z5521 u96 96),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z7207 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R Z2864 u64 64),Z3860⟩,⟨⟨Z1192,(R Z5643 u112 112),Z1192,Z1192⟩,⟨Z2237,(R Z7538 u64 64),Z2237,Z2237⟩,Z3046,(R Z4472 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4495 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1199,(R Z5654 u96 96),Z1199,Z1199⟩,⟨Z2276,(R Z7543 u104 104),Z2276,Z2276⟩,Z3052⟩,⟨⟨(R u1 Z195 1),Z4692,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1395,(R Z5779 u112 112),Z1395,Z1395⟩,⟨(R u49 Z2526 49),(R (R (R Z7717 u28 28) u44 44) u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3357⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R Z5426 u112 112),(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1734,(R (R Z6856 u44 44) u104 104),Z1734,Z1734⟩,(R u113 Z2720 113),Z3649⟩,⟨⟨Z995,(R Z5533 u96 96),Z995,Z995⟩,⟨Z1936,(R (R Z7240 u28 28) u104 104),Z1936,Z1936⟩,Z2870,Z3875⟩⟩,⟨⟨⟨Z35,(R (R Z4536 u96 96) u112 112),Z35,Z35⟩,⟨(R u72 Z1237 72),(R Z5687 u106 106),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2322 109),(R Z7570 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3091⟩,⟨⟨(R u78 Z281 78),(R (R Z5320 u84 84) u106 106),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1470 29),(R Z5810 u112 112),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2575,(R (R (R Z7802 u44 44) u64 64) u104 104),Z2575,Z2575⟩,Z3462⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z5448,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u103 Z1797 103),(R Z6951 u104 104),(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u126 Z2771 126),Z3716⟩,⟨⟨(R u93 Z1076 93),(R Z5566 u106 106),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2019 103),(R (R Z7352 u28 28) u64 64),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R Z2942 u125 125),(R Z4274 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4594 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1328 u28 28),(R (R Z5712 u96 96) u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7626 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3211⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R Z5364 u84 84) u96 96),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1554 29),(R Z5867 u112 112),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2613 113),Z3536⟩,⟨⟨Z883,Z5475,Z883,Z883⟩,⟨Z1831,(R Z7033 u64 64),Z1831,Z1831⟩,(R u103 Z2816 103),Z3773⟩,⟨⟨Z1128,Z5592,Z1128,Z1128⟩,⟨(R Z2056 u8 8),(R Z7504 u104 104),(R Z2056 u8 8),(R Z2056 u8 8)⟩,Z3004,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4651 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1359 u94 94),(R Z5740 u96 96),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u113 Z2509 113),(R Z7667 u44 44),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R u126 Z3301 126)⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R (R Z5402 u84 84) u106 106),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6818 u28 28),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2659,Z3613⟩,⟨⟨Z957,Z5505,Z957,Z957⟩,⟨(R Z1865 u104 104),(R Z7094 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2840,Z3827⟩,⟨⟨Z1167,Z5621,Z1167,Z1167⟩,⟨(R Z2212 u44 44),(R Z7524 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3032,(R Z4403 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4518 u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1203,(R Z5659 u96 96),Z1203,Z1203⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7547 u44 44),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,(R (R (R Z3078 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z233 65),(R Z4698 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1408,Z5787,Z1408,Z1408⟩,⟨(R u49 Z2532 49),(R (R Z7741 u44 44) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3382⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R Z5432 u96 96),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1751,Z6871,Z1751,Z1751⟩,Z2738,Z3672⟩,⟨⟨Z1002,(R Z5538 u96 96),Z1002,Z1002⟩,⟨Z1945,Z7310,Z1945,Z1945⟩,Z2877,Z3883⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4542 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1255 29),(R Z5692 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2334 45),Z7576,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3095⟩,⟨⟨(R u72 Z286 72),(R (R Z5329 u84 84) u96 96),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u29 Z1476 29),(R Z5842 u106 106),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u49 Z2579 49),(R (R Z7822 u44 44) u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3467⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5454 u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u103 Z1808 103),(R Z6970 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u126 Z2775 126),Z3735⟩,⟨⟨Z1091,(R Z5571 u106 106),Z1091,Z1091⟩,⟨(R (R u103 Z2024 103) u104 104),Z7489,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,(R Z2968 u62 62),(R Z4290 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4599,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1336,(R Z5719 u96 96),Z1336,Z1336⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R Z7636 u28 28) u44 44),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3242⟩,⟨⟨(R u103 Z342 103),(R (R Z5369 u84 84) u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 Z1564 29),(R Z6730 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2617 113),Z3563⟩,⟨⟨Z908,Z5480,Z908,Z908⟩,⟨(R Z1840 u44 44),Z7082,(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2820,Z3797⟩,⟨⟨(R Z1142 u94 94),(R (R Z5601 u96 96) u106 106),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u109 Z2122 109),Z7509,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3008,(R Z4349 u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4662 u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1381 u28 28),(R (R Z5746 u96 96) u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u113 Z2513 113),(R (R Z7672 u44 44) u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3320⟩,⟨⟨(R u65 Z434 65),(R (R Z5408 u84 84) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6823,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2675,Z3617⟩,⟨⟨Z962,Z5511,Z962,Z962⟩,⟨(R Z1870 u104 104),(R (R Z7151 u64 64) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2847,Z3845⟩,⟨⟨Z1177,(R (R Z5633 u106 106) u112 112),Z1177,Z1177⟩,⟨Z2220,(R Z7530 u64 64),Z2220,Z2220⟩,Z3037,(R Z4443 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4528 u96 96) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1210,(R Z5667 u112 112),Z1210,Z1210⟩,⟨(R u45 Z2299 45),(R (R Z7551 u44 44) u64 64),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3082⟩,⟨⟨Z266,(R Z4708 u112 112),Z266,Z266⟩,⟨Z1412,(R Z5799 u106 106),Z1412,Z1412⟩,⟨(R u113 Z2552 113),(R (R Z7753 u44 44) u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3403⟩,⟨⟨Z554,Z5437,Z554,Z554⟩,⟨(R Z1762 u106 106),Z6887,(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2750,Z3690⟩,⟨⟨(R Z1011 u28 28),(R Z5546 u112 112),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1950,Z7314,Z1950,Z1950⟩,Z2888,(R Z4254 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4552 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1281 93),(R Z5698 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z7587 u28 28) u64 64),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u78 Z290 78),(R (R Z5347 u84 84) u112 112),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u93 Z1489 93),(R Z5849 u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u49 Z2589 49),Z3500⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R Z5459 u96 96) u112 112),(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨Z1818,(R (R Z6985 u28 28) u44 44),Z1818,Z1818⟩,(R u126 Z2780 126),Z3758⟩,⟨⟨Z1111,(R Z5577 u112 112),Z1111,Z1111⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z7493 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R u126 Z2983 126),(R (R Z4296 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4603 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1347,(R Z5724 u96 96),Z1347,Z1347⟩,⟨(R u49 Z2493 49),(R Z7640 u28 28),(R u49 Z2493 49),(R u49 Z2493 49)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u72 Z382 72),(R (R Z5377 u84 84) u112 112),(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u29 Z1568 29),(R Z6798 u104 104),(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2647,Z3570⟩,⟨⟨(R Z930 u84 84),(R Z5493 u106 106),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1848,Z7086,Z1848,Z1848⟩,(R u103 Z2827 103),Z3816⟩,⟨⟨(R Z1147 u94 94),(R Z5605 u96 96),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z2157 u44 44),(R Z7513 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3023,Z4354⟩⟩,⟨⟨⟨Z141,(R Z4674 u112 112),Z141,Z141⟩,⟨(R Z1385 u28 28),(R Z5754 u106 106),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u113 Z2517 113),(R (R Z7690 u28 28) u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3327⟩,⟨⟨Z459,(R Z5416 u84 84),Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6830 u28 28),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2679 u84 84),Z3632⟩,⟨⟨Z982,(R Z5516 u112 112),Z982,Z982⟩,⟨(R u109 (R u103 Z1899 103) 109),Z7203,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2859,Z3855⟩,⟨⟨Z1183,(R Z5638 u112 112),Z1183,Z1183⟩,⟨Z2225,Z7535,Z2225,Z2225⟩,Z3043,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4532 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1219,(R Z5675 u112 112),Z1219,Z1219⟩,⟨(R u45 Z2306 45),(R Z7556 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3087⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R Z5314 u84 84),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u96 96),Z5804,(R (R (R Z1464 u76 76) u84 84) u96 96),(R (R (R Z1464 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2556 113),(R (R Z7775 u64 64) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3436⟩,⟨⟨(R (R Z561 u76 76) u79 79),(R Z5443 u96 96),(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨(R Z1788 u39 39),Z6947,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2763,Z3710⟩,⟨⟨(R u29 Z1044 29),Z5553,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7343 u28 28),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u49 Z2895 49),(R Z4266 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4572 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1293 93),Z5706,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7614 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R u15 Z314 15),(R Z5357 u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u29 Z1501 29),(R Z5856 u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2603 113),Z3506⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5468 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1824,(R (R Z7015 u64 64) u104 104),Z1824,Z1824⟩,Z2796,Z3762⟩,⟨⟨Z1118,Z5585,Z1118,Z1118⟩,⟨Z2044,(R Z7500 u64 64),Z2044,Z2044⟩,(R Z2996 u106 106),(R Z4312 u84 84)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4618,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1354 u94 94),(R (R Z5735 u96 96) u106 106),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u49 Z2505 49),Z7647,(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3263 u125 125)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5385 u84 84) u112 112),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1594 93),(R Z6807 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2651,Z3577⟩,⟨⟨Z934,Z5498,Z934,Z934⟩,⟨Z1858,Z7090,Z1858,Z1858⟩,Z2831,Z3823⟩,⟨⟨Z1158,Z5616,Z1158,Z1158⟩,⟨(R Z2162 u44 44),(R Z7519 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3028,Z4374⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4680,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1391,(R Z5768 u106 106),Z1391,Z1391⟩,⟨Z2522,(R (R (R Z7705 u28 28) u44 44) u104 104),Z2522,Z2522⟩,Z3341⟩,⟨⟨(R u78 Z491 78),Z5421,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1712,(R Z6841 u44 44),Z1712,Z1712⟩,(R u113 Z2708 113),Z3642⟩,⟨⟨(R Z986 u84 84),(R Z5527 u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z7208 u44 44),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R Z2865 u64 64),Z3861⟩,⟨⟨Z1195,(R Z5644 u112 112),Z1195,Z1195⟩,⟨Z2238,(R (R Z7539 u44 44) u104 104),Z2238,Z2238⟩,Z3047,(R Z4487 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4496 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1200,(R (R Z5656 u96 96) u106 106),Z1200,Z1200⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z7544 u104 104),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,Z3054⟩,⟨⟨(R u65 Z221 65),(R Z4693 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1396,(R Z5780 u112 112),Z1396,Z1396⟩,⟨(R u49 Z2528 49),(R (R Z7722 u28 28) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3359⟩,⟨⟨(R u12 Z516 12),Z5427,(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1735,(R (R Z6862 u64 64) u104 104),Z1735,Z1735⟩,(R Z2731 u125 125),Z3651⟩,⟨⟨Z996,(R (R Z5535 u96 96) u106 106),Z996,Z996⟩,⟨Z1937,(R Z7242 u28 28),Z1937,Z1937⟩,Z2871,Z3880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4538 u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u72 Z1243 72),(R (R Z5688 u106 106) u112 112),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z7571 u44 44),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,Z3092⟩,⟨⟨(R u78 Z282 78),(R Z5321 u84 84),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1472 29),Z5813,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2576 49),(R (R Z7807 u64 64) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3463⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R Z5449 u112 112),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u103 Z1798 103),(R Z6952 u44 44),(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2772,Z3719⟩,⟨⟨(R u93 Z1077 93),(R (R Z5567 u106 106) u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2021 103),(R Z7377 u44 44),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2946,(R Z4276 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4595 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1329 u28 28),(R Z5713 u96 96),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7629 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u72 Z332 72),(R (R (R Z5366 u84 84) u96 96) u106 106),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1555 29),(R Z6451 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2614 113),Z3538⟩,⟨⟨Z894,(R Z5476 u112 112),Z894,Z894⟩,⟨Z1834,Z7039,Z1834,Z1834⟩,Z2817,Z3774⟩,⟨⟨Z1134,(R Z5593 u112 112),Z1134,Z1134⟩,⟨Z2083,(R Z7505 u44 44),Z2083,Z2083⟩,Z3005,(R Z4343 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4655 u106 106) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1360,(R Z5742 u96 96),Z1360,Z1360⟩,⟨(R u113 Z2510 113),(R Z7668 u44 44),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨Z406,(R (R Z5403 u84 84) u112 112),Z406,Z406⟩,⟨(R (R Z1630 u16 16) u64 64),Z6819,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2660,Z3614⟩,⟨⟨Z958,Z5507,Z958,Z958⟩,⟨(R Z1866 u104 104),(R Z7111 u44 44),(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2841,Z3829⟩,⟨⟨Z1170,Z5622,Z1170,Z1170⟩,⟨(R Z2214 u44 44),Z7525,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3033,(R Z4404 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4519 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1205,(R Z5660 u96 96),Z1205,Z1205⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z7548 u44 44),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,Z3079⟩,⟨⟨(R Z244 u77 77),(R Z4699 u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1409,(R Z5796 u106 106),Z1409,Z1409⟩,⟨(R u113 Z2549 113),(R (R Z7747 u64 64) u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3384⟩,⟨⟨(R u12 Z521 12),Z5433,(R u12 Z521 12),(R u12 Z521 12)⟩,⟨(R Z1759 u106 106),(R Z6873 u64 64),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2744,Z3675⟩,⟨⟨Z1005,(R Z5539 u96 96),Z1005,Z1005⟩,⟨Z1947,Z7311,Z1947,Z1947⟩,Z2879,Z3884⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4543 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1261 29),(R Z5693 u112 112),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2382,(R Z7577 u64 64),Z2382,Z2382⟩,Z3096⟩,⟨⟨(R u78 (R u72 Z287 72) 78),(R Z5334 u84 84),(R u78 (R u72 Z287 72) 78),(R u78 (R u72 Z287 72) 78)⟩,⟨(R u29 Z1477 29),(R (R Z5843 u106 106) u112 112),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2586 49),(R (R Z7829 u44 44) u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3489⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R Z5455 u96 96),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u103 Z1809 103),(R Z6971 u28 28),(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2776,Z3737⟩,⟨⟨Z1095,(R Z5572 u112 112),Z1095,Z1095⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z7490 u28 28),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,(R u126 Z2973 126),(R (R Z4293 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4600,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1337,(R (R Z5720 u96 96) u112 112),Z1337,Z1337⟩,⟨(R u49 Z2490 49),(R Z7637 u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3244⟩,⟨⟨(R u103 Z345 103),(R (R Z5370 u84 84) u96 96),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R Z6747 u64 64),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,Z2628,Z3564⟩,⟨⟨Z926,(R Z5488 u106 106),Z926,Z926⟩,⟨(R Z1843 u44 44),Z7083,(R Z1843 u44 44),(R Z1843 u44 44)⟩,(R u103 Z2821 103),Z3799⟩,⟨⟨(R Z1143 u94 94),(R Z5602 u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2133 u106 106),Z7510,(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3009,(R Z4350 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4663 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1382 u28 28),(R Z5747 u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u113 Z2514 113),(R Z7677 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3321⟩,⟨⟨(R u65 Z440 65),(R (R Z5409 u84 84) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6824,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2676 u84 84),Z3618⟩,⟨⟨Z979,Z5512,Z979,Z979⟩,⟨Z1871,(R Z7152 u44 44),Z1871,Z1871⟩,Z2850,Z3850⟩,⟨⟨Z1179,(R Z5634 u106 106),Z1179,Z1179⟩,⟨Z2222,(R Z7531 u104 104),Z2222,Z2222⟩,Z3038,(R Z4449 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4529 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1212,Z5668,Z1212,Z1212⟩,⟨(R u45 Z2302 45),Z7553,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3083⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z4719,(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨Z1443,(R Z5801 u106 106),Z1443,Z1443⟩,⟨(R u113 Z2553 113),(R Z7758 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3432⟩,⟨⟨Z558,(R Z5438 u112 112),Z558,Z558⟩,⟨(R Z1763 u106 106),Z6918,(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2753,Z3691⟩,⟨⟨Z1012,Z5547,Z1012,Z1012⟩,⟨Z1969,Z7316,Z1969,Z1969⟩,(R Z2889 u104 104),(R Z4256 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4563 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1286 93),(R Z5699 u112 112),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2394 45),(R Z7606 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u78 Z291 78),(R Z5348 u84 84),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u93 Z1490 93),(R Z5851 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2590 49),Z3501⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),(R Z5461 u96 96),(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1819,(R (R Z6991 u28 28) u64 64),Z1819,Z1819⟩,Z2783,Z3759⟩,⟨⟨Z1114,(R Z5578 u112 112),Z1114,Z1114⟩,⟨(R u103 Z2029 103),(R Z7494 u44 44),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u126 Z2985 126),(R Z4297 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4604 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1348,(R (R Z5732 u96 96) u106 106),Z1348,Z1348⟩,⟨(R u49 Z2496 49),(R Z7641 u28 28),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5379 u84 84),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R Z6799 u44 44),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,Z2648,Z3572⟩,⟨⟨(R Z931 u84 84),(R Z5494 u112 112),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1852,(R Z7087 u104 104),Z1852,Z1852⟩,Z2828,Z3818⟩,⟨⟨Z1148,(R Z5607 u96 96),Z1148,Z1148⟩,⟨(R Z2158 u44 44),(R (R Z7514 u28 28) u104 104),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3024,Z4358⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4675 u112 112),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1388,(R Z5756 u112 112),Z1388,Z1388⟩,⟨(R u113 Z2518 113),(R Z7691 u28 28),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3333⟩,⟨⟨(R u12 Z463 12),Z5418,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6833 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2680 u84 84),Z3633⟩,⟨⟨(R Z983 u84 84),Z5517,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u109 Z1905 109),(R Z7204 u28 28),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R Z2861 u64 64),Z3856⟩,⟨⟨Z1187,Z5639,Z1187,Z1187⟩,⟨Z2235,Z7536,Z2235,Z2235⟩,Z3044,(R Z4470 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4533 u96 96) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1226 u8 8),Z5676,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7560 u64 64),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3088⟩,⟨⟨(R u78 (R u72 Z275 72) 78),(R Z5315 u84 84),(R u78 (R u72 Z275 72) 78),(R u78 (R u72 Z275 72) 78)⟩,⟨(R (R (R Z1465 u76 76) u84 84) u96 96),Z5806,(R (R (R Z1465 u76 76) u84 84) u96 96),(R (R (R Z1465 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2557 113),(R Z7776 u44 44),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3437⟩,⟨⟨(R Z562 u76 76),Z5444,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1789,(R Z6948 u28 28),Z1789,Z1789⟩,Z2764,Z3712⟩,⟨⟨(R u29 Z1050 29),(R Z5554 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z7345 u28 28) u104 104),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u113 Z2921 113),(R (R Z4270 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4580,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1304,(R Z5708 u96 96),Z1304,Z1304⟩,⟨(R u109 Z2420 109),(R Z7615 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u15 Z317 15),(R (R Z5358 u84 84) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u29 Z1502 29),Z5859,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2604 113),Z3512⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5469,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1825,(R Z7016 u44 44),Z1825,Z1825⟩,Z2802,Z3763⟩,⟨⟨Z1119,Z5588,Z1119,Z1119⟩,⟨Z2047,(R Z7501 u28 28),Z2047,Z2047⟩,Z2999,Z4314⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1355 u94 94),(R (R Z5737 u96 96) u106 106),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u113 Z2506 113),(R Z7651 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R u126 Z3291 126)⟩,⟨⟨(R u72 Z391 72),(R (R Z5397 u84 84) u106 106),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6810 u104 104),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2652,Z3589⟩,⟨⟨Z936,(R Z5499 u112 112),Z936,Z936⟩,⟨Z1859,Z7091,Z1859,Z1859⟩,(R u103 Z2832 103),Z3824⟩,⟨⟨Z1160,(R Z5618 u106 106),Z1160,Z1160⟩,⟨Z2189,(R (R Z7521 u28 28) u64 64),Z2189,Z2189⟩,Z3029,(R Z4378 u96 96)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4682,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1392,(R Z5774 u112 112),Z1392,Z1392⟩,⟨(R u49 Z2523 49),(R (R (R Z7711 u28 28) u64 64) u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3351⟩,⟨⟨(R u78 Z502 78),Z5422,(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1723,Z6842,Z1723,Z1723⟩,(R u113 Z2713 113),Z3644⟩,⟨⟨Z990,Z5528,Z990,Z990⟩,⟨Z1924,(R Z7227 u28 28),Z1924,Z1924⟩,(R Z2866 u64 64),Z3864⟩,⟨⟨Z1196,(R Z5646 u112 112),Z1196,Z1196⟩,⟨Z2239,(R Z7540 u104 104),Z2239,Z2239⟩,Z3048,Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4513 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1201,(R Z5657 u96 96),Z1201,Z1201⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R Z7545 u64 64) u104 104),(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,(R (R (R Z3075 u28 28) u44 44) u64 64)⟩,⟨⟨(R u65 Z226 65),(R Z4695 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1406,(R Z5782 u112 112),Z1406,Z1406⟩,⟨(R u49 Z2529 49),(R (R Z7729 u28 28) u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3373⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5430,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1736,(R Z6863 u44 44),Z1736,Z1736⟩,Z2734,Z3656⟩,⟨⟨Z999,(R Z5536 u96 96),Z999,Z999⟩,⟨Z1940,Z7307,Z1940,Z1940⟩,Z2873,Z3881⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4539 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1249 u84 84) u96 96),(R Z5689 u106 106),(R (R Z1249 u84 84) u96 96),(R (R Z1249 u84 84) u96 96)⟩,⟨(R u45 Z2330 45),Z7572,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3093⟩,⟨⟨(R u78 (R u72 Z284 72) 78),(R (R Z5322 u84 84) u112 112),(R u78 (R u72 Z284 72) 78),(R u78 (R u72 Z284 72) 78)⟩,⟨(R u29 Z1473 29),(R (R Z5838 u106 106) u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2577 49),(R (R Z7814 u64 64) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3464⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z5450,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨Z1799,Z6953,Z1799,Z1799⟩,Z2773,Z3724⟩,⟨⟨(R u93 Z1082 93),(R Z5568 u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2022 103),(R (R Z7382 u44 44) u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2949,(R Z4278 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4596 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1330 u28 28),(R Z5716 u96 96),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7633 u28 28),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R (R Z5367 u84 84) u96 96),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 (R u15 Z1556 15) 29),(R Z6567 u64 64),(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u113 Z2615 113),Z3540⟩,⟨⟨Z901,Z5477,Z901,Z901⟩,⟨Z1837,(R Z7042 u28 28),Z1837,Z1837⟩,Z2818,Z3793⟩,⟨⟨Z1137,Z5597,Z1137,Z1137⟩,⟨(R u45 Z2084 45),Z7506,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3006,Z4346⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4656 u106 106) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1376,(R (R Z5743 u96 96) u112 112),Z1376,Z1376⟩,⟨(R u113 Z2511 113),(R Z7669 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3317⟩,⟨⟨(R u1 Z408 1),(R Z5404 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z6821 u104 104),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2666,Z3615⟩,⟨⟨Z959,Z5509,Z959,Z959⟩,⟨(R Z1867 u104 104),Z7116,(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2843,Z3830⟩,⟨⟨Z1172,Z5624,Z1172,Z1172⟩,⟨Z2217,Z7527,Z2217,Z2217⟩,Z3034,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4526 u96 96) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1206,(R Z5662 u96 96),Z1206,Z1206⟩,⟨(R u45 Z2297 45),(R Z7549 u44 44),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3080⟩,⟨⟨Z247,(R Z4700 u112 112),Z247,Z247⟩,⟨Z1410,(R (R Z5797 u106 106) u112 112),Z1410,Z1410⟩,⟨(R u113 Z2550 113),(R Z7748 u44 44),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3385⟩,⟨⟨(R u12 Z522 12),Z5434,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R Z1760 u106 106),(R Z6877 u64 64),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2746,Z3679⟩,⟨⟨Z1008,(R Z5541 u96 96),Z1008,Z1008⟩,⟨Z1948,(R Z7312 u104 104),Z1948,Z1948⟩,Z2881,Z3885⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4550 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1266 29),Z5694,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u45 Z2383 45),(R (R Z7581 u28 28) u44 44),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3097⟩,⟨⟨(R u78 (R u72 Z288 72) 78),(R (R Z5335 u84 84) u112 112),(R u78 (R u72 Z288 72) 78),(R u78 (R u72 Z288 72) 78)⟩,⟨(R u29 Z1481 29),(R (R Z5844 u106 106) u112 112),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u49 Z2587 49),Z3491⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R Z5457 u96 96) u106 106),(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨Z1811,(R Z6975 u44 44),Z1811,Z1811⟩,(R u126 Z2777 126),Z3741⟩,⟨⟨Z1107,Z5573,Z1107,Z1107⟩,⟨(R (R u103 Z2026 103) u104 104),Z7491,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z2976,(R (R Z4294 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4601 u112 112),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1341,(R Z5721 u96 96),Z1341,Z1341⟩,⟨(R u49 Z2491 49),(R Z7638 u28 28),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3246⟩,⟨⟨(R u72 Z380 72),(R (R Z5372 u84 84) u96 96),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u29 Z1566 29),Z6794,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2645,Z3566⟩,⟨⟨Z927,(R (R Z5489 u106 106) u112 112),Z927,Z927⟩,⟨Z1846,(R Z7084 u28 28),Z1846,Z1846⟩,Z2822,Z3800⟩,⟨⟨(R Z1145 u94 94),(R (R Z5603 u96 96) u112 112),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2144,(R Z7511 u64 64),Z2144,Z2144⟩,Z3018,(R Z4351 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4670 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1383 u28 28),(R Z5749 u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u113 Z2515 113),Z7683,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3323⟩,⟨⟨(R u65 Z441 65),(R (R Z5411 u84 84) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6828 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2677 u84 84),Z3619⟩,⟨⟨Z980,(R Z5514 u106 106),Z980,Z980⟩,⟨(R u45 Z1879 45),(R (R Z7157 u44 44) u64 64),(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2853,Z3852⟩,⟨⟨Z1180,(R Z5635 u106 106),Z1180,Z1180⟩,⟨Z2223,(R Z7532 u44 44),Z2223,Z2223⟩,Z3041,(R Z4451 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4530 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1214,(R Z5673 u106 106),Z1214,Z1214⟩,⟨(R u45 Z2303 45),Z7554,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3084⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z4720,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),(R Z5802 u112 112),(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2554 113),(R Z7765 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3433⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z5439,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1765,(R Z6921 u28 28),Z1765,Z1765⟩,Z2757,Z3707⟩,⟨⟨(R Z1015 u28 28),Z5548,(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R (R Z1971 u104 104) u110 110),Z7320,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R Z2890 u104 104),(R Z4258 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4565,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1287 93),(R Z5701 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R Z7611 u64 64) u104 104),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u78 Z293 78),(R (R Z5352 u84 84) u96 96),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1493 93),(R Z5853 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2591 49),Z3503⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5463 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1821,(R Z6994 u44 44),Z1821,Z1821⟩,Z2787,Z3760⟩,⟨⟨Z1116,(R Z5580 u112 112),Z1116,Z1116⟩,⟨Z2041,Z7495,Z2041,Z2041⟩,Z2987,(R Z4298 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4610,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1349,(R (R (R Z5733 u96 96) u106 106) u112 112),Z1349,Z1349⟩,⟨(R u49 Z2501 49),(R (R Z7642 u28 28) u64 64),(R u49 Z2501 49),(R u49 Z2501 49)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u72 Z385 72),(R (R Z5383 u84 84) u106 106),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u93 Z1590 93),(R Z6805 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2649,Z3574⟩,⟨⟨(R Z932 u84 84),Z5495,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1853,(R Z7088 u44 44),Z1853,Z1853⟩,(R u103 Z2829 103),Z3820⟩,⟨⟨Z1154,(R Z5612 u112 112),Z1154,Z1154⟩,⟨(R Z2159 u44 44),(R (R Z7515 u28 28) u44 44),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3025,Z4366⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4676 u112 112),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1389,Z5757,Z1389,Z1389⟩,⟨(R u113 Z2519 113),(R (R Z7696 u28 28) u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3335⟩,⟨⟨(R u12 Z474 12),Z5419,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6836 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2682 49),Z3635⟩,⟨⟨(R Z984 u84 84),Z5520,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u109 Z1906 109),Z7206,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R Z2862 u64 64),Z3857⟩,⟨⟨Z1190,Z5642,Z1190,Z1190⟩,⟨Z2236,Z7537,Z2236,Z2236⟩,Z3045,(R Z4471 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4534 u96 96) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u72 Z1230 72),Z5677,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2318 109),(R Z7563 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3089⟩,⟨⟨(R u72 Z276 72),(R (R Z5316 u84 84) u96 96),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u29 Z1468 29),(R Z5807 u112 112),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2558 113),(R (R Z7797 u44 44) u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3439⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z5445,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨(R Z1791 u39 39),Z6949,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u126 Z2768 126),Z3713⟩,⟨⟨(R u29 Z1057 29),Z5555,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 Z2015 103),(R (R Z7346 u28 28) u44 44),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u113 Z2927 113),(R (R Z4271 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4587,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1307,(R (R Z5710 u96 96) u106 106),Z1307,Z1307⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7617 u44 44) u64 64),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5359 u84 84),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u29 Z1505 29),(R Z5863 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2605 113),Z3528⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5472,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1828,(R Z7017 u44 44),Z1828,Z1828⟩,Z2805,Z3764⟩,⟨⟨Z1121,Z5589,Z1121,Z1121⟩,⟨(R (R Z2053 u8 8) u39 39),Z7502,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,Z3000,Z4318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1356 u94 94),(R (R Z5738 u96 96) u112 112),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u113 Z2507 113),(R (R Z7660 u44 44) u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R u126 Z3292 126)⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R (R (R Z5398 u84 84) u106 106) u112 112),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6811 u44 44),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,Z2653,Z3591⟩,⟨⟨Z941,(R Z5500 u112 112),Z941,Z941⟩,⟨Z1860,Z7092,Z1860,Z1860⟩,(R u103 Z2833 103),Z3825⟩,⟨⟨Z1161,Z5619,Z1161,Z1161⟩,⟨Z2209,Z7522,Z2209,Z2209⟩,Z3030,(R Z4379 u96 96)⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4690,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1393,Z5775,Z1393,Z1393⟩,⟨(R u49 Z2524 49),(R (R Z7712 u28 28) u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3352⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5424 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1729,(R Z6847 u64 64),Z1729,Z1729⟩,(R u113 Z2714 113),Z3645⟩,⟨⟨Z992,Z5531,Z992,Z992⟩,⟨Z1930,(R Z7231 u44 44),Z1930,Z1930⟩,Z2867,Z3866⟩,⟨⟨Z1197,Z5649,Z1197,Z1197⟩,⟨Z2240,(R Z7541 u104 104),Z2240,Z2240⟩,Z3049,(R Z4493 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23491 ok23491)
