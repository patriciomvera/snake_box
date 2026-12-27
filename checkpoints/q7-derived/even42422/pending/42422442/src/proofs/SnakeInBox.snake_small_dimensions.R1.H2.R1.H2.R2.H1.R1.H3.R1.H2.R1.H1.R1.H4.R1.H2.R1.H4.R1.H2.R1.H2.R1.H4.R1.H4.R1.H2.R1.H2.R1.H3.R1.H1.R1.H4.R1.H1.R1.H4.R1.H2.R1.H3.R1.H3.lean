import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s37348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 828752501456273430) (lf 57349)) (node (lf 828755251310133384) (lf 139651063988302) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 110514274869385) (lf 9371909858729212428340) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324271) (lf 130854233006190) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1122313) (lf 900809546141335580) (lf 140748494602276) (lf 1122313)) (node (lf 1369129474381414440) (lf 9371810766343270563868) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14564352149) (lf 9372062992111659581512) (lf 14564352149) (lf 14564352149)) (node (lf 140204310421719) (lf 972854494452875272) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10134659219) (lf 1144008874291871788) (lf 130854232637488) (lf 10134659219)) (node (lf 136901614297269) (lf 8265105207707556298792) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728667) (lf 118757658820620) (lf 1728667) (lf 1728667)) (node (lf 1157564758855778496) (lf 9076861008551869251592) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 15033958556) (lf 1144014369366499382) (lf 1153056757691367492) (lf 15033958556)) (node (lf 17114341567) (lf 7084369475098456277038) (lf 17114341567) (lf 17114341567)) (node (lf 1941733) (lf 1130512369127571492) (lf 1941733) (lf 1941733)) (node (lf 3309873) (lf 8707601871202370748430) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3211631) (lf 882787994900496406) (lf 1597579)) (node (lf 26941055082509) (lf 1144050653250650179) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 918834384776822838) (lf 59928820162629) (lf 59928820162629)) (node (lf 2105583) (lf 1130538759554515012) (lf 2105583) (lf 2105583))) (node (node (lf 9597722763) (lf 1116982328255512604) (lf 9076689887159191650340) (lf 9597722763)) (node (lf 11363716799950764785684) (lf 9150548916650155622428) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1098999269854576788) (lf 1144050653250650190) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 25233924214) (lf 828752500516749320) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516339626117) (lf 95668451000366) (lf 17180524592) (lf 99516339626117)) (node (lf 1414164371881738282) (lf 7527082324569524437036) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 8523604055) (lf 85221681266702) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 9002749775282748817420) (lf 3211529) (lf 3211529))) (node (node (lf 99517413531813) (lf 1008911876090232867) (lf 135254426697808) (lf 99517413531813)) (node (lf 17248559289) (lf 900815588220796974) (lf 17248559289) (lf 17248559289)) (node (lf 6912794663) (lf 138001058676774) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 882783597659455502) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 972885281718435862) (lf 10000343173)) (node (lf 26941189349415) (lf 9371720694350722990108) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854107422429315212) (lf 900825483825446976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7852564533) (lf 14496784464) (lf 7852564533) (lf 7852564533))) (node (node (lf 11610988683) (lf 107213658636328) (lf 91264834207782) (lf 11610988683)) (node (lf 9002839869819446395028) (lf 7527055300772736909352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 138001058430984) (lf 135804250415255) (lf 135804250415255)) (node (lf 141303956054201) (lf 74772159791112) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 118209782145159) (lf 878307492533633076) (lf 118760544862278) (lf 118209782145159)) (node (lf 9224227824150015983770) (lf 9150449846254446313516) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 17248821471) (lf 1062934734143586324) (lf 17248821471) (lf 17248821471)) (node (lf 3490073) (lf 7305793435686459179020) (lf 3490073) (lf 3490073))) (node (node (lf 88858040197222780681601030) (lf 963880284506996808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13758963909) (lf 9371909855430677545006) (lf 13758963909) (lf 13758963909)) (node (lf 1876169) (lf 140748629696550) (lf 1876169) (lf 1876169)) (node (lf 3342663) (lf 6051207677487115059220) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2617368583) (lf 109964249595939) (lf 7231871364596804927524) (lf 2617368583)) (node (lf 131403384938639) (lf 9150395794262824747036) (lf 131403384938639) (lf 131403384938639)) (node (lf 12396644407632502292552) (lf 9371909865326282195008) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 66528440148023) (lf 1130537662727225452) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 5301723143) (lf 900814494413422636) (lf 1153030367398641702) (lf 5301723143)) (node (lf 135802505339063) (lf 8265006128515753967656) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885001) (lf 698136016963354636) (lf 16711885001) (lf 16711885001)) (node (lf 141304358953199) (lf 8781532959386884407304) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 33537050976269) (lf 864791194952532022) (lf 972886384317087812) (lf 33537050976269)) (node (lf 12685058205) (lf 1144008871808450604) (lf 12685058205) (lf 12685058205)) (node (lf 1990887) (lf 1062934734277804054) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 1153002877996924942) (lf 3309861) (lf 3309861))) (node (node (lf 26940786663461) (lf 1008918479804039244) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575462789314) (lf 7527172400960118521908) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1941613) (lf 134150821412912) (lf 1941613) (lf 1941613)) (node (lf 3293523) (lf 101165002522644) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162467) (lf 972867689532129302) (lf 77978150488493595035746308)) (node (lf 7181017131) (lf 1117010366271782998) (lf 7181017131) (lf 7181017131)) (node (lf 119310502109321) (lf 7379562420672666271798) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503584176538450182190) (lf 17181925560) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 4899282953) (lf 918841536836894748) (lf 118759605174308) (lf 4899282953)) (node (lf 12282405043) (lf 8265042150715703230492) (lf 12282405043) (lf 12282405043)) (node (lf 14832836757) (lf 1144026463994495052) (lf 14832836757) (lf 14832836757)) (node (lf 140204310323383) (lf 8707502788712033533960) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 7748434236364146507923) (lf 810743601377476654) (lf 891820483057057840) (lf 7748434236364146507923)) (node (lf 106115288703145) (lf 9371954888128416448552) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843421) (lf 1130534357749841932) (lf 1843421) (lf 1843421)) (node (lf 3219847) (lf 666609716033650700) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 900827140743299136) (lf 140750776565830) (lf 352291)) (node (lf 1581121) (lf 7896026214343152943150) (lf 1581121) (lf 1581121)) (node (lf 16443613413) (lf 1062939682415673380) (lf 16443613413) (lf 16443613413)) (node (lf 3375413) (lf 1153011674090078222) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1089541) (lf 3342703) (lf 1071939182068629526) (lf 1089541)) (node (lf 90673421238059478307651596) (lf 7895963154052764991516) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531386436) (lf 9371864823832450269238) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7986913395) (lf 138001997496390) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624270987) (lf 1144021518205829148) (lf 1071946878650286116) (lf 13624270987)) (node (lf 99517816152213) (lf 9372062967922403770396) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426781003799) (lf 9372063005305799114848) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775554745) (lf 8707601867903835865096) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 810733704834072708) (lf 963865983540813870) (lf 17181638704) (lf 810733704834072708)) (node (lf 1548443) (lf 9371756731943835041836) (lf 1548443) (lf 1548443)) (node (lf 1040479) (lf 1130534357884059662) (lf 1040479) (lf 1040479)) (node (lf 3178765) (lf 101164465389580) (lf 3178765) (lf 3178765))) (node (node (lf 125906229502117) (lf 1116998268757737507) (lf 140753461166160) (lf 125906229502117)) (node (lf 581699) (lf 9371846805035894243374) (lf 581699) (lf 581699)) (node (lf 1892519) (lf 1130512369261789222) (lf 1892519) (lf 1892519)) (node (lf 3506497) (lf 891790796914212878) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074117765) (lf 3391869) (lf 972886381230080022) (lf 11074117765)) (node (lf 61026184060967) (lf 7379481341585722294300) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523106831) (lf 9371846814931498893376) (lf 44535523106831) (lf 44535523106831)) (node (lf 16443662517) (lf 130852286480464) (lf 16443662517) (lf 16443662517))) (node (node (lf 13758472325) (lf 1116999921246863400) (lf 882806693175001126) (lf 13758472325)) (node (lf 65424633258023) (lf 9371729708147047514152) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 1130512367248523272) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056435) (lf 882806691161735176) (lf 2056435) (lf 2056435))) (node (node (lf 117659959222406) (lf 107214463942708) (lf 14497022032) (lf 117659959222406)) (node (lf 4362575901) (lf 7896107278036934131756) (lf 4362575901) (lf 4362575901)) (node (lf 1153045214564942040) (lf 140754333892628) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473693) (lf 1153029266142167052) (lf 3473693) (lf 3473693))) (node (node (lf 100617059377319) (lf 1117002671837872200) (lf 100617059377319) (lf 100617059377319)) (node (lf 8412634141899923931268) (lf 7084369478396991160372) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2039977) (lf 107762541953072) (lf 2039977) (lf 2039977)) (node (lf 3391821) (lf 738671708118220820) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4765048839) (lf 774708756574732316) (lf 8707610890496253411364) (lf 4765048839)) (node (lf 1071952929991475342) (lf 7527091322972686172188) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1513262256791060552) (lf 918844280381472840) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 69826975162423) (lf 140754334613612) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 11745222791) (lf 918841537910636588) (lf 140748629082150) (lf 11745222791)) (node (lf 100617327796375) (lf 7896107275837910876200) (lf 100617327796375) (lf 100617327796375)) (node (lf 190221820510282) (lf 738675560435449868) (lf 190221820510282) (lf 190221820510282)) (node (lf 9445881521099734106302) (lf 8707754990291166740488) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10537312397) (lf 918834384642424867) (lf 118760409792580) (lf 10537312397)) (node (lf 4362592311) (lf 9150593961442522431532) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 1130538756467507222) (lf 1925315) (lf 1925315)) (node (lf 3227943) (lf 7231799294908138962958) (lf 3227943) (lf 3227943))) (node (node (lf 1333091880732508196) (lf 1144026466477916236) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1035945575395639430) (lf 9371846808334429126708) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315693613) (lf 17181138992) (lf 7315693613) (lf 7315693613)) (node (lf 3424599) (lf 7305793440084505690132) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335429) (lf 3309923) (lf 747680004737122326) (lf 1335429)) (node (lf 15772000427) (lf 1144031966183538774) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 8265006136212335362102) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 138001863278660) (lf 17114718439) (lf 17114718439))) (node (node (lf 11342520453) (lf 963856087935901724) (lf 7305793448880598712356) (lf 11342520453)) (node (lf 16308953267) (lf 8265060165114212745244) (lf 16308953267) (lf 16308953267)) (node (lf 16443482309) (lf 9150593979034708475980) (lf 16443482309) (lf 16443482309)) (node (lf 9372063017957968363702) (lf 6124994647185017716744) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 29139004465171) (lf 864786790262095907) (lf 140750642249776) (lf 29139004465171)) (node (lf 864792845495992488) (lf 7379481350381815316524) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810589) (lf 747682759824424974) (lf 1810589) (lf 1810589)) (node (lf 3326211) (lf 1153003977374351372) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 105558351282211) (lf 140751985492038) (lf 1400995)) (node (lf 1441187619047702576) (lf 7379562416274619760686) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16443547813) (lf 1130537657895387172) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 101164599607310) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630585349) (lf 3309941) (lf 882806692101259286) (lf 4630585349)) (node (lf 130303739076749) (lf 6715389547731715719196) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 1144014369366589494) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577880243) (lf 1130533262130511942) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957888523) (lf 810740302842593320) (lf 1062968270321975332) (lf 24740957888523)) (node (lf 101716973625493) (lf 7379472340983537303592) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 698140414741495816) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16712130745) (lf 7231871349203642138632) (lf 16712130745) (lf 16712130745))) (node (node (lf 450583) (lf 1008901980485607470) (lf 140753863868464) (lf 450583)) (node (lf 1564827) (lf 7896026213243641315372) (lf 1564827) (lf 1564827)) (node (lf 139653010940118) (lf 85222083657748) (lf 139653010940118) (lf 139653010940118)) (node (lf 3326221) (lf 118756651433996) (lf 3326221) (lf 3326221))) (node (node (lf 8412490009117514285188) (lf 1144019866924638272) (lf 1153056760375722092) (lf 8412490009117514285188)) (node (lf 1630403) (lf 9150503890549486485550) (lf 1630403) (lf 1630403)) (node (lf 16577781959) (lf 138003206160422) (lf 16577781959) (lf 16577781959)) (node (lf 3195205) (lf 1062927584633421838) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 140747555340310) (lf 13221798021)) (node (lf 61026049777679) (lf 8264925057125391384604) (lf 61026049777679) (lf 61026049777679)) (node (lf 100949364644900102929465414) (lf 9150503900445091135552) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16443547829) (lf 129756868862060) (lf 16443547829) (lf 16443547829))) (node (node (lf 95118293049477) (lf 810742494416699427) (lf 7305793449980110340134) (lf 95118293049477)) (node (lf 11437512784544503578662) (lf 7896017203845363302440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272279) (lf 138003205914632) (lf 15101272279) (lf 15101272279)) (node (lf 25502318652) (lf 1062950676256882696) (lf 25502318652) (lf 25502318652))) (node (node (lf 18790662164) (lf 1008905279020367907) (lf 17181376592) (lf 18790662164)) (node (lf 499765) (lf 918828887218683948) (lf 499765) (lf 499765)) (node (lf 843843) (lf 101165472858134) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 1153030365653811212) (lf 3408159) (lf 3408159))) (node (node (lf 100617059360903) (lf 112155421147171) (lf 100617059360903) (lf 100617059360903)) (node (lf 47834057990151) (lf 9371765743541136310324) (lf 47834057990151) (lf 47834057990151)) (node (lf 7449960523) (lf 10402529328) (lf 7449960523) (lf 7449960523)) (node (lf 3178833) (lf 1153012774004375572) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13355786375) (lf 810733698323603484) (lf 882795691481890852) (lf 13355786375)) (node (lf 26941189365801) (lf 9150404801462079504412) (lf 26941189365801) (lf 26941189365801)) (node (lf 12470512451469747699730) (lf 1008916274136858696) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 136905775538391) (lf 140753864188020) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 1171593) (lf 963864889196724268) (lf 1153052357631524902) (lf 1171593)) (node (lf 7010591510958326464662) (lf 7896125290236420390952) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056413) (lf 137998104920076) (lf 2056413) (lf 2056413)) (node (lf 17249067257) (lf 1062924286098538504) (lf 17249067257) (lf 17249067257))) (node (node (lf 157234323701774) (lf 963870386754863158) (lf 140750642348100) (lf 157234323701774)) (node (lf 4228309039) (lf 7084360467899201519662) (lf 4228309039) (lf 4228309039)) (node (lf 8929278100447367282850) (lf 1130494776941264932) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244331) (lf 1153003977508569102) (lf 3244331) (lf 3244331))) (node (node (lf 11342766245) (lf 117658683621454) (lf 11342766245) (lf 11342766245)) (node (lf 44535120453641) (lf 9150503893848021368884) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726061) (lf 108864000450630) (lf 15906726061) (lf 15906726061)) (node (lf 3359067) (lf 1153030366190682132) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 8781397859094644441110) (lf 1335431)) (node (lf 1417261) (lf 1144037461594194016) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 900819986267308086) (lf 13758980235) (lf 13758980235)) (node (lf 140203773452463) (lf 1130533261996294212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1138699) (lf 1008892084880695324) (lf 891802891542118436) (lf 1138699)) (node (lf 64324987412501) (lf 1008892084881047580) (lf 64324987412501) (lf 64324987412501)) (node (lf 990910679371776148) (lf 1117010363385823310) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 9372058511608756486326) (lf 7305586267904576503816) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 29139004465157) (lf 900815593925050414) (lf 140750776483888) (lf 29139004465157)) (node (lf 1116998273120764072) (lf 8264925065921484406828) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6510338127) (lf 882790748645785614) (lf 6510338127) (lf 6510338127)) (node (lf 3482023) (lf 7231862344203410636812) (lf 3482023) (lf 3482023))) (node (node (lf 88253503491431971867082756) (lf 963875879145439267) (lf 1153055658313941062) (lf 88253503491431971867082756)) (node (lf 141300197744825) (lf 8265006131814288850990) (lf 141300197744825) (lf 141300197744825)) (node (lf 7449927751) (lf 140754334023716) (lf 7449927751) (lf 7449927751)) (node (lf 3440955) (lf 891813890819145742) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3375481) (lf 1107986673470193686) (lf 2483200005)) (node (lf 1062952877763674252) (lf 774704903049543708) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1062970472097464516) (lf 9150593966940080570422) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 8121131123) (lf 1130537660177088582) (lf 8121131123) (lf 8121131123))) (node (node (lf 9887652997285959254020) (lf 900812295390167080) (lf 1153052357497307172) (lf 9887652997285959254020)) (node (lf 134702322458773) (lf 8264916056523206393896) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 1130494775062216712) (lf 122610110881991) (lf 122610110881991)) (node (lf 16712114361) (lf 9002758780282980319240) (lf 16712114361) (lf 16712114361))) (node (node (lf 3691175955) (lf 1144009971319988270) (lf 118760410644548) (lf 3691175955)) (node (lf 2056371) (lf 7527136367765052981292) (lf 2056371) (lf 2056371)) (node (lf 23623114846) (lf 891797948303196180) (lf 23623114846) (lf 23623114846)) (node (lf 3326223) (lf 882806691430170636) (lf 3326223) (lf 3326223))) (node (node (lf 30239724216359) (lf 109962102161480) (lf 30239724216359) (lf 30239724216359)) (node (lf 11953832472922519257092) (lf 1116988373153202222) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1892553) (lf 1130534359494672422) (lf 1892553) (lf 1892553)) (node (lf 3162439) (lf 1071975468100337678) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1543577607) (lf 3441023) (lf 1153052356557783062) (lf 1543577607)) (node (lf 91277957943849737030778894) (lf 7084360458003596869660) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523156041) (lf 1116998268757852224) (lf 44535523156041) (lf 44535523156041)) (node (lf 69827109511271) (lf 17181925592) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 1171471) (lf 878301994438541356) (lf 9076680881059448520742) (lf 1171471)) (node (lf 101717107957927) (lf 7896026211044618059816) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930391) (lf 1130534357481406472) (lf 136904298930391) (lf 136904298930391)) (node (lf 1720444884563640414) (lf 7305793433487435923464) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1286299) (lf 1116991674574110772) (lf 140753461772398) (lf 1286299)) (node (lf 12953559221) (lf 9371864818334892130348) (lf 12953559221) (lf 12953559221)) (node (lf 1990885) (lf 891797948437413910) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 1062968268711362572) (lf 3522847) (lf 3522847))) (node (node (lf 8486285992611741450374) (lf 963882483530252364) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 7896071253637961613364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943819) (lf 129752774836272) (lf 16040943819) (lf 16040943819)) (node (lf 3162451) (lf 1098959680723877908) (lf 3162451) (lf 3162451)))) (node (node (node (lf 11208417415) (lf 878301993364799516) (lf 1062939679261065252) (lf 11208417415)) (node (lf 11215908654132681343016) (lf 864776895597117468) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16309215443) (lf 9150548940839411433544) (lf 16309215443) (lf 16309215443)) (node (lf 140204444672183) (lf 630578717843881992) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1543675923) (lf 1008900880973979692) (lf 108863999754288) (lf 1543675923)) (node (lf 9076653869361651826838) (lf 963862685006020648) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2056415) (lf 1130511268005314572) (lf 2056415) (lf 2056415)) (node (lf 17249067201) (lf 1062968268442927112) (lf 17249067201) (lf 17249067201))) (node (node (lf 1288081174635397134) (lf 1008913531129298998) (lf 140751985475652) (lf 1288081174635397134)) (node (lf 8523341871) (lf 7896017207143898185774) (lf 8523341871) (lf 8523341871)) (node (lf 7315693605) (lf 138001058660388) (lf 7315693605) (lf 7315693605)) (node (lf 3506479) (lf 7231862345302922264590) (lf 3506479) (lf 3506479))) (node (node (lf 101716168319113) (lf 123158389325902) (lf 101716168319113) (lf 101716168319113)) (node (lf 1477220814650114056) (lf 1116991671688085556) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 130307497500845) (lf 14497022107) (lf 130307497500845) (lf 130307497500845)) (node (lf 3318163) (lf 140751985082388) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 7231862349700968775702) (lf 90117)) (node (lf 1400875) (lf 1008923970718318659) (lf 1400875) (lf 1400875)) (node (lf 14564270279) (lf 9150593965840568942644) (lf 14564270279) (lf 14564270279)) (node (lf 69826438291535) (lf 138004682702958) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 2751537159) (lf 900805692213452828) (lf 882806693040783396) (lf 2751537159)) (node (lf 1466419) (lf 7527172387765978988572) (lf 1466419) (lf 1466419)) (node (lf 16443400389) (lf 963882476215320652) (lf 16443400389) (lf 16443400389)) (node (lf 140204310421687) (lf 8707493781512778776584) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 12013707411) (lf 1144008871808360492) (lf 134152767569968) (lf 12013707411)) (node (lf 106115288719529) (lf 9150548923247225389096) (lf 106115288719529) (lf 106115288719529)) (node (lf 2056395) (lf 1062934733606715404) (lf 2056395) (lf 2056395)) (node (lf 3162371) (lf 1153051256106614792) (lf 3162371) (lf 3162371))) (node (node (lf 1335331) (lf 900825483422728227) (lf 118760544010310) (lf 1335331)) (node (lf 12819292335) (lf 7379517380278345973806) (lf 12819292335) (lf 12819292335)) (node (lf 2007269) (lf 90170356006948) (lf 2007269) (lf 2007269)) (node (lf 3277107) (lf 8781388847497343172622) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335443) (lf 3244399) (lf 891795194289455126) (lf 1335443)) (node (lf 59926672416805) (lf 6420223628153316507676) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388872717) (lf 7896125297933001785398) (lf 44535388872717) (lf 44535388872717)) (node (lf 2105581) (lf 140750642962500) (lf 2105581) (lf 2105581))) (node (node (lf 11476770955) (lf 1116999920441557020) (lf 1153030367264423972) (lf 11476770955)) (node (lf 11363716799950764670996) (lf 9371909845535072895004) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1761367) (lf 9150593984532266614870) (lf 1761367) (lf 1761367)) (node (lf 25233924212) (lf 7305649318299359805448) (lf 25233924212) (lf 25233924212))) (node (node (lf 10537312389) (lf 107214061289518) (lf 129756868476976) (lf 10537312389)) (node (lf 1564861) (lf 810742496161595436) (lf 1564861) (lf 1564861)) (node (lf 778327) (lf 118757658837006) (lf 778327) (lf 778327)) (node (lf 3227913) (lf 1153011673955860492) (lf 3227913) (lf 3227913))) (node (node (lf 125905692598437) (lf 1008911880586788928) (lf 17181638736) (lf 125905692598437)) (node (lf 1153027620231151800) (lf 7896107279136445759534) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1958119) (lf 882796796832153638) (lf 1958119) (lf 1958119)) (node (lf 3408193) (lf 972885281181564942) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3187075) (lf 8707745990788493377558) (lf 11074084997)) (node (lf 26941189349391) (lf 6641611578635998052380) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062970472097415308) (lf 7896107289032050409536) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13724918087124272316468) (lf 16846094416) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13758472331) (lf 1008898686447255592) (lf 118758396264486) (lf 13758472331)) (node (lf 9002857884217955877012) (lf 783718699374067752) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 882790748243132424) (lf 135804116066455) (lf 135804116066455)) (node (lf 16711884985) (lf 118756382998536) (lf 16711884985) (lf 16711884985))) (node (node (lf 100065692762246) (lf 900827139937992756) (lf 1071965575314260038) (lf 100065692762246)) (node (lf 1548349) (lf 9371810775139363586092) (lf 1548349) (lf 1548349)) (node (lf 15101305049) (lf 1071941933398343700) (lf 15101305049) (lf 15101305049)) (node (lf 3375389) (lf 882782498147827724) (lf 3375389) (lf 3375389))) (node (node (lf 88859811084653856798556166) (lf 1008916274136809507) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13490495621) (lf 9150593962542034059310) (lf 13490495621) (lf 13490495621)) (node (lf 1876137) (lf 140754334040102) (lf 1876137) (lf 1876137)) (node (lf 3408201) (lf 675621311187435540) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4764852231) (lf 112163272884259) (lf 7305658340891777351716) (lf 4764852231)) (node (lf 131404458745999) (lf 9371756723147742019612) (lf 131404458745999) (lf 131404458745999)) (node (lf 1513254010252525640) (lf 9150593972437638709312) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 69826975260759) (lf 1108015261108060268) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 5301985295) (lf 900827139401121836) (lf 118758396526630) (lf 5301985295)) (node (lf 101717107859607) (lf 9371810772940340330536) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 698139315498287116) (lf 136904298930377) (lf 136904298930377)) (node (lf 141304358953183) (lf 1153029265873731592) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1279055281468375052) (lf 878307492667850806) (lf 8707755023276515573828) (lf 1279055281468375052)) (node (lf 12684992669) (lf 8265105209906579554348) (lf 12684992669) (lf 12684992669)) (node (lf 1892547) (lf 1071941933532561430) (lf 1892547) (lf 1892547)) (node (lf 3326245) (lf 6051207674188580175886) (lf 3326245) (lf 3326245))) (node (node (lf 22542605918217) (lf 1117004865827602467) (lf 22542605918217) (lf 22542605918217)) (node (lf 963880284776317062) (lf 7896107282434980642868) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315742797) (lf 138005084799024) (lf 7315742797) (lf 7315742797)) (node (lf 3342675) (lf 118759605043220) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1106053) (lf 3195235) (lf 8707601875600417259542) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 1117010363385823299) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490495625) (lf 7527136373262611120182) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 891820488761327684) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9740205152082650513412) (lf 89620667285532) (lf 1062950678135930916) (lf 9740205152082650513412)) (node (lf 12148170899) (lf 9371846795140289593372) (lf 12148170899) (lf 12148170899)) (node (lf 16443449541) (lf 8265105227498765598796) (lf 16443449541) (lf 16443449541)) (node (lf 140204310192311) (lf 6124985639985762959368) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1220629) (lf 878300895061114926) (lf 107757508788272) (lf 1220629)) (node (lf 136902151184565) (lf 6641611587432091074604) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 1130538755796418572) (lf 15101305037) (lf 15101305037)) (node (lf 3227907) (lf 6051207673089068548108) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 918839888039215168) (lf 1062968272603676742) (lf 417827)) (node (lf 1441187619047702576) (lf 8264961095818015064110) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676933) (lf 1130533259848810532) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 747675608838094862) (lf 3391797) (lf 3391797)))) (node (node (node (lf 872488965) (lf 3482023) (lf 1098960780235505686) (lf 872488965)) (node (lf 95119232770189) (lf 8264898035527627112476) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 963870381587415094) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7852679251) (lf 118760544624710) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 774711505823563816) (lf 1098968476817162276) (lf 13624500363)) (node (lf 103916265447589) (lf 6420241649148895789096) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426780905495) (lf 698134917183275016) (lf 65426780905495) (lf 65426780905495)) (node (lf 17249018103) (lf 9002749773083725561864) (lf 17249018103) (lf 17249018103))) (node (node (lf 1237015) (lf 963877534318641198) (lf 1108015258624950320) (lf 1237015)) (node (lf 2056381) (lf 7084369473998944649260) (lf 2056381) (lf 2056381)) (node (lf 15101321431) (lf 140754333843470) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 882782497342357516) (lf 3195149) (lf 3195149))) (node (node (lf 125906229436549) (lf 1116998271643877440) (lf 1071986468182671468) (lf 125906229436549)) (node (lf 614467) (lf 918829986730311726) (lf 614467) (lf 614467)) (node (lf 16577847527) (lf 91269867634726) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 972886380693209102) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 1153030366324899862) (lf 13221601413)) (node (lf 61026184060943) (lf 7527055294175667142684) (lf 61026184060943) (lf 61026184060943)) (node (lf 61028331806735) (lf 918839882334961728) (lf 61028331806735) (lf 61028331806735)) (node (lf 16712114405) (lf 134150821412944) (lf 16712114405) (lf 16712114405))) (node (node (lf 11611119757) (lf 1144006675268616232) (lf 101166210482214) (lf 11611119757)) (node (lf 65424633258007) (lf 7379508369780556333096) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076770979996205891734) (lf 85221278613512) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056427) (lf 891813890416492552) (lf 2056427) (lf 2056427))) (node (node (lf 963870385950048390) (lf 963869282075574307) (lf 129754720993360) (lf 963870385950048390)) (node (lf 532541) (lf 8265042159511796252716) (lf 532541) (lf 532541)) (node (lf 843877) (lf 738675561106538518) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 891789697402585100) (lf 3490077) (lf 3490077))) (node (node (lf 96218610196615) (lf 1144024267454660680) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630279) (lf 7527091336166825705524) (lf 1630279) (lf 1630279)) (node (lf 1646761) (lf 138001863180336) (lf 1646761) (lf 1646761)) (node (lf 3457357) (lf 1153011674492731412) (lf 3457357) (lf 3457357)))) (node (node (node (lf 9597689991) (lf 783712100156727324) (lf 9002758795676143108132) (lf 9597689991)) (node (lf 1071961176664260750) (lf 819740899323330588) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1728595) (lf 9150503904843137646664) (lf 1728595) (lf 1728595)) (node (lf 69826975031351) (lf 1099009161364930670) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95667109314694) (lf 94568939372588) (lf 1062968270456193062) (lf 95667109314694)) (node (lf 135801968418983) (lf 8265042157312772997160) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827037) (lf 1130493675819008012) (lf 1827037) (lf 1827037)) (node (lf 9445881521099733975230) (lf 8781541966586139164680) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12684861589) (lf 918841538581725238) (lf 1062957271447371844) (lf 12684861589)) (node (lf 4362592303) (lf 9371954890327439704108) (lf 4362592303) (lf 4362592303)) (node (lf 1925283) (lf 140747891458070) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 7305586271203111387150) (lf 3309863) (lf 3309863))) (node (node (lf 1333091880732491784) (lf 1144026463994478659) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1646665) (lf 918833285265195060) (lf 1646665) (lf 1646665)) (node (lf 7315497005) (lf 17181925424) (lf 7315497005) (lf 7315497005)) (node (lf 3473751) (lf 882786896194338836) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1597573) (lf 3342691) (lf 828753600967917590) (lf 1597573)) (node (lf 11745452171) (lf 1117015863829921888) (lf 11745452171) (lf 11745452171)) (node (lf 5302231115) (lf 9150449851752004452406) (lf 5302231115) (lf 5302231115)) (node (lf 16040911023) (lf 118760410406980) (lf 16040911023) (lf 16040911023))) (node (node (lf 13490004101) (lf 963859940924637212) (lf 882795692287361060) (lf 13490004101)) (node (lf 16308920467) (lf 9150503880653881835548) (lf 16308920467) (lf 16308920467)) (node (lf 14832672917) (lf 9371954907919625748556) (lf 14832672917) (lf 14832672917)) (node (lf 9372063017957968232630) (lf 675614714117668872) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1946329093) (lf 864786796906020910) (lf 108857020432432) (lf 1946329093)) (node (lf 1116998273120780468) (lf 7527055302971760164908) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832738461) (lf 85221681004558) (lf 14832738461) (lf 14832738461)) (node (lf 3350935) (lf 6125057699778824273932) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 105564055650368) (lf 9076861042636729712710) (lf 1466531)) (node (lf 175926223028272) (lf 7527136368864564609070) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369543845) (lf 1107975678689460260) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 78070694674446) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1409392645) (lf 3211639) (lf 891813891356016662) (lf 1409392645)) (node (lf 846771849111306380) (lf 7084324429206577840156) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 8265105215404137693238) (lf 130306960629957) (lf 130306960629957)) (node (lf 16309182643) (lf 1071965573368102982) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143932939) (lf 819747502097350696) (lf 1071975469576732708) (lf 42333143932939)) (node (lf 134702591025317) (lf 7527046293573482151976) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248573974) (lf 738675560167014408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775325369) (lf 747672310303211528) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 712727) (lf 1008913530592428078) (lf 140753998102576) (lf 712727)) (node (lf 2056383) (lf 8264961094718503436332) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 101165472841748) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 1062926485121531916) (lf 3162383) (lf 3162383))) (node (node (lf 8412526037914533249156) (lf 1144021520621748288) (lf 9076897093423981297774) (lf 8412526037914533249156)) (node (lf 1663171) (lf 9371864819434403758126) (lf 1663171) (lf 1663171)) (node (lf 16577781927) (lf 1062940781927301158) (lf 16577781927) (lf 16577781927)) (node (lf 3227973) (lf 1071934784022380558) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7231862348606289805445) (lf 3359103) (lf 140751985098774) (lf 7231862348606289805445)) (node (lf 91276186993368266130636814) (lf 9150368772665060474908) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100948774286038799349235726) (lf 9371864829330008408128) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1117027414004498612) (lf 138004548747372) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 112710479093893) (lf 810742501865848876) (lf 882796791798988838) (lf 112710479093893)) (node (lf 11437512784544503578646) (lf 8264952085320225423400) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564384969) (lf 1062934733338279944) (lf 14564384969) (lf 14564384969)) (node (lf 25502253116) (lf 1098979473275912200) (lf 25502253116) (lf 25502253116))) (node (node (lf 153933104447496) (lf 1008905283517022260) (lf 17181638840) (lf 153933104447496)) (node (lf 4094009373) (lf 7896125292435443646508) (lf 4094009373) (lf 4094009373)) (node (lf 106994141370981130044981282) (lf 138001058545686) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 118756651696140) (lf 3440927) (lf 3440927))) (node (node (lf 127005875364007) (lf 112161125417036) (lf 127005875364007) (lf 127005875364007)) (node (lf 98531217821735768226848834) (lf 7379562419573154644020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040960235) (lf 16844980272) (lf 16040960235) (lf 16040960235)) (node (lf 3211601) (lf 101165002260500) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10134610055) (lf 810737553593761820) (lf 891802890870849572) (lf 10134610055)) (node (lf 35737416622125) (lf 9371765730346996776988) (lf 35737416622125) (lf 35737416622125)) (node (lf 1761491) (lf 1117002666804363336) (lf 1761491) (lf 1761491)) (node (lf 136905775538359) (lf 140754334679156) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1155209) (lf 963864884029186092) (lf 9076897053841562697766) (lf 1155209)) (node (lf 9076653869361651925158) (lf 8265060171711282511912) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810587) (lf 101165472776204) (lf 1810587) (lf 1810587)) (node (lf 141304358969569) (lf 1071931485487497224) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 157236471185422) (lf 963870381587324982) (lf 1062968272469459012) (lf 157236471185422)) (node (lf 516151) (lf 7379508373079091216430) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 90170355744804) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 6125057700878335901710) (lf 3457325) (lf 3457325))) (node (node (lf 101716168335497) (lf 117653516173379) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535120437257) (lf 9371864822732938641460) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 138001998348358) (lf 15906676941) (lf 15906676941)) (node (lf 3391835) (lf 118757188567060) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597575) (lf 3309933) (lf 9076545764274534137878) (lf 1597575)) (node (lf 26941055131685) (lf 1144037459110920259) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053954476615417994) (lf 7896107283534492270646) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1144045712696983726) (lf 1071964473856475204) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1006739467) (lf 1008895937198424092) (lf 972886382169604132) (lf 1006739467)) (node (lf 64324987297813) (lf 1116978477548552220) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854691476) (lf 1144031961552699470) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 2039929) (lf 675614716265152520) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 900827139535339566) (lf 14496170032) (lf 99516339626131)) (node (lf 516157) (lf 9371729710346070769708) (lf 516157) (lf 516157)) (node (lf 8523620447) (lf 1130511268139532302) (lf 8523620447) (lf 8523620447)) (node (lf 3514795) (lf 7305649320498383061004) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 963875884313002048) (lf 129756868477008) (lf 88255274378863047984037892)) (node (lf 17248559295) (lf 9150449847353957941294) (lf 17248559295) (lf 17248559295)) (node (lf 7449927719) (lf 91269867372582) (lf 7449927719) (lf 7449927719)) (node (lf 3506491) (lf 101164599869454) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630683653) (lf 3408249) (lf 140749837615126) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 7895981168451274506268) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 990904631520952460) (lf 9371954895824997842998) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7852679221) (lf 1130538759688732742) (lf 7852679221) (lf 7852679221))) (node (node (lf 9887797121270128132100) (lf 900827139132686376) (lf 9076897052742051069988) (lf 9887797121270128132100)) (node (lf 6936804533563976614036) (lf 6715398561528040243240) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 85221278351368) (lf 122610110881943) (lf 122610110881943)) (node (lf 136905641107641) (lf 1153012773199069192) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 5838659603) (lf 819754099167117364) (lf 1062957276547874884) (lf 5838659603)) (node (lf 1400987) (lf 864785691690139692) (lf 1400987) (lf 1400987)) (node (lf 193520556818512) (lf 1130512368053829652) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375385) (lf 891813890684928012) (lf 3375385) (lf 3375385))) (node (node (lf 56628003282983) (lf 109964249645128) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 1144009971320078382) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892521) (lf 1130537658029604902) (lf 1892521) (lf 1892521)) (node (lf 3211591) (lf 140751985033230) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617319431) (lf 3506559) (lf 1153056754604359702) (lf 2617319431)) (node (lf 96218744414351) (lf 810733700068573212) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750412365) (lf 1144019866924728384) (lf 53331750412365) (lf 53331750412365)) (node (lf 69827109511255) (lf 1071986464089030764) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 3154239499) (lf 864785697394393132) (lf 1153029267886997542) (lf 3154239499)) (node (lf 135802102669491) (lf 8264961092519480180776) (lf 135802102669491) (lf 135802102669491)) (node (lf 136903762043081) (lf 1107970729612066824) (lf 136903762043081) (lf 136903762043081)) (node (lf 1720444884563509310) (lf 882780299124572168) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1269907) (lf 1144013272338382900) (lf 1108019661100728436) (lf 1269907)) (node (lf 12953559213) (lf 963864884029276204) (lf 12953559213) (lf 12953559213)) (node (lf 1876163) (lf 1130512368188047382) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 140751985016844) (lf 3178789) (lf 3178789))) (node (node (lf 8486322021408760414342) (lf 1008918473160097827) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 98531217821735768159698950) (lf 8265006135112823734324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943787) (lf 138004547862576) (lf 16040943787) (lf 16040943787)) (node (lf 3195219) (lf 140747420860436) (lf 3195219) (lf 3195219)))) (node (node (node (lf 13355901063) (lf 864780749122306076) (lf 1071946878650023972) (lf 13355901063)) (node (lf 1369121227842879528) (lf 7896071240443822080028) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430134419) (lf 9371909869724328706120) (lf 14430134419) (lf 14430134419)) (node (lf 136905775440087) (lf 828739306377019400) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 5570207763) (lf 1008913530458210348) (lf 12348686384) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1008898681950814248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826971) (lf 891797947766325260) (lf 1826971) (lf 1826971)) (node (lf 17249018081) (lf 1071975467697684488) (lf 17249018081) (lf 17249018081))) (node (node (lf 1581213) (lf 1116992774085738550) (lf 9076861041537218084932) (lf 1581213)) (node (lf 1040447) (lf 8264952088618760306734) (lf 1040447) (lf 1040447)) (node (lf 7852564549) (lf 882795697320525860) (lf 7852564549) (lf 7852564549)) (node (lf 3178801) (lf 7305649321597894688782) (lf 3178801) (lf 3178801))) (node (node (lf 12416524453) (lf 136350381572174) (lf 12416524453) (lf 12416524453)) (node (lf 1477224663142137864) (lf 1144013269854961716) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1067481769849749676) (lf 16846094520) (lf 1067481769849749676) (lf 1067481769849749676)) (node (lf 3375457) (lf 9076861015148939018260) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 7305649325995941199894) (lf 90119)) (node (lf 3154485291) (lf 1008923977362178134) (lf 3154485291) (lf 3154485291)) (node (lf 13490512009) (lf 9371954894725486215220) (lf 13490512009) (lf 13490512009)) (node (lf 69826438291503) (lf 138005085356148) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 4899020807) (lf 900827138327379996) (lf 891813892295540772) (lf 4899020807)) (node (lf 3691421747) (lf 900805692616146972) (lf 3691421747) (lf 3691421747)) (node (lf 14161584277) (lf 1008918473160114252) (lf 14161584277) (lf 14161584277)) (node (lf 135805995245751) (lf 639585919246123016) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12013723795) (lf 1144021519279570988) (lf 135252279214128) (lf 12013723795)) (node (lf 136902151184567) (lf 9371909852132142661672) (lf 136902151184567) (lf 136902151184567)) (node (lf 1663131) (lf 1130533258238197772) (lf 1663131) (lf 1663131)) (node (lf 3187075) (lf 6051171644292049518604) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 900825489529700416) (lf 1062958370958999622) (lf 303139)) (node (lf 17114325175) (lf 7527091332868290822190) (lf 17114325175) (lf 17114325175)) (node (lf 1876165) (lf 137999715794980) (lf 1876165) (lf 1876165)) (node (lf 3309875) (lf 9002749776382260445198) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1597587) (lf 3285391) (lf 82468741185558) (lf 1597587)) (node (lf 59926672416781) (lf 6715371533333206204444) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928820162573) (lf 8265060179407863906358) (lf 59928820162573) (lf 59928820162573)) (node (lf 17181819116) (lf 140754334285892) (lf 17181819116) (lf 17181819116))) (node (node (lf 13624254603) (lf 1144003926019784732) (lf 118758262308900) (lf 13624254603)) (node (lf 101716973740197) (lf 9150593952646429409308) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426781003847) (lf 9371954913417183887446) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956300021) (lf 738665111048454152) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 12147990677) (lf 963865983540641827) (lf 130856380121136) (lf 12147990677)) (node (lf 1548467) (lf 7896017206044386557996) (lf 1548467) (lf 1548467)) (node (lf 8523604047) (lf 1062934733740933134) (lf 8523604047) (lf 8523604047)) (node (lf 3293449) (lf 747674507178983436) (lf 3293449) (lf 3293449))) (node (node (lf 99517145063557) (lf 1008911876090257472) (lf 1108015258624950352) (lf 99517145063557)) (node (lf 1597507) (lf 8265042160611307880494) (lf 1597507) (lf 1597507)) (node (lf 2023655) (lf 1130511269750145062) (lf 2023655) (lf 2023655)) (node (lf 3440961) (lf 8707745986390446866446) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3219847) (lf 1153029266813255702) (lf 13221568645)) (node (lf 61026184060971) (lf 6715398554930970476572) (lf 61026184060971) (lf 61026184060971)) (node (lf 52232238784583) (lf 8265042170506912530496) (lf 52232238784583) (lf 52232238784583)) (node (lf 16712114419) (lf 129752774836304) (lf 16712114419) (lf 16712114419))) (node (node (lf 10537246853) (lf 1008913530189774888) (lf 1098969576328527910) (lf 10537246853)) (node (lf 9002857885867424645268) (lf 7895990182247599030312) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076798002144061571270) (lf 1130511267736879112) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9445854497302812229816) (lf 1098953083654111240) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 117657878806662) (lf 918833290969448500) (lf 1107994372333289542) (lf 117657878806662)) (node (lf 4362575925) (lf 7527172396562072010796) (lf 4362575925) (lf 4362575925)) (node (lf 17248821469) (lf 1130534358286712852) (lf 17248821469) (lf 17248821469)) (node (lf 3391773) (lf 972885281047347212) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120682653817520134) (lf 1008916280780783688) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15369609413) (lf 9371954891426951331886) (lf 15369609413) (lf 15369609413)) (node (lf 16711983273) (lf 12349300784) (lf 16711983273) (lf 16711983273)) (node (lf 3457353) (lf 738671705970737172) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617434119) (lf 136350381572163) (lf 747687703466000420) (lf 2617434119)) (node (lf 855780147877691534) (lf 7084369465202851627036) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1513262256791076940) (lf 9371954901322555981888) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 69826975260727) (lf 1130538762238869612) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 9961593105863866925062) (lf 918828887084204067) (lf 1062940778772955174) (lf 9961593105863866925062)) (node (lf 135802102669479) (lf 7527172394363048755240) (lf 135802102669479) (lf 135802102669479)) (node (lf 1117015867454570696) (lf 1130484879725854732) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 141304358953151) (lf 891787498379329544) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 156134677913620) (lf 900819991971561526) (lf 8781541999571487998020) (lf 156134677913620)) (node (lf 864795044384964764) (lf 9150548925446248644652) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 1892515) (lf 1130534358420930582) (lf 1892515) (lf 1892515)) (node (lf 3162407) (lf 6124994650483552600078) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663433) (lf 1117004865827602499) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035937878814244998) (lf 8265042163909842763828) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315742765) (lf 135250333057072) (lf 7315742765) (lf 7315742765)) (node (lf 3359063) (lf 1098979474081218580) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 9076536757075279380502) (lf 1138821)) (node (lf 11745468587) (lf 1144031964036055126) (lf 11745468587) (lf 11745468587)) (node (lf 14564270217) (lf 864791189248278582) (lf 14564270217) (lf 14564270217)) (node (lf 17114718443) (lf 1130512371275055172) (lf 17114718443) (lf 17114718443))) (node (node (lf 11342520455) (lf 85767142006812) (lf 1098979475154960420) (lf 11342520455)) (node (lf 16308936883) (lf 918820091125661724) (lf 16308936883) (lf 16308936883)) (node (lf 14564237461) (lf 9150548943038434689100) (lf 14564237461) (lf 14564237461)) (node (lf 135805189939383) (lf 828743704423596040) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1946329107) (lf 819750793317302307) (lf 118760409694256) (lf 1946329107)) (node (lf 136901614280873) (lf 6715398563727063498796) (lf 136901614280873) (lf 136901614280873)) (node (lf 15101304989) (lf 140754333827084) (lf 15101304989) (lf 15101304989)) (node (lf 3260675) (lf 675616913140924428) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 918839882200670272) (lf 1071975471858434118) (lf 1351843)) (node (lf 1441187619047702576) (lf 9150404811357684154414) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15906676901) (lf 1071946881670430756) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 972868788506902542) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1409359877) (lf 3178869) (lf 1107967979624464406) (lf 1409359877)) (node (lf 130303739125925) (lf 9371702679952213475356) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 1008906378532208694) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986896979) (lf 138003206422598) (lf 7986896979) (lf 7986896979))) (node (node (lf 7453250302387237781643) (lf 783718705078321192) (lf 1107975676206120996) (lf 7453250302387237781643)) (node (lf 103916265447573) (lf 6641602578033813061672) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104422856248672326) (lf 1130480481410842632) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 141303956299961) (lf 1153011673687425032) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 188435) (lf 1008901980485435427) (lf 140753461166128) (lf 188435)) (node (lf 1564851) (lf 7527091331768779194412) (lf 1564851) (lf 1564851)) (node (lf 17114603743) (lf 738675560972320788) (lf 17114603743) (lf 17114603743)) (node (lf 3244301) (lf 891789696731316236) (lf 3244301) (lf 3244301))) (node (node (lf 6641602578041397330052) (lf 1116999922857476160) (lf 1108015265201700972) (lf 6641602578041397330052)) (node (lf 680003) (lf 7896125293534955274286) (lf 680003) (lf 680003)) (node (lf 16040911047) (lf 137999850012710) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 1153030365788028942) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074183301) (lf 3441021) (lf 118757322784790) (lf 11074183301)) (node (lf 25841409253391) (lf 783712102304301084) (lf 25841409253391) (lf 25841409253391)) (node (lf 61028197556239) (lf 7896125303430559924288) (lf 61028197556239) (lf 61028197556239)) (node (lf 136905641205941) (lf 17181139024) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 13758603405) (lf 783720904101576748) (lf 1062950678270148646) (lf 13758603405)) (node (lf 65424633159703) (lf 7527082322370501181480) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798002144061472918) (lf 137997836746760) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 25502318700) (lf 101164197216264) (lf 25502318700) (lf 25502318700))) (node (node (lf 1543675913) (lf 963869287243235380) (lf 130854232637520) (lf 1543675913)) (node (lf 4094074925) (lf 9150485875051465343020) (lf 4094074925) (lf 4094074925)) (node (lf 876645) (lf 747682760361295894) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 972886380558991372) (lf 3522845) (lf 3522845))) (node (node (lf 100616656707719) (lf 1144024264971190339) (lf 100616656707719) (lf 100616656707719)) (node (lf 47834058006599) (lf 819754093462863924) (lf 47834058006599) (lf 47834058006599)) (node (lf 1117019166727536808) (lf 108862053597232) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3359055) (lf 828753600833699860) (lf 3359055) (lf 3359055)))) (node (node (node (lf 10134560903) (lf 783715955829489692) (lf 1153012775078117412) (lf 10134560903)) (node (lf 1071961176664227982) (lf 7896026204447548293148) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7718232147) (lf 9371864833728054919240) (lf 7718232147) (lf 7718232147)) (node (lf 113038991888536552793096246) (lf 1130538762373087342) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 9597722761) (lf 107213927071788) (lf 1071975469710950438) (lf 9597722761)) (node (lf 135802505322663) (lf 9150485872852442087464) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810643) (lf 747682759690207244) (lf 1810643) (lf 1810643)) (node (lf 9445881521099197104318) (lf 1153030365385375752) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14832345229) (lf 100060793061411) (lf 1071964470836330564) (lf 14832345229)) (node (lf 532543) (lf 9372062976718496792620) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 140754333909014) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 675618014800035854) (lf 3326247) (lf 3326247))) (node (node (lf 101716168335525) (lf 1144026468625399884) (lf 101716168335525) (lf 101716168335525)) (node (lf 44535120453701) (lf 7896125296833490157620) (lf 44535120453701) (lf 44535120453701)) (node (lf 13429720636300764741676) (lf 107764488822852) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 3490135) (lf 972885281584218132) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3178861) (lf 7231871356900223533078) (lf 1138823)) (node (lf 15772016811) (lf 1117015860944044099) (lf 15772016811) (lf 15772016811)) (node (lf 99740291179273090748661770) (lf 9371810780636921724982) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114718383) (lf 138003206406212) (lf 17114718383) (lf 17114718383))) (node (node (lf 13490266249) (lf 963856087936163868) (lf 972885282657959972) (lf 13490266249)) (node (lf 8929043885775664726162) (lf 9371864809538799108124) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16443285653) (lf 9372062994310682837068) (lf 16443285653) (lf 16443285653)) (node (lf 9150697582724241866934) (lf 828744803935240200) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3557007381) (lf 864786790463569966) (lf 118760543928368) (lf 3557007381)) (node (lf 1116994424628740264) (lf 783720898397323308) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 1826911) (lf 101165472792590) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 738667307924226060) (lf 3416479) (lf 3416479))) (node (node (lf 1351717) (lf 105558351306816) (lf 1153051260267364422) (lf 1351717)) (node (lf 175926223011888) (lf 864786791201767470) (lf 175926223011888) (lf 175926223011888)) (node (lf 1892455) (lf 1130538757407031332) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 118756785651726) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 101165136740374) (lf 2483134469)) (node (lf 1062952877763674276) (lf 7379472334386467536924) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 9150548930943806783542) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056519836713138) (lf 1130534361642156102) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42333143932933) (lf 864783498371137576) (lf 1108004266595762212) (lf 42333143932933)) (node (lf 134702591025301) (lf 774711500119310376) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748167) (lf 1130493675550572552) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018101) (lf 972868788104249352) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838659591) (lf 1116988376039227438) (lf 891820490707484740) (lf 5838659591)) (node (lf 1466539) (lf 9371765739143089799212) (lf 1466539) (lf 1466539)) (node (lf 193520556818512) (lf 138001058529300) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211535) (lf 1098955282677366796) (lf 3211535) (lf 3211535))) (node (node (lf 8412526040113556504708) (lf 918844280247222307) (lf 1153056760912593012) (lf 8412526040113556504708)) (node (lf 1728707) (lf 963865983540903982) (lf 1728707) (lf 1728707)) (node (lf 15503777959) (lf 1130533259983028262) (lf 15503777959) (lf 15503777959)) (node (lf 3293509) (lf 140747018469390) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1105927) (lf 3383707) (lf 9076861016248450646038) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 9371729701549977747484) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465358) (lf 963875879145553984) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023543) (lf 130856380489838) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 878300894926897196) (lf 972885282792177702) (lf 112711552966797)) (node (lf 11437512780695877238806) (lf 9371756729744811786280) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16711885015) (lf 1130533257969762312) (lf 16711885015) (lf 16711885015)) (node (lf 208914994790460) (lf 1107986672530669576) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 18790662152) (lf 1008905279020490804) (lf 1099008063799459948) (lf 18790662152)) (node (lf 499757) (lf 8265060173910305767468) (lf 499757) (lf 499757)) (node (lf 1892581) (lf 882790749182656534) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 1062926485121794060) (lf 3473695) (lf 3473695))) (node (node (lf 127005338427527) (lf 112163272900684) (lf 127005338427527) (lf 127005338427527)) (node (lf 98530627489893313900199942) (lf 7527136372163099492404) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726091) (lf 14496784432) (lf 15906726091) (lf 15906726091)) (node (lf 3244369) (lf 882786895388868628) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11208351879) (lf 878300893853155356) (lf 90165322580004) (lf 11208351879)) (node (lf 35737416622121) (lf 7379562406379015110684) (lf 35737416622121) (lf 35737416622121)) (node (lf 1990867) (lf 1144024264971239496) (lf 1990867) (lf 1990867)) (node (lf 140204444672231) (lf 140754334695542) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 9530605704) (lf 963877534184423468) (lf 1153055656166457382) (lf 9530605704)) (node (lf 9076653869361651925142) (lf 9150503887250951602216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1827027) (lf 138001058463756) (lf 1827027) (lf 1827027)) (node (lf 141304358969537) (lf 1098953083654373384) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 157236471513110) (lf 1008906383028650038) (lf 1071975471724216388) (lf 157236471513110)) (node (lf 8523341879) (lf 7527082325669036064814) (lf 8523341879) (lf 8523341879)) (node (lf 7852630117) (lf 137999715532836) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 738668407435853838) (lf 3359023) (lf 3359023))) (node (node (lf 12416524455) (lf 117660831105102) (lf 12416524455) (lf 12416524455)) (node (lf 1477224663142154308) (lf 963869282075787316) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 15906676909) (lf 12349300816) (lf 15906676909) (lf 15906676909)) (node (lf 3473755) (lf 1062930883168305172) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204363) (lf 3342701) (lf 1153012774138593302) (lf 1204363)) (node (lf 59926403964941) (lf 1144037463741677664) (lf 59926403964941) (lf 59926403964941)) (node (lf 1679437) (lf 8265042165009354391606) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 1130534361507938372) (lf 1958125) (lf 1958125))) (node (node (lf 5033271307) (lf 1008892084880957468) (lf 8707755005684329529380) (lf 5033271307)) (node (lf 11363464594523139899412) (lf 1144000075715428380) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1098997070428668052) (lf 1117015860944044110) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 206716307161204) (lf 1153003977105915912) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10537312403) (lf 918829992434565166) (lf 129749620490288) (lf 10537312403)) (node (lf 516147) (lf 6715425585324827770924) (lf 516147) (lf 516147)) (node (lf 794719) (lf 891797947900542990) (lf 794719) (lf 794719)) (node (lf 3547567) (lf 738667310071709708) (lf 3547567) (lf 3547567))) (node (node (lf 88255274414891845003001860) (lf 963875879145463872) (lf 130856380121168) (lf 88255274414891845003001860)) (node (lf 12953559225) (lf 9371810776238875213870) (lf 12953559225) (lf 12953559225)) (node (lf 7986798663) (lf 137999849750566) (lf 7986798663) (lf 7986798663)) (node (lf 3522875) (lf 1071957875914293262) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 7305793441184017317910) (lf 4630814725)) (node (lf 1062952877763625100) (lf 8264916049926136627228) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1062962225558880396) (lf 9372062982216054931510) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8121131109) (lf 140750777180230) (lf 8121131109) (lf 8121131109))) (node (node (lf 9887797121271134789636) (lf 918826693899681832) (lf 1153055656032239652) (lf 9887797121271134789636)) (node (lf 9002857885867424759972) (lf 7084333443002902364200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 137997836484616) (lf 135804250415303) (lf 135804250415303)) (node (lf 17249018073) (lf 101164196954120) (lf 17249018073) (lf 17249018073))) (node (node (lf 5838921751) (lf 864790095440904244) (lf 140750643200068) (lf 5838921751)) (node (lf 2056363) (lf 7896071249239915102252) (lf 2056363) (lf 2056363)) (node (lf 23623114832) (lf 85222083919892) (lf 23623114832) (lf 23623114832)) (node (lf 3408153) (lf 101164465651724) (lf 3408153) (lf 3408153))) (node (node (lf 30239321546759) (lf 963880277192015907) (lf 30239321546759) (lf 30239321546759)) (node (lf 11953940559313576148996) (lf 8265105211006091182126) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16711999657) (lf 1107976778201088038) (lf 16711999657) (lf 16711999657)) (node (lf 3227975) (lf 9076861011850404134926) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764803079) (lf 3539327) (lf 747687701318516772) (lf 4764803079)) (node (lf 131403384971431) (lf 7896017197248293535772) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412361) (lf 8265105220901695832128) (lf 53331750412361) (lf 53331750412361)) (node (lf 69827109511223) (lf 1130534364192292972) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 5301723147) (lf 864785690951942188) (lf 891803991053746214) (lf 5301723147)) (node (lf 105015777091751) (lf 7527136365566029725736) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 140747891343368) (lf 15101272265) (lf 15101272265)) (node (lf 1720444884026638398) (lf 972885280778911752) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1269899) (lf 1144013269854871604) (lf 140753864425588) (lf 1269899)) (node (lf 12953559197) (lf 1008900880974069804) (lf 12953559197) (lf 12953559197)) (node (lf 1876131) (lf 85222218137622) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 9076861010750892507148) (lf 3195173) (lf 3195173))) (node (node (lf 8486322024707295297670) (lf 1008918477656555596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118210990497927) (lf 9150449850652492824628) (lf 118210990497927) (lf 118210990497927)) (node (lf 15772246187) (lf 130852286480432) (lf 15772246187) (lf 15772246187)) (node (lf 3227987) (lf 882806691967041556) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13356032135) (lf 864776894858919964) (lf 1098968476816900132) (lf 13356032135)) (node (lf 1369129474381430828) (lf 8265006121918684200988) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16309182611) (lf 9150593976835685220424) (lf 16309182611) (lf 16309182611)) (node (lf 136905775440055) (lf 7231754255613330292744) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 3422740499) (lf 1116987276527599660) (lf 14497022000) (lf 3422740499)) (node (lf 106115288719541) (lf 1116985074618318888) (lf 106115288719541) (lf 106115288719541)) (node (lf 1728715) (lf 1130512367516958732) (lf 1728715) (lf 1728715)) (node (lf 17249018049) (lf 140751984984072) (lf 17249018049) (lf 17249018049))) (node (node (lf 1843357) (lf 1144014369366392867) (lf 1153051260133146692) (lf 1843357)) (node (lf 12953575607) (lf 9150395804158429397038) (lf 12953575607) (lf 12953575607)) (node (lf 7852564517) (lf 1130511269615927332) (lf 7852564517) (lf 7852564517)) (node (lf 3211569) (lf 738668409583337486) (lf 3211569) (lf 3211569))) (node (node (lf 11342749833) (lf 136352529055822) (lf 11342749833) (lf 11342749833)) (node (lf 119310502125765) (lf 8265105214304626065460) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 129754721378412) (lf 1957999) (lf 1957999)) (node (lf 3408225) (lf 6125057705276382412822) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 548871) (lf 3539297) (lf 738672807629848598) (lf 548871)) (node (lf 3020251147) (lf 1117010363385823267) (lf 3020251147) (lf 3020251147)) (node (lf 14564270277) (lf 9372062981116543303732) (lf 14564270277) (lf 14564270277)) (node (lf 69826438094895) (lf 17181376667) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 4899020805) (lf 918823944650850332) (lf 101166076264484) (lf 4899020805)) (node (lf 92487031301390908245950482) (lf 7896107269240841109532) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832836805) (lf 1117004865827618892) (lf 14832836805) (lf 14832836805)) (node (lf 140204310323415) (lf 972855593964519432) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14161207443) (lf 810743593928343587) (lf 17181376560) (lf 14161207443)) (node (lf 136901614297257) (lf 9150593959243499175976) (lf 136901614297257) (lf 136901614297257)) (node (lf 9224371956932425629850) (lf 1071941932861472780) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3195139) (lf 639588118269378572) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 900825483422752832) (lf 1071965570347958342) (lf 319523)) (node (lf 17114325167) (lf 819750794927980590) (lf 17114325167) (lf 17114325167)) (node (lf 1876133) (lf 138003206144036) (lf 1876133) (lf 1876133)) (node (lf 3326259) (lf 9076536752677232869390) (lf 3326259) (lf 3326259)))) (node (node (node (lf 7158066364012550996100) (lf 3309935) (lf 118757322522646) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 7527028272577902870556) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928551661581) (lf 9150503894947532996662) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 108862053679174) (lf 1990771) (lf 1990771))) (node (node (lf 11476787339) (lf 1144000075715338268) (lf 1062939679261327396) (lf 11476787339)) (node (lf 101716973740181) (lf 9371954881531346681884) (lf 101716973740181) (lf 101716973740181)) (node (lf 47834326425623) (lf 9372062999808240975958) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130805) (lf 972867688592605192) (lf 16712130805) (lf 16712130805))) (node (node (lf 12147925125) (lf 963865988708352046) (lf 135254426697776) (lf 12147925125)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 778319) (lf 1071941932995690510) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 747674509326467084) (lf 3326217) (lf 3326217))) (node (node (lf 99517413499013) (lf 1008913531800387648) (lf 140753326932048) (lf 99517413499013)) (node (lf 565315) (lf 9150485876150976970798) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 891803996086911014) (lf 1892551) (lf 1892551)) (node (lf 3473729) (lf 1153029266276384782) (lf 3473729) (lf 3473729)))) (node (node (node (lf 10000375941) (lf 3375485) (lf 891795194960723990) (lf 10000375941)) (node (lf 26941189316623) (lf 7084333436405832597532) (lf 26941189316623) (lf 26941189316623)) (node (lf 61028331806791) (lf 9150485886046581620800) (lf 61028331806791) (lf 61028331806791)) (node (lf 136905641320629) (lf 138004547862608) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11610988677) (lf 1116985077504344104) (lf 140748628820006) (lf 11610988677)) (node (lf 1499191) (lf 8264925063722461151272) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 891797947497889800) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089211) (lf 140746615554056) (lf 2089211) (lf 2089211))) (node (node (lf 117659959222418) (lf 918841538447507508) (lf 140750777417798) (lf 117659959222418)) (node (lf 4362575917) (lf 900814488709169196) (lf 4362575917) (lf 4362575917)) (node (lf 17248821465) (lf 140747891441684) (lf 17248821465) (lf 17248821465)) (node (lf 3440925) (lf 8707745985290935238668) (lf 3440925) (lf 3440925))) (node (node (lf 88859811120685952352403462) (lf 1117002669690388552) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13758931077) (lf 9372062977818008420398) (lf 13758931077) (lf 13758931077)) (node (lf 2040009) (lf 16845832240) (lf 2040009) (lf 2040009)) (node (lf 3293515) (lf 828752501322055700) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4764917767) (lf 756694358065217564) (lf 972868789983297572) (lf 4764917767)) (node (lf 1071961176664260774) (lf 7379517370382741323804) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1513262256791076936) (lf 9372062987713613070400) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 69826975162455) (lf 140753327317100) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 11745222795) (lf 918828892922937388) (lf 1071947978161913894) (lf 11745222795)) (node (lf 135802102669463) (lf 900812289685913640) (lf 135802102669463) (lf 135802102669463)) (node (lf 778323) (lf 698140415009931276) (lf 778323) (lf 778323)) (node (lf 9445881521099734106334) (lf 972886380290555912) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 156134677913612) (lf 900827140072210486) (lf 1153030369411907652) (lf 156134677913612)) (node (lf 1564735) (lf 9371909854331165917228) (lf 1564735) (lf 1564735)) (node (lf 1990891) (lf 1107970730551590934) (lf 1990891) (lf 1990891)) (node (lf 3211559) (lf 675618012652552206) (lf 3211559) (lf 3211559))) (node (node (lf 26940786647049) (lf 1117004870861127756) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486466154191170060422) (lf 9150485879449511854132) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693645) (lf 138005219033136) (lf 7315693645) (lf 7315693645)) (node (lf 3408215) (lf 140749837598740) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3260771) (lf 1153011674626949142) (lf 1204357)) (node (lf 11611234443) (lf 1144031961552699459) (lf 11611234443) (lf 11611234443)) (node (lf 972888033719779464) (lf 7896071254737473241142) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943791) (lf 107762542051396) (lf 16040943791) (lf 16040943791))) (node (node (lf 13490004103) (lf 107212853329948) (lf 140749837729828) (lf 13490004103)) (node (lf 12282388627) (lf 7896125283639350624284) (lf 12282388627) (lf 12282388627)) (node (lf 16443449493) (lf 9371909871923351961676) (lf 16443449493) (lf 16443449493)) (node (lf 9372063017957968363734) (lf 6051207670890045292552) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 3556941843) (lf 819750800632234030) (lf 1062957271447273520) (lf 3556941843)) (node (lf 136902151184553) (lf 7084333445201925619756) (lf 136902151184553) (lf 136902151184553)) (node (lf 1810637) (lf 738675560569667598) (lf 1810637) (lf 1810637)) (node (lf 3293443) (lf 828744804203675660) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 918841539252813888) (lf 1098997069622706246) (lf 1368227)) (node (lf 175926223028284) (lf 9371765740242601426990) (lf 175926223028284) (lf 175926223028284)) (node (lf 16443547845) (lf 1130534359360454692) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 1153012773601722382) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483101701) (lf 3277173) (lf 140747555078166) (lf 2483101701)) (node (lf 130304812884133) (lf 6641602571436743295004) (lf 130304812884133) (lf 130304812884133)) (node (lf 112713566560397) (lf 1116992771199713334) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577896691) (lf 1062958374113345606) (lf 16577896691) (lf 16577896691))) (node (node (lf 1155085) (lf 878297596123529256) (lf 140748494864420) (lf 1155085)) (node (lf 134702859493557) (lf 7084324435803647606824) (lf 134702859493557) (lf 134702859493557)) (node (lf 12617996332616565440534) (lf 698136016694919176) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712130777) (lf 828753600028393480) (lf 16712130777) (lf 16712130777))) (node (node (lf 188423) (lf 1008901984982138926) (lf 1108019656671526960) (lf 188423)) (node (lf 1564843) (lf 819749695416352812) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 747682760227078164) (lf 17114587351) (lf 17114587351)) (node (lf 3293453) (lf 76971183046668) (lf 3293453) (lf 3293453))) (node (node (lf 8412526040113757855906) (lf 1144019869408149568) (lf 9076870070726705397868) (lf 8412526040113757855906)) (node (lf 1614019) (lf 8265060175009817395246) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 118758397141030) (lf 16040911015) (lf 16040911015)) (node (lf 3178821) (lf 118756785913870) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 1062931982679932950) (lf 13221666949)) (node (lf 61026049810447) (lf 7895990175650529263644) (lf 61026049810447) (lf 61026049810447)) (node (lf 61028197523471) (lf 8265060184905422045248) (lf 61028197523471) (lf 61028197523471)) (node (lf 16712114357) (lf 17181925456) (lf 16712114357) (lf 16712114357))) (node (node (lf 13758734477) (lf 878297596391964716) (lf 140749837746214) (lf 13758734477)) (node (lf 11437260579116744491030) (lf 810740297138339880) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 9076798001593970114710) (lf 118757658787848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 208914994790460) (lf 118759604944904) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 153933104447496) (lf 963869282075697204) (lf 135252279214160) (lf 153933104447496)) (node (lf 4094074909) (lf 9371846803936382615596) (lf 4094074909) (lf 4094074909)) (node (lf 876647) (lf 85222217875478) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 8707754992490189996044) (lf 3359007) (lf 3359007))) (node (node (lf 127005875314855) (lf 1144024269602144328) (lf 127005875314855) (lf 127005875314855)) (node (lf 56630687948871) (lf 8264961099116549947444) (lf 56630687948871) (lf 56630687948871)) (node (lf 7449976939) (lf 138001997414448) (lf 7449976939) (lf 7449976939)) (node (lf 3457359) (lf 7231871355800711905300) (lf 3457359) (lf 3457359)))) (node (node (node (lf 11208302727) (lf 878297595318222876) (lf 101166076002340) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 8264961085922410414108) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839151123) (lf 963880277192065096) (lf 5839151123) (lf 5839151123)) (node (lf 140204444672243) (lf 140754334629998) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 1171597) (lf 963864884028997667) (lf 9076861025044543668262) (lf 1171597)) (node (lf 135801968320663) (lf 9371846801737359360040) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810635) (lf 85221546786828) (lf 1810635) (lf 1810635)) (node (lf 9408965512754617893054) (lf 118756383260680) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8117414155484147122316) (lf 107214598160438) (lf 1107993268392165444) (lf 8117414155484147122316)) (node (lf 8523358271) (lf 6715425586424339398702) (lf 8523358271) (lf 8523358271)) (node (lf 1990819) (lf 747687708499165220) (lf 1990819) (lf 1990819)) (node (lf 3457321) (lf 8781325797102559870990) (lf 3457321) (lf 3457321))) (node (node (lf 92919941079177) (lf 117653516173347) (lf 92919941079177) (lf 92919941079177)) (node (lf 40136939708425) (lf 8265060178308352278580) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726093) (lf 138001864130628) (lf 15906726093) (lf 15906726093)) (node (lf 3539287) (lf 972886381095862292) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 972868789043773462) (lf 1204359)) (node (lf 8633859947400709554314) (lf 1117015865977405536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15772262603) (lf 7527172402059630149686) (lf 15772262603) (lf 15772262603)) (node (lf 140203773485231) (lf 1062957274601717828) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 900812293645844612) (lf 963877533110681628) (lf 8707745998485074772004) (lf 900812293645844612)) (node (lf 1482805) (lf 963856087936253980) (lf 1482805) (lf 1482805)) (node (lf 1098999269854691524) (lf 1008923970718318670) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 9372063017957162926262) (lf 7231799291609604079624) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 3556941829) (lf 878307492130979886) (lf 1062958370958917680) (lf 3556941829)) (node (lf 1116998273120780456) (lf 7895990184446622285868) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 6510338135) (lf 138001058480142) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 828752500785184780) (lf 3449251) (lf 3449251))) (node (node (lf 29140078370853) (lf 107215269249088) (lf 1153052359779008582) (lf 29140078370853)) (node (lf 12953575609) (lf 7896071250339426730030) (lf 12953575609) (lf 12953575609)) (node (lf 7986864231) (lf 140748495478820) (lf 7986864231) (lf 7986864231)) (node (lf 3391803) (lf 140747018207246) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3277175) (lf 118759605059606) (lf 4630618117)) (node (lf 1062944631225090188) (lf 7527046286976412385308) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 9371909859828724056118) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 1098987171132375110) (lf 2007157) (lf 2007157))) (node (node (lf 42334217805837) (lf 864783491928686632) (lf 9076861023945032040484) (lf 42334217805837)) (node (lf 103915996881045) (lf 7895981175048344272936) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441748119) (lf 747682759421771784) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712114393) (lf 8707610875103090622472) (lf 16712114393) (lf 16712114393))) (node (node (lf 5838921751) (lf 1144009973803499566) (lf 107764488208452) (lf 5838921751)) (node (lf 1466523) (lf 7379562415175108132908) (lf 1466523) (lf 1466523)) (node (lf 193520556818512) (lf 882790749048438804) (lf 193520556818512) (lf 193520556818512)) (node (lf 3244303) (lf 140746883989516) (lf 3244303) (lf 3244303))) (node (node (lf 1368103) (lf 918844288233209928) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 1008901980485697582) (lf 1613893) (lf 1613893)) (node (lf 2040039) (lf 1071947981182058534) (lf 2040039) (lf 2040039)) (node (lf 3342661) (lf 1062968268845580302) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1153051257046138902) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 6715425576528734748700) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100949364644899552838074382) (lf 1008911876090347584) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 69827109511283) (lf 138004682965102) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 7527046286980775231620) (lf 819749701120606252) (lf 8707745999584586399782) (lf 7527046286980775231620)) (node (lf 11437512784544503480342) (lf 7379517376979811090472) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709622509769) (lf 1071941932593037320) (lf 123709622509769) (lf 123709622509769)) (node (lf 2089087) (lf 140749837500424) (lf 2089087) (lf 2089087))) (node (node (lf 18790645768) (lf 1008913530995081268) (lf 1108015263054217324) (lf 18790645768)) (node (lf 499741) (lf 9150503889449974857772) (lf 499741) (lf 499741)) (node (lf 1925349) (lf 1130511268676403222) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 140746884251660) (lf 3490079) (lf 3490079))) (node (node (lf 8486322024707362447522) (lf 963882476215304259) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 98531217785703672605851654) (lf 864790089736650804) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726059) (lf 16846094384) (lf 15906726059) (lf 15906726059)) (node (lf 3342673) (lf 891794094777827348) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13355835527) (lf 819744752848519196) (lf 118758262046756) (lf 13355835527)) (node (lf 35737416605737) (lf 7527136358968959959068) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728659) (lf 8265105225299742343240) (lf 1728659) (lf 1728659)) (node (lf 140204444672215) (lf 6051162634893771505672) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1204243) (lf 1008900885470511148) (lf 107764488110128) (lf 1204243)) (node (lf 9076626847213796245654) (lf 9371864816135868874792) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827019) (lf 882790748511567884) (lf 1827019) (lf 1827019)) (node (lf 17249067233) (lf 140746615816200) (lf 17249067233) (lf 17249067233))) (node (node (lf 157236471513102) (lf 1008906378532118582) (lf 1098997069488488516) (lf 157236471513102)) (node (lf 516143) (lf 810743595673223214) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 101166076878884) (lf 7315693637) (lf 7315693637)) (node (lf 3457327) (lf 828752500919402510) (lf 3457327) (lf 3457327))) (node (node (lf 11342766217) (lf 123151745400899) (lf 11342766217) (lf 11342766217)) (node (lf 12101424440460528091144) (lf 1008905279020580916) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906480301) (lf 16845832272) (lf 15906480301) (lf 15906480301)) (node (lf 3539291) (lf 140747421122580) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1335435) (lf 3162479) (lf 101165136478230) (lf 1335435)) (node (lf 33538393350181) (lf 1144050655733727352) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928551710733) (lf 9371846809433940754486) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248936173) (lf 1107993270875504708) (lf 17248936173) (lf 17248936173))) (node (node (lf 5033287691) (lf 1008913529384468508) (lf 8781541981979301953572) (lf 5033287691)) (node (lf 11363716799950764785700) (lf 8265105201110486532124) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 1098999269451923604) (lf 1144037459110920270) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 206716307161204) (lf 738665108900970504) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12147925139) (lf 918841538044854318) (lf 130849266335792) (lf 12147925139)) (node (lf 417835) (lf 7084360466799689891884) (lf 417835) (lf 417835)) (node (lf 6376054863) (lf 1130512367651176462) (lf 6376054863) (lf 6376054863)) (node (lf 3178761) (lf 972867688861040652) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044026257412) (lf 963877535526600768) (lf 134154915053648) (lf 88255274414894044026257412)) (node (lf 17248559293) (lf 7527172397661583638574) (lf 17248559293) (lf 17248559293)) (node (lf 7986798631) (lf 101166211096614) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 7305793436785970806798) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 882787995705966614) (lf 9463472261)) (node (lf 1433647) (lf 9150359765465805717532) (lf 1433647) (lf 1433647)) (node (lf 1062970472097464460) (lf 7527172407557188288576) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 8121131061) (lf 140754334302278) (lf 8121131061) (lf 8121131061))) (node (node (lf 10537246859) (lf 918841537642201128) (lf 101166210220070) (lf 10537246859)) (node (lf 9002857885867424759956) (lf 7379481348182792060968) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 101165472743432) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018041) (lf 891787497708060680) (lf 17249018041) (lf 17249018041))) (node (node (lf 118209782145171) (lf 864790088998453300) (lf 108863999836230) (lf 118209782145171)) (node (lf 2056347) (lf 8265006130714777223212) (lf 2056347) (lf 2056347)) (node (lf 15101321433) (lf 118757658886164) (lf 15101321433) (lf 15101321433)) (node (lf 3424537) (lf 1062950676525318156) (lf 3424537) (lf 3424537))) (node (node (lf 56627600613383) (lf 963880277192015939) (lf 56627600613383) (lf 56627600613383)) (node (lf 11953940561512599404548) (lf 9150548926545760272430) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2040037) (lf 1130538757541249062) (lf 2040037) (lf 2040037)) (node (lf 3293511) (lf 1153052356020912142) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1543626759) (lf 100066497421366) (lf 828753601907441700) (lf 1543626759)) (node (lf 131403384971407) (lf 8264952078723155656732) (lf 131403384971407) (lf 131403384971407)) (node (lf 53331750395977) (lf 9150548936441364922432) (lf 53331750395977) (lf 53331750395977)) (node (lf 66528440279127) (lf 1099008061853302892) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 3154239495) (lf 878307491996762156) (lf 972886382303821862) (lf 3154239495)) (node (lf 105015777091735) (lf 864783492666884136) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 140754333794312) (lf 16711950553) (lf 16711950553)) (node (lf 14093884494345342271550) (lf 8707745983091911983112) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 1286173) (lf 1144021519816441908) (lf 891820483728162884) (lf 1286173)) (node (lf 12685058221) (lf 1116987273641574444) (lf 12685058221) (lf 12685058221)) (node (lf 1925351) (lf 138003206029334) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 828743704826249230) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 1008918473160097859) (lf 1384489) (lf 1384489)) (node (lf 127007083520135) (lf 9371810779537410097204) (lf 127007083520135) (lf 127007083520135)) (node (lf 9224444023324234301610) (lf 138004682096688) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3277139) (lf 891813891221798932) (lf 3277139) (lf 3277139)))) (node (node (node (lf 7305658333200028598407) (lf 878307490923020316) (lf 1107975676205858852) (lf 7305658333200028598407)) (node (lf 1369129474381430824) (lf 9150449837458353291292) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14564352197) (lf 9371954905720602493000) (lf 14564352197) (lf 14564352197)) (node (lf 136905775308983) (lf 630578719991365640) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5570224147) (lf 1116999921515298860) (lf 129754720993328) (lf 5570224147)) (node (lf 101717107974313) (lf 1144006672785195048) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056403) (lf 85221547048972) (lf 2056403) (lf 2056403)) (node (lf 17248821441) (lf 8781713103371979554824) (lf 17248821441) (lf 17248821441))) (node (node (lf 1843393) (lf 1144014371850010678) (lf 1153055658179723332) (lf 1843393)) (node (lf 12953575599) (lf 9371756733043346669614) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 891802896575283236) (lf 6778560549) (lf 6778560549)) (node (lf 3244337) (lf 972867688995258382) (lf 3244337) (lf 3244337))) (node (node (lf 12416524425) (lf 139646433083459) (lf 12416524425) (lf 12416524425)) (node (lf 13490512069) (lf 9150548929844295155764) (lf 13490512069) (lf 13490512069)) (node (lf 69826438324303) (lf 138004548485228) (lf 69826438324303) (lf 69826438324303)) (node (lf 3440993) (lf 738672805482364950) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p37348 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x77692881dca63715ec85542ed8cde15c2175c2eb05da0d02928d30b214e15dc84985752156122c85241dda4a2077298cc18f03b5494692890a4a62f169c1ff93158b0a1732928d2ff2132077c843925120ca4c4e0f29074a4a301741d4818f0b5249440ed900705ca42b496d87bb108a1ec485283a925f605343048fc8a6234c14843530f8492182a986c2e503b507760ee930b8c4642ba0eec1dd26134bfc8525307874e00c41de53058d7e42ba981c7450ea14c0610a8340a5ff169c1d8840307c90776853909903ba429297cc1870b42071297ac5a924a1077602e92fb01161c9c3cf87c107524bd483281dd215a4b6c80385a924a2421a304c48d077a424a0eec05d25f6022c393879f10524bd483287c10d5e0774172908683bb16a40c781dd047e42bc30485990c4242a2304c3a907b2128c34986d70dc242a42e78608a5eb017497d808b0e4a1fe43b587270f3e1f041d481870b424bd485692db038a401c16392f8a5f700c401692faa5f316841d487270f3e1f041ec84a3028d4bd602e92f9200e4bd497ec08b029a00c497dcfc9091a424a97ac5a1030e1c943fc92f520e94be6260908725ef0b9c0a352f58ed6070c12492f3a152188485752f1848e070a977c23f01d54bb63df92e703854bae1de92e9a4261eea973c7f90ed54b962b3861a897712ec25b8506a5c7113c85452e18492070a266c3a70af60ef2265c4cb09ea1332917c07d245d4b7e23984c8a5bb18bc2c78570a5b7167425583d8a5b31fe439242f980da025a17bc2f7065a0be296bc5830d6e173296ac5830d721732969c05f01360022968c769259f20d439b52cd897e0f9a965c00f0016050a964c00b02891aa631786a90d290f861d883e0858b01dc1f242c1858a0c9416052c78a360dec36d92c5a38e05d2908c07d24214b0e25e83e0a5830d2c1aa8b1e829313c427583850dd5051e0a48017028d4afe33c8490a57b063402481aca4c70db428e9262a5770404094477390561dca95cc59303694ade2428506a56b18bc32952b38c5e163c32942e185c24ac616d8340a55f0e0c17852ad82020512955c13319054aa623e85068337061401a822703354a9e09282be8d2f1b1c38046938d26158434b52a58b660772951c37f24414a8642e879d86421eb43ce529f85a64a7642c8793907e1e4a94dc4750c694a660c8820f004d1ee602e87b8a52f00642b852958b420f5e1d483d6a5270ea403483d8905f2094417529185120d02947c18f0b5e15c2946c7ab0e3d4a0e1f89282a51707cc2d7806f03b11d76045875d108a1c823bfc8350efd4a1e421877aa5074a0c943808aa51349ec3e847b987520f5c04587b9250f210c38f5285841a0992941c3a9030e1d943dc81c50cc20f62424c36b07191c56424871525031ff429c527f86d60e3a41ec349071d1c5e38b883ca4fb0d2c36743bb874e0eea1e9c3a907a549ee42187b8a4f313cc282843aa4ef06140cd527586a21b3a939c72d0ebd49c6209842aa4c7498c29c526f8a1e0f0421d526d8d8e14bc34586eaa4d71ba4172826ca4d30dcc0988174a4cf0ddc0718176a4930dac924526586aa17ac36952638722498640188050f51497e1c086ec83f306340218591056607e40d9470980121c24383525d8bb2106a92dc6c70cde1bac27a8634a4b314ec92bc6dd24ab214c3fd473f907e1cfa929c3870ddd49460c782e303ea076a248c3850dd1120e24184910a0d493e1488340a49b143c21f524b85120bca924c34b0721491e00e81448ddf1b1c3775245875e06340288026a48711cc283524187fe1d8a40fc843103d48fe6948d270a0d48f62c98051079148ee3fc87b4a47321143ae520d852e0c4a3b1c5a7246d1c4e3898762815b0574056474fa41a1d3a1f1c3b107c548de1d883e4a45f0ec491752358a3a149c5ae5225a44a1d3a919c5fd04d5114e22992318e321d52917c5b507c948b62d981daa457063c0ee5229820a050a913c1010285489642a87faa447048c08e8026a4430834135521f8a1e12621f4c3b107d148761d885b507d1486e0c785b503b94866285843aa42f11cc24f52158f661cb641a872c8f9b21543e64819906a2062909c8450f6148462da81da800f001c00085770bda0eec40c88350f651f9642a87e48f9f1d143fe47198e321f3a907d1cd0ff9483642a88468fdb20143f647e98e2e1fa2905c7b50ff21d82904c35b23e9481e3c6883f0e8d1ba636386e8a40b18fc1a886d0a4071e3441f884ca403083413351ff872a213a8fec0af0bc247d28fdc5ab0d2147e64298846a3df0d3c8f7426f85f60cd413751f78322064c1a051f5841a08e28f9c4190a0d47c61938266a3df18fc36851eda3aa0e3a8f5c7a30e8b212c3a251e9a3aa0e328f3c1a123cb0d7c119478b90961e2a8f1c3b3076a141a8f0c10b0c6e126a8efc3b10b5a477603d83e4a3b70a248ecc20d06be0d028ebc63f071a1b3c8ead1cd0f45474e1b583691705474614282d290131d6c3d5c8430ec91c7638e87aa8e0b1c1440485528eef20ac3bb477590aa1dd28e7c473093547364258848a3971e848e4c8550e9d471e42d8757900a1d5a429c85510a547160578238a3870c9417951c186be08d28dfc3910e37214c42a87a0872b1c6c3a54393872a0c6c1c951bd869205928ddc51d06da05d28dcc417087146de2ef833b0a0d) (ReplayFast.packedGroup 6 0x4ade03180691ee54a9619a832f05e54966013856303b148b623984c4a42312dc3d7423d8a9a182a11bc237064e08f28eec401246d476e2d69236a15f162c99050ad8706476a3a5c74b064220143cd50ab80de07cc1f2476d8f3e1db2370c6e10d2542a620c843ea14f0b641a04f1d8b563c72852c04508120be284cc52f24a5424e0c782ef2459421e0c782e50b66075a1f2c18f07c941d62d892c28927124c95b5065830e09440e143bd874e0ef20e2c1870389401e0c381dd04a24bb278ec6e10d1d3a9603c818f05de4a92411c16902511c960c78724901714242a44737830e4b82392c2e324210f962d9930c854f1fe4392808a83b70a9c2d383b103b60fac39b83e51d491cde4119313054e169c1d881db07d6202c39b8823059a3c748564fc98e4a09ec3fc87809b0b01ec96644818902141a39bc7372149202e8ee90068e6f208c0c3805b1e3a42b42cf81c50ece211440582a71b0a01ec803814d1f92123c24690ab212618a42bd83a70e6d3c7678e90a489870ec403d84c307cd3c7615385a707623c740ed4823854e169c1d881db07d6208c83248218c16154c410884510153df6287849a87cb01c41f24f1d87d64b0a6c2d309054d360e1f58762904701f41f244bb8a364962153d311054e015484c83a909763a94036806f00d6401c8328f7d030e168441185a30b4a42a48568251089e12ac16692d2904741d425d8ea5210e076c84c81ff07d617342c090a7054e01ac7be806f20ca01b4803805525e6091c2d081870752113c6c18823106a1ef43b4933f07b5360e22787658b9e182a39bc553215e1884311934c89770a9c02a800b003642640ed83eb1b0a360c1f790a52126161424683c91f92143c23f87650b2a16a42d190652152061c83a81e5049205340e190070ed201cc41a8f7d0e6e113c072809b1e3a10bc25d4765a132076c1f79093214a0a9c00d800b0b0a0fac23f83c90a1e12347e480551b0a360c2e681df210e07d483a90650b42053480380731efa091c978876510861dec13d84bb085e10b49a18f1c902f211440b42a7a6220a9a969c1c725ce0f6a928c0450e6707dc04b42a7a132421c15390a48e0f011404b44b790861cca243c83510450a9e1d481db07d641d415381ff260a025c7e48029008a00fc8498f1d090e16542d485a30b4a419485490ad049212dc38390068f6b08942bb8427264d1c1e07892cb1efa0b1c2279344896f061c1d4806701f20b340e38767108a1c1c969932e890f076c1f585cd0ae616048538225084e4bf43da87f9103617b42e792f2854f076c1f590751d4a0fbc8498585054e16a4832848d1f9205348039251001e157c6c28d83028a12dc00683af090e0f1c20d84baa4a3079492842a7a0ea3a9498581db07d60fbc84985850b9a07d483281df00ba49440258f1d01ea0034832907525960b1c97c876510861dec15380eaa4a316841d7805d1b0a360c1e4850f08fe12ec217842d1e3a429c11292511efa091c978931ba50e09ea928d31b0eca210c3bd80a901d608fc13d44bb89764944283531b8b42061c97c81c3058e08fc0a1801d803a03aa985c1db07de424c2468fc9029a401a982c041012d20a6305876d0f3e20a297ec585212615cc01d83be8f2b21543ca8320854f08fc985934304f5076e0ed82a700ee3df40388ea500f6401c03e906500aa006c85290750806169c0f292fd0e4a1fe43b592f10b3e4b0c85645c58b8a15c2153c1db2132421c1539305214a01bc832806b1efa41d4123805500da401c2d0818703fe03cc78e92fb1f924c6c99e81c7058e0c5c1d090aea5f703e40199340854f076c84c82a720ca1684752934b20ea01cc7be805503ca4bc43b288430e3e022c97d90a4a69b42a42e790a6a5e3061c0f292f0a6973a9480390a525f60a9c84c906500aa4c4c04585a107521c9c392879f0ff21f043b583d9026e4be23d8c62f0d1d0a9e75282a721491826227933903b90a9e03a8f7d00f2401c84381f50b52426402a801925f61b0c0a68fc9054e0ea417290ad0c124b6a153c3a91b0a360c18a831703ae0a9c156837f0682097485481dd0c131eec42287b1263618220eec599089e0f5a0edc1dd1d4a076c9a4c3b10b4e10141f25347831e48429a2c18701e603c478e8f7d0136091c03081c7263b4b4407244a18cfe0bda0edd31103b5127624e84ed09414bae1ad8232a5c719fc26541dba1320774752908725d6076c80392f520ca07fc04b8045212600a40ff85a100d2061c96580f1058e41d47be8247038e1db498e879f0ae61f042e692950b464b8a0edc1db25d7103485241db80ce07fc1d48097002200a40228041007e424c7e48f1d01f203c483a8f7d268241942d481db0b9a0b942b990ad25d64b6a9a1c225214d4d062d08069030e0ea412392d30e221c3c3cf87f90f821dac1ec933f827a071a99ec3a90ece21143d88609091a00dc849533b87ae4ce60729337a59e1ef299ac4fd09ee1312999c33504c94cc62b882150c1e09aa997c0f11ef94a1e9438764a65b0c9c132531588164c52990c3af00964c8298dc48d091e4c6c84952f789824bda995c2e7062d4ca615682a706814c9e2e785eca59b169c1d8840325994c962b18565004d4b9e97387bea6470ec42c0804b07fe4c8621b83c8a63f10d42178506a63b0ea43b388450f620ef2928c53f09c9)) (q (ReplayFast.packedGroup 6 0x3e1c1df92e90fe5400e0f98f769ffb04ec037881103b63ff422491b69ffb076c9688065027601bc40881f7012e00a4022803f0b52076411f8ffd00822b9c801907f21121b0c2e684e50b0205fc11b8b4704ee3102844c05f047e076c8418f1725ba026c0729211077141fe2d481f721124b5424e500380be41c478a90770136108c96b80e520fa1cd42bd9213077d3ff680290031e161124031809b08463e0698480e49e27047c084413b80ca076c990813b1ef63dd47fe88430b46425c0798f051e263ddc7bf86c309ca4c5430e85431f0208dc2218225168941861d1832505e13ff609d93211ef601940ed80f31e0a4bb4789c41d08464d6c7bc413b80ca4b440ed934502763ff40798f130136018c22483a9025a04cc4de83d50f761ef438487d5006e4184941935a82774d140ed844925a2019497992e10f761f043b6935701e64d7463785a1030e018c1d484ab027604f40e3824701b63c5483f87090fae00dc2c29070a6bb076c9688065268a4d5c97087c10eda16840318131038e091c8375357a5c21ef4967806308923ffc12380e501364d460798f0aa68b4c848dbd1b721354cde07284b70fa2118a979c1df03fe4bcc224905f00c63e0c83752f383fe4c848425251826e0f6278cc09b216920ae12381c280cb076c78c80651ee601bc408925125e501969688f191ec620ac0ed806526423dec97985a10b0a4d6c20e9357266e1b0c3eb84e5262a3e1c29985a30956210c1ed928908c9425e0ff8f769e3320ac96881db26ba01bc40881f70b52025c0ec8045007e08fc9a2805f24d64d4436184e50b9a14cc2c090a307da112478c90970136109439c535d90564b440ed932126ae49ac079900f00be46dc1f6844926ba1b0c272817f06320c5c163935f1e3241c404d9061105316841238828a6bf0a242458585091a1f5c161832305f54d7682f81db10564c84968926b01e6403c8db935103b611241d4926b091a42040c3805f048e3c5c7e3809b01f200cc385c70b01c91ce639c80e4a6b701149acc58507914d5e0ff9337905649ac84750b5848e20fa415c1db105642d47bf482b90560114399c06f0e6542d60ed882b25a2422499090090b0a07fc02f80f320ee3c7c04d87d72136112483390b50b42091c25580e5266e0f6a3ebc5a50d62173239cc4650e721f5a9aac4ab21694d4e5c1813d17454d4684283ed21054d3e5da813d170d1ec62d286a70f614d3631f908ca697152c1dd5345a00a0fb4801470ba59e1c2a9a1c499268313f421d533f8faa1eca415d32110554cf62258449213d4cbe335900ca64301c41f1531d9afe3604283426f870609ba989c33505f54c46387876aa5a301b4968800f02894c3690983b8a5db3dcc94a92ed0f794c2e21183baa6131cd496792130f7a4bf61dd854b07ad4be630e909ca5eb1adc24f52f39ef60fb47bc52f18f664bb63ea8462a5bb420c2118f16a5a301b40ed83e3012e077c0fb81ff20de417c7bb90850b420184123844925a14b6e3d0838ea5a3070c3b492cf01ca026c0798f16a5071074231527182fe13928e1d1c3074549ae2a386bd09c946de8db84e50d7a428a8dbc5472145401e22482470136168441f4f838b42091c41bc8372529162e2c583c890ab00cc384484b87060bca05fc0bf004d211697085a1048e20da421c449088e3e0a41fc0e525a2070a41bc7c10eda070a41ac5af03b120ae84d83ed212920a698e81c6904b0b1c0a348138b9e20a2408c5b507cd203e2cf9282901b01ac91b4805870a49aa401c599200d1c1e20387068ff31b2c8db47f780b64bc23fac3af25b91fce1d492da8f5b116c938419f830a067a0ccc185033106760c2819c87730e9c1dc43bf874e0efa0e3c187038d07060c381c087b30ea41ec41c3830e070a1eac3a907a90f6e1d483da8eb31eb43ac474d8f5a1d323cfc80510051d0640287408ee31e7c3b847118f3e1c4239cc79f0e711cc63cf87308e4f1e7c39347978ff21e5a20ac7f908291c3e3fc870e8f7f1fe43df472f8ff21cba3e5c82b0f951f1641587c48edf20ac3b7478d907e1e323ecc84b0fb11e0e42587828f93212c3e447db90aa1f6a3c7c8550f1d1e1e41287868e1b209438647f1904a20da105c83504151f5641a87d48f3721143cd472b908a1caa3ccc8430f311c0e42187028aa7204c2a947e39022154a3f0c80f0aa51f7e406855289d31fdc27447dd8fea13a23edc7f109d11f663f984e888e31f8c23847c78fba11c23cdc7db08e11e663ec84708f2f1f8423847878fbe11c220ac7c708290c863cd83208f0b1e6419047838f2e0c82143c785050d1dc63c382868e1b1e0c143420b8ee2082a004c70d00111c2e38580088e071c0c004470f8e1e0022388c71100114b862d0806908920f5a0eec06303b94b4e03492f8858b0ec416252b9831a4ae2945c18f25154a6e364929a833715e40cd529580d24a5292ec3b324b9499e2939266a4bf1b1c92f410982b6042231ac6c90c69085e0c882168dcf1b1c37346eb8d8e1baa376c6c70dd907660c781d883af063c0eb441b8766106a0b7c15902dd06d60c681b4836706340d941af831a06ba0d8c18d0361177e36585de87cf0ec41f3429583260a520d6c18d03594b361ab86d087930ebc1e4509380f2424a261c5b109854b0e03c92f4a4db0e14936521b80fa486a91ec3af2479) (q (ReplayFast.packedGroup 6 0x53a3f6c7ed10b54e262c881aea70f21349c1c7170d454e0620d8506a6e31d1439e536d809a06b29b0c12b0caa0bd29abc1c904c94d562c381aea5d315fc9a8525d8b0e010c0d8520d880a4c828dbc5a10385052e3ae93508207040c14a401d80e600740a551b180e605128d7c52d0dd546b603b91da854f0a9c3b5482580ea20928d2c0490361464e906819ca2f74ba494a51578ed60fac153512b809a4e1a877c1d9215a4c6285bc07905c64c62850c04d0b220ae40d950558fce12b27dec0a524b9026604c862123613d763bf827a9e03176c10b4e65805612e602b808a896b07b43924409897212d4283409988123c047ae919326aa46bc7ae9193225646dc04c90ef106e469204cd05522f646bc7ae91930b3210247808099236e39947318075213e42dc0178fbca13f01448035055a35e3d748c9859908123c048db80311f7b1ee422391a49ebb10247808f5d00b2016c85090549ebb4db404c91a500ee10247808fbd1eba00c4920917a9f7b102478083f323593d7689591af0132469403b91b708123c0404587210e3e484c3d5873721de427c7de8f5ca13f427c026804f216e4c2c8bd509f9cca398c3b183ff22f64c2c85b900783e2427a7fdc58526bd1cde2cd87369f7b03bc04cd12b236e46bc2048f011f7a015c125915727123fec3d5927b096e4e0487785a903ea4d5c072809901363d749c1919300fa4d1c0ec82dd04d608348038169008e035c20e91a526e2022c23187d50e45401e7de915708123c048d7912b1ff61eac9c090ef2586401a9abc44b23493fee8ab938908123c0402b91b70e3e022c9ab919326c23fec9c591ada2f612348d6538b88123c041f991a4a71310247808029005e00b485b8ffb270f07ec2c39385856206ca9c1d35703b94e062cd87f6a6ff01ec3b1537d883a4dee2bf83baa61715fc98553658b3200ac9b25379882e177a9bbc28905e94dd61de93738f6e1c9c045537188123c041f583f307e245ec8c991ad262e01f426a83e2a6df169c1ff92d4a6db4d847fd536b81164da694681c2a6cf16649b2c4470f7146de8db84091e0244ac0f281e721de455c85b92c3009a401e8039054a6c7169c36184030b994d862048f01029a41546c291aca6bf0ffc1e4535d8b6a07628dbc4091e0246dc85b81e722554d5e2048f0126ab0fc48d251b788123c048ab91b721de079489551b783be10247808587258606cc82a82b1200f05347fd440981e64d548d28f5d235a102480391b7081a025a8dbc4091eba44ac022804322f642dc11b822126ad401e895805500e201bc035919321de401c7de4409a2563d748d69157236e0114204809700aa01c4037806b232643bc7de844903c2026c85b88290b0e1b0c16385cd062e168c1d08624a36f44ac7ae91b720aa45ec1d3803708464d740788fbd0136017c9af807100de464c87783ed212f112484b535fa36e41547ae912b260a025c7fd804301f242dc0c282210e061ca405d535d881a46b28dbd1ad081a3d748d69355214a45ec89582f9008642dc11b91b7044246949abc423087a2aca9aac1ff22ad3c660308f18a6a300d41109276a693103402181fd05f14d162c881b2a67b0a241c182f4a673010c04b533786be47d2984c0cf08794bf60378096a5f307f4021806f213d4bce02181fd25db161c0d852dd83fe025a8dbc1e1214343bc9619156a13f16a42c39093a63207640d990ad036142462c981b2a0130cbc11c50058b2606c27c0c07126913dce0388762888700f41de443d887a13bc22148378b4201a41248447106d3c1601d83b8904b098441a4489a6aa4022240c489090101964128f7f081a0192412c82503ee01bc07985a903b208fc032840b081a0fac0ed8f050892018c84a8f1f0136108c01b8f809e0b209403780f300ca102c20283eb03b6424478d84231e0a40147b94f058816101484880f31e36076c21183eb1e0a401683991b725f13c160fb806f01e63c6c0ed8423013616a40ec823f213e3c14802805f266d3c160fb80f31e3600dc21190932142165c83984630fa61f44909881f1e0a0eea968c37d07454a0e01b84232421485629c87d90ff9484623187d30fa2484c93d92fc9e0b153478250ab80c607741259338a0c70a2415d4f7b85224a6a7bcc2150ae13dce90e933c9e0b092c30540a38146085a412c8251ee6076c03284051ef60fac2058f791e0a210c3108f889e0b4a543de87d508c6108c0798f04904b0194412840d20cd21563278496904b418c031806507d6076c97087c10eda168442a8247038e04c4831806300ca0fac0ed92e10f821db42d08855048e11243de92cf01ca026c412935090ab418c0ed806507d621547ff840b20e203cc97087bb030e018c1d48f15013600dc096870890ab4b843dd818700c60ea403680f31e2a026c95681451f8a03dc42a506380ca42ac2029062a36f15dc04d8037044a02ec90a83baa157076c03290ab080a4cf431090a2a157076c03284050816424483983eb212e03cc78d5097848e018404d8423266d42262998180904b20940e3507f870a0d02801c13118553ff603692ac9f0f16b41f44f85856a125a7b1c7db0e85211628484988dc30184422413b8d5a1b82032c1db25a2019409d806f10223ff47b18f7b00ce400c04b8029008a00fc0208f791e0a108c2d4907f25ae3ddc7c290ab0af6) (ReplayFast.packedGroup 6 0x338c0a68ce6a8db0ca419d823902ba51b4555547186520cec11c945928de036ca2b947119d252040ef81e1290552062bc80450b9e00a4a459276a8e313cc2829459008a1104194833b047251bc06d85cf28ae51c4a4085790336522e3af881928c217b2a43c24b04f552060228d7b28ff109c0488ab2a8e301140ef94711af6109c5898249290235baa38c1df008a0784a38842728fd51c60f0857903be01042e7802902b228dc2f6881d0e2652040cf81151a5d036ea2b850509e6341c6c6948701b6335c02284411c36109c55981e128e1036e683802903ce066c3af872d01b552262138ab281b7341c28284f301b5521e68380290a0a13cc0ef819b0ebe1cb406dc43f1c92109428284fb09e614040ae8b130176036ca3cc0eb247d51bea2c8329067608e4282815b02b213cc0ae924500860134220946f1c36341c66b8d43084e089451b9479034a521608a8b20a8f32acc0f29471a8fa36daa37c4f30a0a05740ad9245088251640218329067608e42e7947128f232aca379483a8fa33b2a37c1e528dd51e60ae822528f2109c589948101d65172a40cb1309f60cc40ec85b30dde2d643038b50a8f30894661947928ff368ca3ec5a903b151e612481e5155551c6021815d02b6491401481df28e20894a3b8cc328f2368ca3dc2490b36016c13d9287038551e60ae815b248a07b46f65477884e51d62bb87b5103651ce91d83bea8e3077c2e78043195651bc0f88ceca8df0574124859b00b6070c3b484870c1603ac670844b19fd51b612580eb19c1515ea3694571a0551b611082251b115176a2e824b048e36daa2ec50509f613cc2808d11049248faa2dc15d01d55166194833b0472141427994591bb233bca2d843f1ae6089ca3484251ba1516e6778dd906520cec11c850502b613cc0ae818d248a517401384411b92077c1d884270aee00dc6e6946d136e0eec04a87b719761c9ca2d546d87de07f465d545d82b60574a365459a8ba0ca419d82390a0a056c279815d28b2088c1128ce9031a4914013844119ee0ec42ad8cfb0362518467f83ed0b9626da9b5c15d01d608fc9b5546d836206342ad8026a8b30ca419d823928ba5164279850508825184a34546b86da0e3aa34c15b02ba239c4748026a8c35184212842119ed518667f84271c1d5166194833b047251640ad815d075e4914013946128ce172c455546788165196a3281e103ce32daa32cd6f03ca32caa30c15d02b60ebc013855d0a0a13cca32545d86520cec11c94590a0a056c279815d1a0636cca308027031a15746c4822103c222aca2e8e170b96519621f83c8a8c70ffc91b545d86520cec11c818d1b12340c110850509e60edc220945d11cd5186194833b047251646d98d0302ba0ebc1d88e171c5e00dc2d0806928c63624110857f03c249dca30875aa8c736cc1d88e2f00d216841d78e17006e156c0ae81b103be07f466983ef01161c7ca30c7ab1056517e0e192ef1a495166282815b09e605740c78027075e156c22094591a06517c6c481b103da37f2a2fc3af1c2e0884474945d88463912a2dc05d011551662798505075e1104a2c84f30a0a0ebc220822311d2516c67b842119fd516e1d7945aa8b3156c1d79459044a23a4a2dc427084a383aa2ccce9036207b467948cf82b6057446788cd004d515e1118ce8a8ab04cc0b95453856606baa28c0b702cd513e3099236a89b17bc2f98570a8970ed41d884c6a89347b436954478322063c13254458a361f62a21c473099d510623984d3093150fe109826aa87b0ebc1d98438a877146c9c892550a7150e628b851b18c150de20785a707d11fae38c87eaa7230dd49c854358f9e14e2069c0d302dd50ce27e84f7099150c60bb942fa44a14e2a16c3ed07e63b2aa15c1c904d150a62ea841aa84f19dc136c52f0dd509a6136832f04d150969db9264a847072417b54218dee505e30a9416a83f0724a0ed2a504cd506e2c381b4a8331c742745417870e1bb2a0ac0e30c0e095aa09c5b303ad504623d8108a80f14a41bd866b280d503e1bd85290db95036297925ea8170d340cb82a2a77b042c9de52a18cba0a1495086daa8130b8c03c9226a80f04f4a02c6df2807471c0bc523381b248caa00c77904ad4ffe2c681aea7fb19e437553fb8f061e4416747798eae1de2129c1b904a5480e901829ea7f3072413353f7850a0a7a9c8c51b27214fd62f586d4a7e70c7c10d829ea7e31bc49f7c615257d4fb60e892aea7d71c3c3f153e98bea4f9e2f88570a78b14849e253e586de1b6a9e9c63f27a54f8e06380c1004d4f860d08200a7bf0a2415f53dd89ee10fa8f4d1e90da14f6e32a812b05ed4f662949392a7af0e348ea86d2a7ab13f421f53d3850a4e9a168c1b705a14e9e1a893a70da14f463c98752a79f16bc0eb53cd8c2a0e1c13393cb80ea09aa9e4c1d101d209929e3c71d10814f1632d86daa787149c0718178a7830d5c2f086d2a77f11cc26353bd8c6e0afa9ddc41308a94ee603a8026a76f213c9dac79f0a694ece2fb80cf047148c69188454a7630dec36d93afa38e05da9d6c5b107c14eae30386dca75304540b253a7a4060a829d2d1cd24094e8e16193a1866a08d29cfc32f04694e760578162a73714949c953998e2e21629cbc3cd09654e5633586daa7270dd49c8c65d0db54e3e1428794a71b16a40eb538ba6e2)))) (q (q (ReplayFast.packedGroup 6 0x10c6c4814b1c2e340c3fb802911c91fde19d833103be07846d985a903b21014406826a81b7001c194833b047251640a58e171a0600a40088013288236240268e172882362406d87f707d60fbc3b18e2e81b7161c282833b0662077c0f28db31bfa16a40ec80db0ae2177c41293308fef385ca208d890b0e3504a2787210e3e484c3d584cd1cbe518440d8e2f0fee36cc0f894531bf91fde0ae85a10fee517a40dc5870b4e206c35b84030b9a51ee0fd8dfca8c3017402d80591c5e36cc6b085a703e242dc6fe544f829a022c7288d6100ba3614717544183ce4ba43b092d9288238bc02e83ef011551060f388e5a5d21d8491d8d83261639120a5c02900a2011402794571b12334c6a081e702963944014814d1ac23614717805d01160fc4722414b83ce1c8491c92770afa397c2458e50800f516447280070a0213cc02280410931001e003814b1a59399604d80ba91cb0ca419d823928b2001c0a588e51a5b188466e48e591ca14142798045088234b402280411a6e0894a308e649a5b13cc2828045088201040218225084e39946968d3d0122024c5598b4503c20fb46978d390b5e513c0ec4e6581260114020946f0b464b5c0ac8a370082010c194833703fe0aeca4248e59956011402085a328de206c20692d703fe33ca40dc4f30a0212620a5c0070296206c67d85ad28b2056c279815d11ca4914026923728820fa2472c14b01025164014945719d215e40f388e51cc9206e0a5800728b252242d1881b28f60fc467f547b805201740458721242648e4a3d8ce90af23992a3dc02902b60574922947a90375164008801306520cec11c833103be07940f38ced19d2206c0ec85870ace4cc2a44c02919fe0fc47254e65a8ae49dc6744e4b80ba0574075826119da07942d0936a91cb1d7c3bf827b047e516c07a462787862d120a5c225000e51640148329067608e4282815909e60cdc3138195030a15e40f393510eb6239421f8e65075201740a583ef07e2383c725804f058634f414d8a2f164202cca3ac10d0e05399604080291cca0fac07a91ad0c4238f2732c1e70af24d443b092d90ebe1cb4112814b1cca001405d842528c2348471383ff235923960f3857926a21d7c39682250052239405d800502960fac04080f5235a188472683f11c794dbe71583f11c812396a30842509163902313c007044a5164194833b047214140ad84f302ba189c9b79245009a06940fd844111ca51d2a3bc159022a28daa3ac159146e2c84a38c1151a6551be2798501093d23962138dec8c4f189c00388e526df18846cb48e5a8b20ca419d82390a0a056c279850102ba4914026858708822394a29849e91cb08946cf8ded03ca5222313c62703e25242313c007104a12d604080f481b70cdc28083e528ed001ea2c801100260ca419d82390a0a13ec19884f3066e14043fc80db04ce001c0ef936f03ce206c25a8d8d0c4e380240dc3370a0233a467986278b0e16a41f2948a896b13cc282945909f614043fc833b0662036c133800703be4dbc0f3946f088200a40088013065208e4313946109f61404a3a8d7b1bda382c2c384b507ca48749b184c8902b206c91d83ba8c4f16641d482250b9e16a4a388d771bda161c2bb87b5084e15c440a88e50c4e1c12a38c5a9066e140496183e528e2161ca45c57128ef514c31a547189f60f2c28084cf1af6352c6c9842709562d4aa37c05128dd4dbe00381df06760cc406d826704d613cc27d85050a021fe4a2c801100260ca411c833728e2522c655822528ee32fc2d4858525860f942b88cb119b618d496a936f080e331c2638ccb0956111c5ad5477a91632ac19d94590662036c1359471005251dc661548b86760cc406d947f81e209aaa38c0f119ad001e19d80db047e51641948239000e00a4a38947f195601140218cf728ae33a42bb948aa8ff089413d877d102e48e43da819b28fe01440228cb2a8ff330c0218d7aa8e314142798d0719ae0894022844128fe386a003c33b0662036c133823f28b200a4003945728e215e4a45d27719cf3d743af400786760cc406d826704d6516419482390a0a056c279815d248a1104026815d02b6491411f8029000e339ca459493044a09ec3be88170f6a34dc0a68d551bda0b8c965549399ee0fbca49548b82ba056c922808b0e421c8c909877f04f60894a3dccf70aee51841dd4ce79a0e386c1128427156607b4700400782ba056c922947b00b201740ae815b248a522c003814319ce0b8c6f84ce780b2001c25a9494800f173c67380071aa952562e78cf31bda001e1128427000d522e02c805d1c66358c25a8e00a8f701741f59493291651ec719549387d651ec67d548b844a09ec3be88170f6a382ca3dc5b5058951c6a2b8ce91b1a09ec3be88170f6a35eca37c04f1a5a51b60ad814d1aee352c171814281b75164194833b047251bca2b80db28e251b46599483291651ec6b7548ba8de51c4a36948306520cec11c945901b6515ca45949183ea35daa47c51d286152360278d2ca9170574555824b01d6343aa36d47128de51b4a41c1df28fa5192a36d46d06520cec11c945928de036c2e794570af2066c3af88190bda10943bf948702ba03ac690546da8e20ca419d823928b251bc06d9457005233a4655857903ce49dc3ad87ab28da520c676805b0e6d520e0fa8cf2a903) (ReplayFast.packedGroup 6 0x1c8c3ea930d28110ee60f68725000e00ac1dc81e7173e189c705861d26ca386a313c81b07720ca419d8195046623d4313946891eb0ebc194833b032a08cc282815b02ba0f1c013926f11c111862be8e368773206c0f68725000e141419d815b065213ec279850102ba0ee4119931d08c2077ca32945f031e4b0c1f28d4b099e364c25588f516a651b4013948d24f111869b292408773206c0f687250a0a056c279815d248a10ec1dc84610fe707ec6f8446182ba056c0c6815908c22acc51388bf004e01340d38d39022a2b32230c1e5251a369a1dcc50509e605740ad92450876206c01581ed00ba1fcc3dd87bd0f82484c39587d50e4e399405e808b03be079423084470772386c69b8d1888c305740ad818d08c22d444ea851d004e14e40d394310ffa2fac18d874527511fce40d81ed0fe6001a69bc8251b451fce02e815d02b649140158d591aee1fcc69b8d43252a0f5c9a58da29a87111c224861d0a0a0cec27d833109e614040ae826728f134de895805d02ba056c92292c30c3a34bc94184471a8534be9988d368fe744ac6ac805d02ba056c92287b70e4e022c0f28d2f25860f947358d550fe6387a697c15b1a5e05346a68daf25ee05146de84a30b3a476a735c05d25864844223861d1a87522c6a14d7780ba05740ad9245005637b46bb81e51b3e39ac3e9930b0f661cb47328d15104a3804986c44708c54c2e0ae815b248a0ee46f64e6ba4261cac1dd8e650a9634541eb8825088e38026bbc15d02b649143fb8dec9ab301740ef81f103f6367c97085a126d6345240dc02b03da001c39285810432088440d87210e3e1c8c909927b0faa35dc30e8e6b03be07ec6ac8df09cd705740ad92451cd6118c2238df11c16514c2668e369cd7386c70084cd28a639aa6bbc50509f613cc280931d1aee017498581f525860f946a587f31b254c2e02e94651ade4b842d0936b1a1d35669b2802b02b60574922861d261a386a40dc7251036017402d80591b4e35649618df0903707b4110802b0e4a022c0f2881b1b4e35fc946cdf1258644ac703cd59029a34e240dc1ed03be0884003815b02ba381c23187d124f60f5c2cc881b248a490630e8d8c9c0f07b40f281df0442056c0ae84470892206c9228d6f1b1a520c1308d0e903707b41108725000e1414279843b0c3a206c6a1cd8d1c0244ac6a1481b8432053440d840f02b6134c30e81451ac5206e085861d103639525cfc3f326165102392c0070b022e7c27d85012482381c0fa872526c60f94264943707c53c1670983f31c81381e00386231c0d360e0ac81809a03188c66e4b9f9b06001c30e8f051a0232dc65581ed0676056c194833102ba099c66b8249173e49141ff8233196608845884b9f999632ac28284f30876330c2118ac10b962e7a782cd01000e16040f6815b09e614040ae81df28ca32fc922912b26c61262680c0070b0207b468081df03ca367c9b18dae9a0307b40038f0519da016c680928d28c2022c38f87ab0e6e502630e8d06a51b34047828ced00b607b40ad815d248a0ffca04944f1a0e022c94687369a033c1467f83f319ee34042468d8529013c166c18f04a91705346b154899b560fcc6d154779c920fcc70d4f0583da001c920861d00560ec40ad815d28ee0634013804d2912016c04587210e3e484c3d587371c92386c6a184231e095226a3b815d02b60ec40c68027009a5216697814d1a9a36146d75477805651dc6d58da31ade4ba4985d20b261551de015805b01161c8438f92390f561cdc6c692e91c3551d66d58da31ade108c1108b44a8e733b46db8da7264a3442a2dc26728b55186015803119ed517e0f38d76a4e749cc05d545983ea32faa2bc301057d513e017802b19d151060f392e8a81346b407a5331829a3552992c09b089e42aa8edc05d07b1397e2e9928e9bc3069c1194d318a8e0e840c049b582b6057499248e584ce03aa40dc58109e6140424f92d7101b157c2fd47f781164c3439041ed800e06963118de88297101c36185cc80a716a42e64007a8b2001c0298dc91baa01440278cef1bb235cc1138d3106520cec11c850509e60cdc21f8dd1084a122c6f082c305362c82029c00719de3764a2c8329067608e428284f3076e15dc213844100a6089c6b98dd5009a010c65d83b7005213cc280814b034a0eec3d787ab03da06bc2c8849e83db013469880431976056c0ef814d1a9e3714965814503da0b1c25f8d9b25a637320d2c3eb07de20320a5c043197601341948337034a06ac0a583ef1b9a169c9b187f7057d052e0d2804d1a62010c65d83a7005205641dd87af029626d45728a83010602c4a3a414b809a34c40218cbb02b605640a68d4f1b8a4b2c0a282fd09ae0602029c4f30a0a0edc220800719de3764213945906520cec11c8053009a052c6e247f787d64b5c6ea414b829634c415994771641052e1db946e80a713cc28283b70882001c6778dd9084e15dca2c802906520cec11c8d73029632ec02987f71b8920363b18dcc8fef109c2bb83bf0f6e1c4c0cd808903c62d146cd94091a9e04cc5a984d31ba9052e6b98159146e00a40208d31022a036e0cf94730ec1001ea2c8329067608e428284f3000e340c0a584411c2e036c669804328ae1fdc0498e2f1c8a108c1f68b448fef001ca2c80db19a61fdc04991da8fef001ca2c80db19a6)) (q (ReplayFast.packedGroup 6 0x112c41f4139830e1eac0e181c10aa204e43814d598a5205da69bc06b000d274e99f83ba936b01d407548e593a60014035872500e601d403b8331066e23941f589b526dd23964e9861d000a01d403b806b0e4a01cc06c88e50c4634da6a1cdd11c921cdc6d54d3782b213ec27981811a5f13742a44d2d86ae1b4a683c62319d133fe67f81e51b56111c6d34cff9ba2111c6e64ce99bd207946e04b83827a341a472c4fb06760cc413383370a02160431187d70dda0bec2678ce911ca33dc67f8b8317464d4c683c66b1acd33fe3038c4118de306413a813d1a9d33de6ee81e51b6d33a655f8ae715de2b5c5748607280d33869338cbfa3960e3a659cab31957112c2248e32968b01f49ae4ac18f460e2a559c50509f613cc2808d21247e111c68e49d3800a274c03780f493a703d427d84f313a6360c311854893a700140368331066e023c4dac5810d861f5c17d831692431124561491da4da186a472cba9189209d46cd81b9183d206e29493d9238e49a2392c005001632ec3928caf00ea0ca419d8d01047201546698cab044a34b465b8cbb06760cc466b82670492206c0ef88cf84924c6c39b481ba5da5194555472581b203d2230c2b309350ee601e857f25d2482c1dd4005877200120f6c55b0ad217ea002c00503da0cec19881f70b5251fc0ec423d888e108c55941ed8e4a07b400388e503da26d4198833b04ca206c19488cf046600140ac823d0aca23344368221016e35fc48e91dd24f108f611e81ed06620cec132881b119e0014282815b09e60574566843b13a611841f580270a0a13ec279850112421d8c5604acd82b605741d78045004d274e11e81ed136a0cc419d826510360ca44678233000a14140ad84fb09e614040ae843b08c2009c4e98acd080a2b065608da6959b141427d84f30a021d8ca3a8ac183c24c724e9c09301222afa4dac3310676099440d88cf047a00140f68cfb19da338467481e1048e0ec40ad815d124226d40139237012a22b2490c50509e6011421d809301222b0c55f84591581206e467823d000a07b419d815b0662057440d872504ca274c6768ce119d20784224824715862484048802693a70cc419d872504ca141440d8329119e08cc11e800503da001c2798cb3197e10ec566842313a633dc1108093168933de6b792b71a1e1684224809b048e4cea4e9c15b02ba009ca348cf713a532fe198833b04ca32cc0ad815d008a009c4728cbe99ef08842248d0e997f246404a9467115932ce0ad815d07da2b3402280270c3a517446689210442210a566cd7b1a32368c1108449048e2c5247ac33b0662516a40dc7250676001c28284f3075e10ec11e81ed0662206a467c23d000a07b400385050676056c19884f302ba063492280430876009c23087251037099440d88cf11cb1874a2e48cf923e248c21184491a31206e6768ce10f03112412389228e4b03c40024461876200140f68cfb1c16108c07883b11b4e0cec19882651a3a091c48f423d800a056c0ae823d1c4e0ec4230818d0086009a230cdab19fe00140f6833b06520cc411981db0442078407882651a42091c5558091119d08f66d5800503da056c279850102ba08f423081e103b637d49228627a25607e424f446199fe07b400385a100d205740758d21013642d42278e490c3e393211ec33b066203c41324005800a001c3118e4c833334f40a68d5c817b07942d087b8800b08f447280bd03da1c94003846108b200140cc842319f6206c47a41999c16111c30e8e1a800b02f411e88e508c211640f68725000e141419d815b09f60cc4279850102ba0ebc922861d11ea2b3498e8e3303ce0884313844b0efa1e0468e872b24724b6407581990116099c002818f0172009c08a804f1a712b3628284fb09e614040ae805d088e11246c6923f03ce0884075808b047e3f2247ac8f519f523960ad815d289e4914a304461847a1c942308cfb07e207b447285991a0e392c07a48e58f7207940f38ced19d233cc89592c32901118611e80bd03da1c94003842308c2382c1f8861d1c364d940f281e71b4635ec6f6912b258634ba230c23d03da1c94003833b02b60ca40ae9245046618740ae815b248a141427d84f30a022b3498e8e3303ce088431388e50efa4dbc91c935109161182566c62302ba056c92283f111ca08846cb48e582ba056c1d788eb168e0f0c013423d9a02001a05ec00703da1c940ad815d017a32ac4728cb3248a330c30e823c95670fb401b846325061f4c002872b017508f666383ed006e057466b84470b324c949868caf0fa61f440759213103e08fc11e83ba91cb07b405e8cab0e4a331c003833b065213ec2808195044208cc47281df28ca32fc96183e51962133c66d84ab0c3a2d6c2238cd691cb02f4194833b032a08cc65581ed04421c94663833102ba0ee466b8447156a516447280f48773187400340bd800e07b4392850502b613ec279850102ba0ee41f883f326de33ec705848d248a34e498e81e7044202f43138a278c3a38ca313c15d290e09ec9778d1c817b00ac3be872b247202f408a8198877307b4003872502b605741dc8cfb00ba189c0f38ce9248a518467b861d242223d62238d068c4f01740f6815b02ba189c674924528c233dc04587210e46484c3ea83bb261a152c68387b9103711247258ce08c4f0174003802f0116) (q (ReplayFast.packedGroup 6 0x3bc0024d278c3a001a690cd2107ca001c0fc861d001600140258da31b4e0fbc0148db711ea16644728d109a430f9400381f91a6e18740db8029001623d46a08d1d1a4220dc6934d4180b606dc045871f0f5649ec39b8d4325c238ca69bc00b000a012c699cd3307de0fcc7134d339c160fc470743e5801600141f292ff00963c1402d802903f2001c045871f0f561cdc30e8e5487cb34cc69b8df90a02002c00384fb03ea4b0c30e83e50992487269bc00b25fd34ce0058005008e5212698c1f526c5343e0c68049004d33fe02b80ef1a3933de10c80d699df10dc7074ced82b2057468c8d0f086e08c406b4ce99a1e07746c648e5889e1ee2304c07701e907e600381df1a62334c00281f90e4a1824699807501e9182667485a50c12077c2c08d3119a6001400581b300aa07e439284fb0662140430e86b10fae188c1f28cf711ca0fac37682fd0d260f742638cff029633b40f28cef1b9a37449418dc899db33b46d58da72506368a674cce90c1307e40ef8d3119a61c94002807900f601cc30e808919ee001402a8d3703ca33bc6898251013618246e64d37a8e6366a683c301028d33a60ef8d3119a607e43928d070b5234cc69b8b1519d134de68385a91a62077c2c08cd3000a002c0d981f90e4a34cc159912b0a0213cc24d4d339b3e07946e24d079a62077c669800500164bb42c081b3003607e43928331066e34cc17a8d0706760cc403a81d70c3a09aa699c18d0b020cdc28082b30c6a4f9a669c04919a534c60fc8d011a62188c6cb4d3183ce06921f2c33b0662421c9e583e49a4b51946cd8d7303c632ea681c43701ad334e2c68231036107e60fc806d0efd07e66928cd303f2077c681840d091a4c14035807101e60ef46fa8d151b3e37c46f683ed1a6d34962c081f903be0ca427d83370a0220fc681840d012e01ac037807101e6349424582bf036634c426a84cf0b4a4c52698c0651b8a07846cf4d25877a34cc6fa8d151b3e37c46798ded07da4bec6a84d0383f237e2669c06f0efd12d6076800487fb0944227934e83f3077c279850107fa1dfc037806d1a9a353c0f08d4b24ba44ac0fc84b5093d32ae202840d09890ff61fe883f801600fc00243fd87fa04ac0ef84fb06620cdc280877f00d601bc0388581107e32ac20686c30fae0bec2679271062d32ae09584fb0a02131c6d781e100c920fe30e858100e201bc0358551011e1f5a3bfc0f30009154627d812b0a02133c198833b04ca37446898dcd1b3637746f28cab04a212ac5da43fd83be16340d981b104620ff4002808f0bee162a25ac40b0bee4d6a1fec2b103f251ba1dec50509e610ec002806b00e237446898cef1b9237342248d76800f001c722427f87d60ef20e0c05d00624dd209dc80924ed02f61f783d6800f02f400380f31a0502f666985511bfa001c68180bd0096056419d83fd1b1237640f384b51a4a015c01783af0662022c390871f0e4648e43d5877f027638bc3c08db304ca20ac123854b038209fc13d83ff033a0a141a38369043629243ca874302cd1e060ad815d031e01f4013413b87fa36240178dd903ce12d4692805701161c7c93d84491f061ee40ee83d51b66167472d84a31cc6399c172813a817b12d469283fd1b12001c681850506760ca40ac84f302ba385c21c803d0f0238bc22483ed046a376406b883f0016334c0f380bd1bfa1ee46d9859d1cc607d41f2478187fa362470b857f007a13cc2828439096a34940038d03107e334c1f980570f024dd258ac1591a6120fe19d832902b2057401f823501ad1e060ef83fd1b12078c6d98d5d1bf91d762bf803d0eba49da1fec0071a06056c0ae818d009220fc6d98b1507fa49140138e17076238bc03485a11bb21e040768cd3006207949b54781800e340c0ae804902b60ff46ec818d004e0ec4717883f1b660cec1988d2504ca1e021fec3fd1ac235046ec43fd87fa38bc58a883f1b6604ac25a8d251a6e37626a0c3fd1c5e2c5441f8db300e601b46928cd303ca1b8269bc33b06620364224824700fe09940478ba087fb015458a883f1b66001c68180490a0a0564279815d00e201dc6698d2507fa385c21c803101ae08646ec824703ca3f2404543fd80ee34940388cd3162a20fc6d9833b066251ec6ec8265048e079455f83fd1ca12c5669b8cd30aa30fcc2a88e171ca235842468b149a6f34dc1f580071a0601240388e2f07da385c0fe92ed019e4d6a69bc0071a0601240c6815b02ba491401383b11c2e0fb4717483f907e01bc03c8d6119a637f48958b15829a350241fc4b503e205740ad818d000e340c0248027076238bc69284491bfa0f9404c92c3076238bc27d8501099e358425589f4896b001c0778d02800f02bc25a8d25107e34dc58a8cd3000e07946ec4007962a334c25a8d25015e001c015805b01161c7c93d87ab00ee01cc7178d611acf168492892d29a6f36cc03a8004907f2c5466980af107d2c5625a8d25015e34da25ac0af096a334c58a84491c5e01c40034b159ace36cc06c850509e602bc21f833b0652056419882391bb209941238a4d175602dc58a4d7788460fb40478c689acf12d466980af00de001a25ac0d9015e12d26aed2c30b5213ec280807d07ca48dc1f48403099120fe28284f3087e0fc41f98e2f1c2e16149af800b000d15461f88e2f1b0a39420e1c2510b36) (ReplayFast.packedGroup 6 0x8da6cfc2a50681366e321882f0fc1364e092816e9b1b0a9411d4d898d0615c26c1d007046d35fe1b491ec9af71c741c74d77a59a042c31b849c9ae70db40bb4d6f86c6035411c46178c2e4de26b3c13d0a4605d23dcc35f03421ee41614d6389fa10e26b0c5711aaa074c1794d5d866a08ea6aac6730cfa15c26a7c60f0c2615c26a6c3ed250520a6034882899d3144467448af86fe22ba0e1c0610385350e1a594489a830d349f94cdd8c9e33720cec57d03392e7e0178b9e817b017405e4d338a4651520a5c5850295349e29493b09a430d3c9d4482b80c220aa3cbc3ad0f2d1f1e1d687c68f330eb43cc4787875a1e1a3cdc3ad0f3511c61d68470850f062c143477183161dc2386c18b0e19082e0c4820a882b0eac20a4d1986a6514266bc52919ad32de1ba8cb69a2b0d5c0b34d13807a4dea688c069236d343e1aa93f49a030ec483a4cff8696475a3b2c44f0b32092c3b24cfb80a24012408c40b26b501f603e881099e7014495c4cef86f64724429852919ae05d432a812b099133b61a785390f9e4ea2674ccd30b1a06cc671c12302dd3376144812528ad336e294884710a24724429871d02ee503c125924899af0dec36d4cc786ae1d148e68165277a4b3265dc1c9255d32de2909394996710e421e8cb189fa02bc24f810b02c532be29683850dd52e0e2858548962b146c29c4ac98c9e126a559c6f924bd289e1af8159019642b4278816e9243145c29c48f5864608d2472c523026605d2457d1f10745200e29c87f7a4aa1b6a3f9c38326ad1ee619a8325034208d2050c26704d602849dc478186be4e8415e4725865e0c8c391c5f7047110ce1c386150dd10bb633a82ec85af10b4219850685ab0b5c18e82d48e0f102c7b946e180de07dc38345518b4a1abc2e644b582b60574687419d853606720fcc00b246d069603980ea833306640d28ccf03f201ac25a41f986620cec0d2877f00de0994046807103f238ac6ea8d231b5e091c4908e4087cb38ac70983ed1c8106961f281a500e21dfa1f2c3e5080606921f2c1990e4a03bc0cc8007034a332c6c28cb119760ec419d8331066e32bc30e8cd704d6112c125876320ea01f466d82fb0dc232da0d2c199000e06942068d00877b03cc10042a7807a15fc93b41a5833207e4003833b09f60cc419b85010c46187437681a50b5216942dd8267054e0014392806b00da133c17d83bd28ba15446a743bd95922b145c18aba854f06942d480070c3a06640fc90af07790696003861d0c4606640fc81a5000a42bc1f288f5054e37346e88ddd1b363724689806907da200a153c2a7000918260ad815d115a22bc01343e599ba001419d833101da07dc13581d8834b001c30e819903f20cec19881a5215e0ef403780751976331c6658cd7198632bc1358cb307da092c5d043bd854e03cc65d42a781e6331c6658cd7198632dc1f68836834b001c30e833109f6188c3768581033207e4392806b00de06941de945d066201bc19d806b04ca01b404685cd15921abc361833106760994194833705e20e8c6c18abb09b22e0c56241a58032002c00d83370a02122c2c5944d0c6a1abc046931483330a9c0d2936f000e0a9c0d283eb010234cc857848d000a03d4039819907e2381a0d2c081034a182400241a581de001c30e82a707d64dfc1d883e50f020694a2e83310676099415383eb000e42bc19b94891e0a51dc83a82fb086e0fcc68c8d551c3e112c370c2cd170d10de6fa8b151c990a9e37081a507ca07e40038a27054e1ee46a08d7f005e349c71984370fe6382a21bc18f03f2001c0ad815902ba0ebc21b802701ae015403a821901163474391824b1eb91fce67f87f68f731b841538a27000e1ee43f98cd28f730a9c3708da700b6069400381f91afe00bc045871f0f561ee23fbc02f01161c84909815902ba1d74472937a854f289c07783b107ca1e04153805b00ae3442153c3b107ca1e040d2815d02b61fdc013818d144e001c99181f90c3a0a9a3fbca27000e4c8c1d883e50f0206940fc815902ba015403b861d054e334c11881fb01ae10746f680310fed0a9e6718ab31c1e350c01882a699c705640ae8d8d1c3600bc3ae808b04321c8406b921326f92ace0ac815d1566086406b841d19c61cdc3b4876b0faa4b64231808b089600c468c4ce39ade368c017937326f52ace4678d6f0eba368a513c081000a18240fc81a50dc2001402a8007010233ec015808b0e3e1eac07a80751b4e1ee639b8a268dc31ee4015802d0dc2513c671912b19e51b8600383e50f7200bc0188003034a1b840ed80ef19da112485592408dc3001c1f287b9006206940fc815902ba08c46a080d7086e33bc6d186e101de34623dccd271a2a01741e581a507ca07e40038d211a8203bc045871f24f633a43dc8ab31966077472447b980ba07e404587212426001c0ac815d0f7235742cc821901ae107421b937b1c3535060f88cd29a4303bc69083cb0f722acc6598d411b5534de00d92969a4316642d08db69a2b01740fc808b0e3e1eac0028081000e187407a807500e6350c9b3927b0f5601746db8d671ac533de0e5826491cb107467b43e587ca06960d2800687cb002c01481f906760cc41f28d210b52349c69b8d4d04d607640fa8df11c0234542cc88e49abb1c8438f923924f60f5c2a5859924ee36326a6c00b1a97))))) (q (q (q (ReplayFast.packedGroup 6 0x127a3a5c2850e9552d61a7811528f751ec69045f9834617e411b4633829a3af223dc3810dea52d214ac63308f60a52a49c37f06b6524aa69c36f298951661bd9458a9a30a4417954cf83920e0c94154cd83920e0c900540986de502223ec47d0c693fde77b8ff7029a4142a65c6c905260d02a64d1c910a64262a63c345297d4c662909318a95b0594966810b295953169ae8d20a9870c141d154a7863e0a0ca5354c189aa4b7aa5fc36f071d52f63d0885327890b4632e82d09a230ea468854bb826605420b1c74502c5349e2918ca484df04ac32a85fd04dd0b461ba82850a52335c69392a110b20364101879305a20992a5cc62f0d2152de1bf94b5861e0e8a91fc385247d52ce1be8303074552c62d38570a6230c9417a4d1180d24c4468854a98706072418194a90eae216c66b940f0caa17f4a0e54a986060dec2948d5902ea036409594a90fe552be37a86eaa95b18dc9b851c386fa1bd433c91c2a9570dcc3c791c9059e05c40db80d904c952a619a8cbaa7634ec43a340a784be029aa53c2f3036e0952a45d48b1a41525e2c69496a94b074413254a385d20992a50c235293f0124a4ec5870365526e14894998c8a4a6aa4bc043036552568e48853236e0cd484c5493841a47f442b875121314ae608a92b8a923161c11b548d8bc210f2a45c74d10a247baa44c7a324a947f61ab8745239a47f284cc37b2131359e1b98d66a90f15543295485908e48128fecd1523fa1b4aa41c63f22b952063a28164a8ff0144848547b8e8e1e3414e5479827a148c16993d102e951de3c68752a8eb065c84754738b06194aa37c37f074551b690382a0a8d3213c1ca8d208c97192c2b8530b86ae4c2c68a546780924d12a32c3b5075e125a998c049008e0aea651cca3266230ea651cca3195219846524ca38cba19ac65147738ee61e82a30c2bf009a0af2a2fd1c724e15176294837b02e935661bd8d588883143c22084fd093d516e022843ca7cf4f9c02182ba8e831d040aa5459871e472c938545788924462a2ac5fd01b209a2a29c5670abe1a52a28c73f0ea5513e269847303570f0490f4121824206ac16054498b661a52a20c07904d150268eb86dca80f06440c78266a7db07449f6807304d1500629786eea7fb43fc83782271e514fd61b08d93275304949d453f3a7a20b3a9d7d40f06f614a49d753e785764e740d853198cd61b7a326c2890c9a191c6b053018d964c02921c47309a6143c1e084968597214c9a783732392214c6ac82cb01b21e54101826a85970dd42948cd7059605d26e2c6c91b893c0613582650b5e4c623f6c50f2485029e0538f0081a7144c1b080d2895b1fb425653dd88f6141a9e5c22720dd4ef61a38390a7731d4c9d8c73f02a14eae4ee89e1004d4e2e327851127154ea69ce91a505754e8642386d2a36f14a41bd91c910a646da9cfc38527f94e7615d8591057d4e5632a84cea71704949b84e639cc61d429bec7570641053e3a9873f029d4dee2fe937990b61b7a9bac85b0eae23923b9c85319ad08a63b98228a6e313548e7536f8cf20bd29b5d1d525994d962108d12a6c7143c21c536187021be41d1530b8e9a4c2a9afc4ff09e212629aed1eb071d4d5e9b88156a6a74e7c1d152ff9d8e431c0f19080854b0d7c15292fea54f0d7c0d392a6a69f17f4a074dd59baa1d4a9a5c35702c94cfe42c87170d394cee23c86710c8e37e2962c37b0a524b14a0753319872196c619528386f64a0a992c28905e109b632a826ca56f02bc95b53239d8e4c767ed814d205d4c6e8e49270a00b0d5c802530b90a21b5297fc22d06814bee2dd8570a5df4734966529d866a08ca929d29d24a54ba62d28690a5c3148c1bd8cb7027a4b1296cc37927894ae61ab938b02c90aa61548340a56f0e5468a52af851219e417952a7807e08ca941c20d04ca480406c85fd2506356294bd3cf28261ba2946c06f26314a0e8e3940ea4f304c41694d938a22364a938c52924d1497621286d2a4670a247ae90ad0d9248ca92ac369071d494e09b866b05a94946085939ca48b0cd4161524186961b4291fc68b0ddd48ce14490ad07061b2c6b0521d834208da30cc61924a5482e2fb8236a3e3113c4fc51db8a4a4eaa8ebcd7b10b946de66b936102e942d60c98ddca15708341c38615086637242d99200a133503c9198d58a0eb109c89b50058da647fc68a4fc98bc24cda7c1c4eb27b93de6365821106813d761af81a90c9a0af2782c6f1257d39ae3a786d49ccf080c11a4e63a39a1b4a72dc15b05164762728c3571ca20592069c12101a539468ff92cc8ee71dcc3a44e4b8c6e1b42724ccc70ea1391603c81d89c6f046c09080269c67149c9344da78a1e369a717c36d197e2392713c3c10879387e31b8e1b86c24a9a70bd1cb02ed174e2e982349c270d7c19a82a90465381e09b81509c030cd4193833b1ba137f60998c329bf30a3431a4df5857a0afc02681b09be323dc47d85708e831d043d44ded8a4e27e26f2c6772131377614580269ac7143c1e08d63092d376693383772801375639f81549b131a246c44dc984ce37241354217882e106410b4dd1a3ee3de41a04dcd80924bb26e4c0752631371614683409b8315642aa86949abb3574161475f90321d7a6dec34123ee08442b84db7835208da6d9ccbf24d136ae8e5838a9b4f0f0421c4da3834e) (ReplayFast.packedGroup 6 0xff668b8da107fa380a99cc3eb267134460c38d109c2b385471683ed1c854ce648d9338aafb1234abe491b83e2246aa7fc6c90d8e16cc34746bb8d920acc35d94fe8e4f1f0439395b08d2f0e8434b491b83f6246aae7c65b1ce9259e4e4865d12cd5736260868ea9631b2c36483b129613396015802d19c9246e48d8def0b76202248dc1fd1982572c6f983ef031a161c2dd8dc71b421b2c19e86c9066615c4ae682671c0609242e5891aab9b188470455cb8d961b240c683b10b0e52c2ae4c4270775571e71283ef19bd57166688e2d07de3852ae1c09b0385274e2258b8690131b2c364818d075e164c2b84469884215dc4e98468854f16840f0882b10120a9aae0c22324ed3c7e1118f1e8b1f163c8e755bf8dfa0c2ca3755bd80ce12ac1ed400187da10842bb83d700020eea353c6a7256956ee2e782270bd94d062879341093d541e1b68345050a0e2ca8387a0a6f314a41bc92670c0e1d5c9bc54a3866a528aac9c36f2b2556e62fb8624a95f0e04a5755b782624ee493455b586320bd206dc57f01b5519e01c857d033d399615994668ed320ac732872d0ed14a1eada919084f301a41248737250e09e2adad17907da468aad9c0cd087956c602d81e501154a4e2d09292902b109c01b88150f6956be1119106ab5b00f40cf51d7a3ae4f92ad5c509092d13be27e84ef092d56a629593beab4f142424b90cd89ea1522768ced12116078c86655a59da243fc0f3908aab4703cc21e47f78a361fdaad0c50f092d567e03781d8a6a70d6c9a9556986b255a41d1559d82620dcc70b51cf8a1213448e74d5d86be06846ae43fb81120fea6c6c35f066a3632acdc535241e4b32a46c7fd0e8a473468a8d2d015e5232accd34b260605d2acbcd2126062392acac51b06960dbcac8853aab270d2c58a95919af6201aac7c3870dd156362d383e0ab174984a5f5589868a0e3aaa6c0e32461546e03a947ca9970dec0bc52af86f2200a419c8330cd9476e18092ae8c2f085430b4cdd86f2476a23ec36119b9067601c819c85270a4c23e535d867606642f0832904714a8601781da8143501c050413980be04e292bc375254148461f69210901f01a440743c387860a2c01350ed86924d72861c15b29953a9e753954c99b70dac66d4f958a36495c29c4f8da1863e347dc82491f29430e876951b2185561e1aa86d0ab0b0d4c0b3558386460bd2ac0c0150016035a92cc18f24b14d769ae8166a1933b040f190c09d9343240f28ec8aaff442c76083ef222555f624582beaaf747fc932557986da2392abbc7451a2a02bc1af8239066a331a8e2ccc71a2a0cd48e254358a3a50d241ec36d107955d6a9885ccaae71ff429d5225a44a14eaab8c04b079155be1bd84baaa8b551424f556d89fa13bc24d556ba76a216a3fbc7f70a7555a619683230579559e0f081e71d6555760c6955c9b270d846c955658b9a15442d39442851711dc145556381120552a9dc28d2a75558666387fcaabf0d240b3555d832208d2aadc7f10cd9556609584caaaaf17840cc555586f6523aa91d52322393d5611182211ea9554e2c18587057955468e593bcaa4f0144a93554f87421c02401c51b1005553683b90c303c63b0aaa5c361216a0afc15e818d1c6d3a9eaa58eb503c23a9aaa5c1e703ca419aaa4c499093619441e44f1385623c4aaa3c3771c2d54c60c69530aa8b48f41605543a8a637042fd55419ace266aa9fc0c9004d3c4e91e953e85170a2c789480d8aaa2032a17c51d285e05caa9fc2b3093d54f632882bcaa77192494d4dbd86be36f2a9cc8ad04e622aaa9bc3230ddd41d683a914aaa6b31445a08d1914fd54ce6098d6718bd54c60c78200aa5f1d1468c552d86ee2e4a9d1c35f274554ae1968323058554a61a5838ea44b48940ba4e178a3a50bc0ba4d9f86da385a155c2ab1b3d41fe363828920fd549e1af804b009e3572a92c335064e0b0aa91cf2f084e442aa90c5870fad547e0398075264937768fb8ddd0681547628e853aa1db092c12390ecaa37094489251e9869647a2798cf31044e41daa8cc51d06da545e29d922502ed50c628e836d286154562f58d42aa2715b42b18694a133214c8e4820d07064262a83c3772a0d192e322864aaa2334648f593bcaa1f0ddc472425584e2081412a550d850a0454a3b950903c653d2a3bc285069e04549389477053954261bd81312a1153661ab8745239a345436980af29b1542e09993b911c954269f99270aa0f47243c7879502e20934167550588e633baa81d1f90da537f60988dfcaa030dcc93c54ff8b22194aa7ec30703924a943f954fb8b1a06d2a7cc511093153de0c980230032051417d547986e651e2a55c19715c14e668ea8848a4534e643504ce3826252aa068c51106c60344671407980f248a298cc375263152561c19494a7134e249ff92bd19e64db422054f586ea14a4098814f829e05d2a79c67f0289530e1be94c2a9e3094486354ef86961b4aa76c6710cf64fa2120c241059d49e63a9879324f153ae1b9837b187553a6102834d0f0535be2fb8d6ea4f30a1493c54e781020552972c56125c953961bd9375a6ea4f12a71c5310a0d09be06c826ea9c306cc11b41a3834608da97dc5c325f5537e054841aa98319dca6054dd8a1e141c217849ea9b70654a6cc5e1046d4e3e1b8938ea9af080c11954d58216)) (q (ReplayFast.packedGroup 6 0x8f600088090b5208f2076c2b301d9121e2a38696847b000440483fd047a36742d18ddf088e4a543de87d508c6375c20e8486847b0ff40008809096e168c02e8001101216541fe823d1b72111c1eb87bd0faa4c3420e8db1090f101c91e423d87a600044048593123633ec1fe86cb0d9206340f288371cba334c2d284871cda00ac407823d0bee48f225bc33d066632f465c85a304ce336422382490b722e82243ccf1106e34221eac0010b26246c015848719c907760ee8cfa87a7178448d800119f60cf41958239101216e40eec0cf2479070602d81e5119d03b6789849a8003572c000400384920702000c0ed00023834018800307fa12dc718857708420eec3d9881903ba0864993854d1c6907760008e0d000612dc718842101da00c41fe857707761ebc2c383a712361b2c364818d26aa4bb4009857103ba38e41598df281db000c68b800107fa1b2c19e86c9065606342c395cb1c1a332497984b71c6208e4210854d1c6a0f5407683d28a9b188471f44b78002572c3118e3e87a7112c68f41dd8b2a168c2d285a91c6a38ec6d485cf0c52061c38241c183ca016c9b495b080070004ae58e2880030004a4f85870002070436586c909e213fc0c680030ae216a46d68dd303ca33343138df68007246c00992ed00020cf419584f109fe08e46fb912b0a9900060ee81c107fa246c36586c9031a0f4c2c385a30ae2004c976861d067a0cac3108239000610846f580011a5620944e980ed19bd000e3108e68800315dc031844908c648443e987d10006205c909927b096e0004072854f04e217b22c8c063089235321e9c3d30b2239743118e6e8b230f4c0e0859119b2377c0f28e031b7244ac9618d45029a35922c8c1dd084217841e98d1707fa1b2c19e86c9065606342c392f307aa112469480ed04711536732849e87a7345c1e981dc890f3c4c67a43d3888e16641fe891b0d960cf436483330d8e06342c386bb0ae234dc4dd8a0113aa108421185c70b2227f43b281d9047e09ac24383d30946196ca7f8098890f1eec3de9213090e182c2a68421084634141fe930701da33523b2cddb067a0ccc6da82670492248a35dc4470b52161c1fe86cb067a1b24199818d0b720f5421084230b2236d46ed826704922e822c8c91b19a64e120eec1dd1c32188c71241dd9c221d9470e84470eca38742cc81dd0b0e384468b83fd0d961b240c683d50b2210944138cf90f7e0f5c02e86ba8ecb07742f0858712361b2c19e86c9065606342d18571002606c411c891b104a36940e08dcb03ca1aee0768cc48b23161c68b83fd12361b2c364818d07aa372c2c885950b4616a470e8da50b9e4c3a2c8c6cb0d9234dc2f18e250c4238742cc860b047e0924a3e8da487ab31a44ea95c883bb161c70883fd1a3611240ee87bd0b22372a0eec0630d961b24363929507ae0f540ee8da50b2a16742518e1d251e38844dd85c70d1d164624387651c3a188471241c183820ff448d818d0b0e164470886cb0d9222ec2b885a31c3a111c57345919c221b2c36485b91c4a15c43108e1d088e230211ec5c70b7223242b841c19a2e0ff448d86cb0d92063411e85872ba6070408592f526be1aec6fb423d847a527c723423d8382042c9af81c10216345c1fe891b09e213fc24f8591047a1ec457284e115e91ec648d83fd0b2208f456b845b0f612b5e56b8aed09be2baa56bc4e109ba2c1a3d8cafd09c22b9a2c8c4d309a22b94575845b15cd08f61fe891b0d8e08f42c887b115d21374580845b15f11ec6363865b15de1374584845b15fd164657b865b15e108f62c8891b0d962b5c66985fb04321ec4685861d047a39b23d8c6c70f612b5e36387b10131070668b83fd123657140e0842315ca22fc36586c9031a161cae441c1ab8a246c99c90a109fe13c424b8d17123642841e595d515ae32b40e08cd30af6398256bd12b0b0e0ff448d84f906661b1c19c84ff081a4d245778551099e0bd45748ad7026619ac6b441c187fa246c6568cd303823352aeac58707fa246c36586c9031a574e2108ae5117e57262dc8570ab8b4ce48958df6aa9f00dcae4549f8c46393a9c2c6231a1932b61fe8cad1a0a00c430e93671a114ce627884ff093e4d7c35d8d348d2f1b0434b52f589e213fca6a45b38d921b1c2d982e50d213c4e02693849c8713fc278849693a7370c0f28dea8e47092455f43fd87d60ff4391923d13a6356e6ad83f107de38426adcccd07da33124e9c3fd07d61c8c91e95cb199238341f98e288e47274c48d804d0b0e06c4067872293a7161c1f5891b065613c4363833909fe274c2e685a30e46334ca4f8d170c4a356c24d82bf0a8e553a6adc3fd2b960acc2458df31aaf33441f88e429a2f246c3918cd30a0613c421c47239236140c278872319f610ea4e9c3fd2b96246c27884ff13a651fc97a95c493a70cac278833909fe193c24d86c3057d1c8e19e832b0e450ff648d8043293a4ce403595cb00da01bc00d83eb12361b2c19e86c906660ce40c682652ba638541fe8e291a3e36a46ad8dcf048e161c2a8857105f638ec2d182cd13a638d21fed3392b96574c036806f00d6006c1f5891b0d961b2427884ff031a4bcc2c385711a2e3c4c2aa8e1506660cf413284f907d60ce427f82f11bee0fb46ab85510b46133c1fe55d387d6574648d8cfb247a345e19e832b2765) (q (ReplayFast.packedGroup 6 0x1f262798a050d8e544c25b893306ae38bc4d383772b2e23944ab87510f670d643d7c2890e5b0bf466344b78ad2158c2ad856d0e5a213c1ca8d191a4212da396c5690ac6156c2b69265240a12de6f890ad12ad115604e803b07620ebc1da88c90ea212042758455140a1314a25868b025625e41b9817489030ebc1da882c88ab128c01d84b7142e0ebc464883b0e7a06fc00d943701022b5a1fec6371ca102761fe803b037e134c26e809c87fb00ec4078dec813b1f54502403b88c614f404e803b075e523204ec3cf013a1ff409ac745239a34542138d2c813b118c29e403b88c614f443183cf08c606fc1d283af0ff61ff43e687e50e8a47349a58d15259a34b401d83fd0af6120446487af0f66279c26988190e5a18e44ec810d0a2e275409a80bb013602749938454879f0f3c25bc5c7037d120627088c8879f118c4718481079e34541e8c7450ffa14f21e7c0af037e0ecc25b83cf24de27521e7c46311c6120405784b70f920ec41d7915f037e0e9428c853b0ffa201c3a291cd0e3a4d2c9668d2d240a042c01986370aea18e42f0843d10c6251c46484d313b204341e783d1124623a405885e527d5248e1d7843d1c1e38448b88d5d117e44dc1d08317131e42b41c98275123d1f261d789e713fa10f428c85e10a76483c69644b7815e118c4718481037e156c00980b5016e02cc49189fd11fe172c28c84130a761fec3fe87db0f924734a6c8429259a06cc2f1862b052e12da491c46311c6120429e80b3016e02d405787fb0ffa47349668d2d240a18e420f85e3096f473469685e1259a15d43a2934b08c60ebc8b888e3090206fc2e589d3096e2304476910b2aee4cdc1d0892304ea265a25bc3b1075e457c7078e110ad2158c2ad83a50ada14643ed80fb15ce076c25b90d3030e01a42d093ea95cf03ec0c294670eb61c0c1e8879893a7156c00981b329b22352471c3af22e2384470789c4890312040df83b1075e274a240c1bf09a6118c4718a05142e0ec42b683af22e2457c57384811f4227e4227916d1e3a45bc32d8b07143912061d78e0f1c2200941d991b1090240fc7f5814d01e23b6a583cae7140a285c32a866112f20e1431086ee95cf0ec41d7915f140a009400d86e322de12ac0a2903e8dc7158c2b686e30d1d238e1d784a58a8e45c2231c1bf08c62bdc47184a509c21f4c47184a50cbe134c26e8ae695f313cc2788af895cf246c3a88ae695f349541c7897906d642b44994ae7940a009400d83af028a55e4a728133208a269c37c8a1c8fab147c4fc465f89ba285a252c8e3094a246c32f44a591c6129432fc7fd15cd12964718ae70ff647241d787451a2a02bc8e68d2d0bc210f447184d313b20ec44ea8d33089611248b2862122cd118e0df88e311762bdc3e98ae70ff61ff48e68d2d259a15ec1d787451a2a02bc2f0843d07fa1ecc40c84e113ce134c4a189d90c724d2c08688630faa1cb43d7803b0ffe1c5c3f283a508c604d499384a4826b02c42f287030e0a04d41e8865f096512963a28d150f9a02ec04d809d08ae1f6c25286a095cf134c5734af789ba238a3e9c9e10a1e1f4a57ac51913f92b9e4a1853891c7203c1d783b10b8e238c4e9c9d310761cf42078081142e2b5e56b810b02ad2b5e1d7849d0c6e1a8a4e9c3af119127162a0854523c5238e1d789c511c614e24e2c3af0762103c28a8943289604ac04083af02aa232439e49438a32145c4fa491b86ae20de3a291cd0f63497468a41bf906e27143d8853d037e0ebc471c7fd11931d148e68d7726951ec641b89c5037e26ec22d87b1136d20b641684969177108c210900490c347fc6964837837e203e1d783b50a12203c416c499105718dc0858e50901f0ebc1da95aa837f06fc415850908de1d440bf957913112026363852d23c511be1d783b50e8a47349a592cd021618dc24f41bf9056128c40489b7101e271429c87fd0e8a47349a58d151a324b34696810b006602bc20f80b311c6178421385e70bc61f64237846d0c6e21841d280250036004c1d7802109ca348434d89430c86357499b882d1176496404b8705037e1c0a415c809136e203c43083a5004a006c00983af0042270426889c50a721ff43a291cd2696345468c92cd1a5a042c01980af083e02cc47186370bc2109c2f385e30fb218ac07d87870fc2002469089431aba4cdc45d9259012e06fe04181bf1d61203e41589c109a2203a415c51f1375202640487d30a16203e4e28519137520261d787d30a162714a4685388fa70ecc1d7943d087617843dfc0af20091ec61d983af076a143c24b9363087618dc2f080af26151d9676490f68007111c00146bb8d72194a34bd1270956409a313c0f31ea6076c110911a85bb0b7485345b59056153c2f6459380de4c122a6d531116912de0c785711a6e004c84943b988460ee21fec5772a9d0f5611288ce81db15f41108ce726a1000e1f6917b26c900060018df707aa246c000947f0b2613c427f80ec87ab246c000947f06560ce4abe84870006393a1e9c35723da34b211ec4012641000e00180010816574400040038002164c48d823d07a63c4c1ea95cb000220242ca83fd1a76168c2d4802d1b9e38d40018da887ab08f4ae58cc887a7330411e800110120f4c2da8df287a708f41e9891b1bfe334c6f98001101216541fe85ad07aa371c70180031b41) (ReplayFast.packedGroup 6 0xa14330947895ef41f483581e51d552b9e8f5816495af45c42138f56943b0a2417e82be93f30d2c92a49d385120bf44e2c37d05e125e62f588fa9267116ca124923ab162c520b9c0d902e5238e1bc8f949193027426e87c8918b38941f68e4e917704ac32a84ca912f0e148ed4863825646ea400c45b132d1f4e0be87d302fe21fc1d2803a8fa71f4c37b852d10151f4e430836f077e223c29287d310ba1c74a9447d39002171c451836f07620ed49f293c50caa1f4c44b4861877e22a2404c1fd036514360ac850d101120b64f69265120920061d2817d0f911f4e29584c48f930efc44246978d2e44523dbc52b098d1e0688b9073044e3cb2389c3bf10fd1c161bf92848dc71afc2e6465f877e227a2bdc5792b8111562958548874b0ebc1d2857b08aa07fc89c83ed22910e961d8857b074a11522bdc45507d6006c00980968a8b08847ac44f38b3a56f225bc35926c1036e01e80da89034b9c1ed445587620ebc22a8edd1dce0fb4777445587620ebc22a83f107e6458222ac3b1075e45a41f7918287cb14741b99224877f00ec09a809d877e0ec41d983b507ca02742a3853f0a860fb471e8e3f0a0d0f961d883af09020f9422a448187620ebc70a445587620ebc4e29286877f0ec41d983af076a0efc94385450a8238541f28506877f0ebc2a3853f0a86389471191e28503088415341358902077c01d83b1050204d41f988bb07da0efc77686210c463bac75f8ee90aee1154751803d044649dc3af932688ab0ec40fd942c877f0fb40ff83b1096e451a1d2c1ff228104d6140848100760ec409a83a523060fbc77781fd03ee076c871911b01e2189c1538fae874b00ec1d280f3077e0fbc77b86211de603bc8f88e84877f02bc68a874d10a234b42f092cd0c6e00ec079848102be0ec400983b3075e00848c48ee50d7a285c3109205230e1f4c4ab957f26c6499406b81c1034243740fa8780874b120401d85690ac6156c1d8856d0fa60e943a688511a5a49942f084271be23d2c1f7823703fa39fa1d2c7d30902057c2b485630ab615b49a58d19021637c4690895703420d7c8f3833505760c240c0413583be00ec1d883af0a7a1ff43a291cd026a4d2c68a92cd1a5a00cc057857b0bc210f41df87b70e26066c0ed8d21128e0684474822503fa55fa140c3af09e645c41d8915f050202bc0778d151f421d143fe853d0c4247c48b64281875e13cc7078e1122e20ec48af91690902077c2b485630ab60e9400d80130ada3d0c1408edb00ba1af4310862322da442c8b585990b9e0f5411290d3200e076c11b81850af2066c6f888ff0eb614f438287fd0c724bba140c3af09e645c41d8915f01e23e8414085e10c3e34b48b6884f089e1e7c29e89f885030ebc279910b1e8645c4240916b044a115429e87fd0e8a0ebc8858d21075e3d0c8b58225087a120414088ed243a252222ac3570cbe1154a458a168cbf15a42b1855b0ada37c490e895689e713cc1d783b10076459c25b8ed90c4618848b286e301de197a371c3af0762458c8848e0b1c1a006c0098f41087a109411281c111d2360c868465f89e60ec41d79167007618848b284b71c16383407a8f9f015e112c32f44f38902077c01d83af07e213cc77180f303ee03c47a490db22223e9c2d084491e3113ce01d83f1075e188431184b71ab6330c770844709e602bc32fcd150e8a1ff44fc845f0a7214548f1850f13a913ce1d78edf087a39f421289d4896f188c1d780f3087a12dc4ea845f13f112de012801b0026008422c845d2755120601d83eb0036004c04b803b096e0fac2b1855b09e63bbc2408ef689e70fac2b1855b076213cc1f68ee709023bb2279c3eb0ac6156c1d78ee309023b7225bc03b07d6158c2ad83b1075e13cc25b87fd0a7a0fcc1f891670902458225bc03b075e1d148e684b71a2a34b405785e1087a022445f44f38076022446244b780760fac2b1855b075e246c09a917122d2120635e85cc88f70d7c0d0924523cd11be430934a88ab1bc437e8a1d29a6269a21bd57b1a310fee1ad847a85030ebc01d853d0ffa23243a28d15239a34b411285e1259a4d2c0868d2110021f141ab84370502251c47483fb243a22fa140c5190a7a201c38e88010f8a1fec20994250fb618ac3cc877b07f60a0493f827a886f0fac1d883af09460f3427291670d8244d21e7c18903161e0a0dfc3592b7d02762a3853f0a86393472791e2807706fc57b803b086e287404e81bf004a006c009802108aa13c4279850f27560f3c2e38a16879f0f3c09a885700764e4c4bc846f19ba27e2237c4b71265115601d8437143a06fc24084e10cbe134ca728a04886f00ec0df8357004a006c22a84e10cbe134c502948b12ae10dc275846f028a1d446b38e2f11ca25e44d3836705fa0d641d186e326ed10de00d8437109e0e5468a80af000a06fc01d845509c2197c21b884f072a345405787d509a61b1c3e491e28fab0ecc1d784638a1e10ea21bc3b3075e34b42f0936308aa1b1c23187d5086e478a3eac03b037e1154270865f09a61f261e78013004a008400d803b275604d43d1948b12ae281423183570ad2158c2ad856d0f921f543a6885124ca37c40a28af90266269c407c6f920a11f561e78013004a008400d803b275604d43d1948b12ae0d5c2b485630ab615b468c8df115f2269c1c086f90dd5)))) (q (q (ReplayFast.packedGroup 6 0x197c45485630ab600ec31286fd0b9a15dc09a89050a3614d43fd87fd10a647349c9920511b223541be8303051246da09ac17f0cbe178445486250dfa00842bb855b0ac6173401d85eb13da146c29a87fb0ffa214c8e693932b0e48144b58637128e0c0c14481351c3622222bbc9e711fe2bd4a124569844e088488e402191d205fc32f8013004200ec0bd80d70ad2188c2bb840d01ea036441645778026008406b83eb11520ebc8b4919b223646742bb8f528ad3156c45485690bf618922bbc577102923b612d82dc91d305fc32f88e9081a23b406c803b105b1474a47853906f61ff48e6882c91db004c0108db901e923a62b4855b0bf60ebc1d8840f25e605fc32f88a911da275422d88e91bb2111c88a8223213537668928223216523b645483b1002600848d59123231642c422388ed04423d646dcc17b01ad36b638a86d29b5700040ed82231ba527564ea85eb11d9351619e8d449b4b076cab390c8915322a432f817d1152197c464c8c90fa526ee82f906f03ca3a824dbc9b713aa117c4dd49b788b611744db48a9915217f46c1c37b1f2935ee6d59578891f123c15d48a9807622a44d9817b10c135a68b8918907de3bda454c621007635a44f688a908b62802454c03b1ad227b46bd853b0ffa47343a283af22e218748d3882d15ae109c065955f115135ee01d8519140132e61ac8cb89aef088c79143d187a234826b4c3b3075e18749b14d6581b24eba6aed503281d356e22e86b69a9b032c0b74d45800208d269dc353044a059a672c51128c9255e1ac895693fb0e0433c830505ea0c944ecc6f5298523ee1b188fa935b0e240c044a7936e27044dd8413094e4852485c1331c2d223e8e692408077223c684888f121600ec288834b02b21b1c8f1852f1c5e2762485c88f02b21b1c28891e30a5e26b4485803a935b00ec4fa898f86da2524490496f8a7225261a5959092830e1c672490b88b60d2c28c853b06da5642451c45b0a75223e01d838921111c4e1df88a28d6f0efc447403b8e2600ec35b88df86b20c2c9b046b78e2600ec37c8025070205ec00983af076a04a446f86b70d5e127c27594ae91bf0ebc24e855b075e0ed424c84eb0d4e1baa01dc71302f6156c01280130ada0ebc1da88df007604a4329849e80771c4c00d8021134e21fc30a80eb0e261be40bd803b077e223c43780e31f69237e38983810df205ec01d855b0762009400d84eb282e1bac46f8359134e4d840a1951306124efc269956491bf147429b87fb0ffa47243a288df24d20ddc933896f11ca49b44fa48df90de348448547139282265c01d86c70a3214d43fd91c90e260564684898f284a237cace926712c642b448b49419292265c01d89410a320ec48c4853523461ff48e69205135a1354270899f079a26224a4c941132e146401d86f1135a18fc1a893b70da1250e9d287fc917f0c9c9b0487f8df20e0455986e90a5e544a3e7c5370f9e348243ad0bd2262078487a403b90ea0a5c45f855b004a006c009856d1a1200ec43f86f924da04a40a28943070a0c1433c93112985250e32983af076a2306287849e90ff22fc684887e910b0ddcacb403b917e342443a887f1a121be401d888f08ba22142e585c7052e156c2b688a30ca60c54a41403b8df20a5c2ad83b10ada0ebc46089430ca600ec4fe863f23320fb48bf494392de0e04a138943123f0454adb4875917e5674684887512de230443c4875917e342443a887f923e21fa43ac9a71292230443a4d298bee4c224abc30b0745247e4cb88c188ba00ea45fc533100223044ea845d136e172c45f891f11d234a44ab4d2b832e0a14a5a4d298df205ec444926d13b2269c4a38ba19a42065c3a194b523920c7447249a785fa12da48fc3810df227540bd88890a321b1c1ad83a3134e251c6908743239249a4933896b123e505c106843309f64ac24d3c6f907020d6c1d1853305fa255e4ab896a9183200437c83810a66117c22d89bb0b9605ec44788c106b60e8c4d38d2112920bf44ab896e934f0e041d1851d0e861d1c8e4873f24d225bc93682fd13ea25240998979822a0542460c51d111e23042ad80250036004c01080d711da06c468c80b70e861d1c8e4873f24d225bc936814513ea04cc7868f0b03ce0552400c801131d255eace865e91f7032c8fa489f8112055a32fc65f00260094010801b1a124eac2888ba1134e227c1b6834b0ab60ebc1da838f0f46473492086d30c6e17844bc849f01960494a70489f91f6255c1df889f024a2e844d388fb077e004c01280210036227c68493ab12ae0d2ca3587a3239a490436986370bc21ee44bc4d1f82ae1cfc3d2838e942f55e409993b891f723ec2e48a1691f72e844d388fb0c7e0d2c90293a710a20c746bd4d1b84e6345e1028d0b81c63762684c3b3075e1444066843a97430efc5d04cf9819a364a67ad1f9281d339630a826a940b4754a3548fb91f6197a4f0c513019a05ba47dc10b198a281408583b5075e144424f8cc511f61adc27248fb82160ed41d78511093e18dc66284d5142e23ec66284d5076a0ebc288849f0ab615b432948fb9b26033406589e111f64e1c6874cd9868a38ba662c3af076a53e2661c387240132e617e92d0940b134c502817b134e32b61a58e2e98d3032c6c94ba182f6227a50ec35914392c56144838526dd2c1ea5e94be95f3) (q (ReplayFast.packedGroup 6 0x674012859303be00046cc84f109fe37ac0f08dc30b524b5424f419d804a077c70480011b3239640a585a91b8601660f08dea804b382435980251cb2067470480591c7e0ee4462858509f21b1c27f87d71cea0eec6b684cf09562c12012c3b900b238fc70484f909fe00942d2887f0ae60b9c263819d0e4500961dc80591c7e13e427f8025098a133c0ce88c507774294221419d80b238fc2d983b8804b39d41dc80591c7e38240ce8d6d1cb200940ff8cdf2b8e05341dd40259c12016471f83b9004a39d40ce8e5906660ce4581865d15b20bec2d48723829623120cec0250772016471f8e092586370c3918b030cba4b4c3b392391cb20ee402c8e3f118a00040ce8d988e47016471f85b39c1207fc221ccdf07e2393a012c3b900b238fc70480011b32128c0128dc30ae639d433584431cb24b4c0ff87672b8e48e40cec48b091a39cc0ce8d488ae71b2436385a50d1d110e02c8e3f07720f3432d8afc804b128c96194ff00490ee670486c70886128c35983b91b8607d4a7f8aef2b9e2bb21dcc0131c12110c35986cb0d921b1c2d98e6f0b460ee42e185710ae6272a359c6c31cb115ce25186c90d8e1a3cae789c68773004c2d98e6f0b46110c25180591c7e00046cc86cb0d921b1c45c8aef0ae215cc2c28e2507721d9c96982c70cd61a6473a45b38b6617f40db833d066637ac13387228b67004c2fe81b70d960cf436483331bd6099c124891925f5110e02c8e3f1c121c9c2218e6f0b321d743e0876d0b66370c03487371bd516ce27c84ff2586133c26386b30b651d7694983d91b86019c9618d6c8887004c39380591c7e38240008d990d961b2427c84ff0b46110c45c85710ae6161471283b90f764a4c6e192c3099e16fc2d944438002110c6cc472780b238fc70480011b322ba4221c1f503fe370c66f8deb252600bc393405980b2164c0ef8e0909e213fc2d392d5093e13c427f814b093501667048e5900b2169c6c2848d029635b46a481ff029a337a1ddc48d1a910ee6909844280b30ee466f88a900023664712857f007a39646f58d851ada0164045875d0e42088c9098e690776107472c8e090d961604698861d0bf6370c7378219119d0ee64548e251c9e37ac0008d99077221e2454ce251152337c1f98e4e9153169c72c8e0909e213fc03881ff260a4b5c24f48898d920ccc363833905e60bc42d295cc891f0004364832b0672123ca39487f8d921b1c974487981e634322c9cdeb03be00046cc81e703c2337c2c98dc290df11cc26884969003004c1c1820d051242b472d815d26ba4cc4013951f29491f4e1c094008cbf0cd419382ba8ac7014467d93372121156e00980c32a7d02fe00980c5017d1436009858d1cbd12d600984b500090ec600792c8874b0e941d88f5308423d121d8c425084e45a21d2d19b1eb2108c8b9409999ba471c933403b8692495200dc7a128d5004e00d80130a1a00ea009c0131192060200dc01b0132134432f84d50026134c0c083b10a7a1fec8e483a50a3a22a42b1855b0fa6265c93392691ab2245c4b180d9285617323e9c01b0132134432f9593074915b6403871d076b0d2ca3543b19a1226da1d2c01b0132004c268865f09a626cc50089cf06da11744a4853c8133004c3e9865f030214746628125013226cc4af834503db51ac93085388133004c3e98181198a049432f851d074a006c1da81ed132e262468488012ade14e430387fb0b96171c48b8cef0632525404c41ed8fa6197c1d881ed094f1fec29c41eda392214c8dd88bb27c90276ac885388037004c45484a713ea149c00d809d0cbe060429881590a22478c0f68333067a0364071826b1255027626e809d1381129e291801b094e197c26f84dd013a2724a7289ce894f148c29c87fb239255e443740259ada12ac73a401b804a006c0a280130ab615b43e981810a6205642888cc519ca478c09286531a12171c3e9865f074a0ec471684a71abd21be00989b3075e267a430c6bd0e0120b6a18926304963e5240ac52d0dcd1f561a494be8f930e14376403b8076197a1d9c37d07651c4e17e924a8d6f3e5ca78912c877f0dfc9004279a36643cc124912e8043032c119401380420efc37e817f0cbe22a400d80132b721c4c2e38097136e006c2b1802106b61bf4a6186b7245608641c488a907623bdc8c49121235243a40f282788e2717241df46b780420d6ca6188a90ac60dfc10694b71b9115deab59390877f05ec0bf865f00761c4c430851b0a721fec35b817f0cbe214c9c88cdd077e008443c909910dd0ece17e9376875f0dec47240998ac615b434883b1004a006c0a184cb0a61015e1c086e88043026401083b324de05fc32f803b004205ec04c88610d6e004c2ad85cb03620fac20e80ef075e14f40ed87fb2392214c1d880f31ab2503c22791131dca079c02b43af82fe197c01d817b10c20dec1d785358896523a1d7cd8310c107b6aaa8a1080af0ec41d7915f1dca3ea4689803d00ae4dca04cc02107660ebc9b18535013205fc32f8d5b013207b407987d5004114d6684802083db0ec41d786231ad102660bd87c8804305fc32f8021136e008445485630ab607b404c85cd026b1bf43124099875e04d40f6916b0762461401088a90ac615b429a81ff061e0c0c778887f0d220fbc4e78967013114d609a81ed229504d62f0802102fe) (ReplayFast.packedGroup 6 0x33949a585090e86472468486f31ca226bc31b837b26e2565c4cd4d0989be33c4660899b12be2394682c37b135d33c6284845499cb0db44b54cdf8a12137c2a443fd927a14249a58743239255e44a683fd26e133263d1946a998b1f544ad44898912426a660d54112c12b0e0118ac3032200640c98cc10682050c098839b2075330600c8023028604c46a94cbda63632d63a18d209607214438e958895fb14bca604ac38032008c561814315fa04c46a84afd80462b0c008815915ea04a443b947112752b0e198818f0032008c0c98ac295eb064c0c6864f05792bb62b2818f0ade064c17882f7070a1a3a574c8fd0c7e234a573c8d3022a21a2572c52d282d2b1628e85290a4e327a561c2f1157f53cc179449191721242558c6150ddd22a60ad815d004e352ca2343bf808e035c21c849519f60af2118cab106fe0d641d1820d1cb608c419b935d26621884050423195620dfc1ac91f7041a08c48e081a91b8a0efc72d804910f202822c4d0351fc205347664231877e0dfc10683591b8a2afc11882c10b1203bc286c26b115209921dfcab1215a0dfc8ec820d06b2479c11981a7077e23fc0738f00877f0d64106837f1b8a0efc074850c877f4a8c03a83be957f0834558835906fe2afc709935d06812afe1bf820d1562011c72d80a106fe0d6431083a295630d641bf83a3004a1b2c3648ab10c42501c2dc8570956b000419e8d450466187c0504ab186720004a9e4aab8cfe53f2508d3b12695280609e866106e647424faccbf02e927b628483c12432137427e849893cf0dac139951083ab075413449d58bfa12ea4e7d1cb24cd2726139884893831a1c34085708e370dbc9e2871b0fa926e61a593d6936f17f402b450d841a09948fa850d046526ce1a48ae70fa9267e3a291cd2959265e29786e693130dbc4b5c345298908be3a291cd26964784368413ba392499a02dd54d24cd00be01781e300b604ec0e2422d845a08bc1a049678b4a18c42b84963844a02ea43fc55f06020a242b0855510fd257e33c8cae91eb083447a9200929301dc1f14947887a33cc0ed492b8a5648b21e1c51d244902962ea80a50835004e00983c2922f004caa54905802636f247fc013216923a60098ddc91b3004c71b464b8026192a46ac01329d91936009864c9193004c6e848c58026380245dc013246522e60098d888143004c05042ed80260bb2454c0131cbd222600993e890ff004c6b048798026353a411c0131aa92026009944c8f83004c911476d80264f8a3aec013253115c60098570804f004c013473783f65482393d2370abe106a359c6b31f7211248c646b3888e112c7d546a580e247722d9c3012495164e02188088ae7146c6d6449781de110a247cb0b01c62c8a243c10110450eee1a58d7f2481067635292b3093100960ce802500021b2c19e85030d920cac2788497091e15cc1dd86bd0c4608d42a68dc70b26330424384c3091a10e46fb85b30d660fcc6f746b395da2ac431f82231cc116ce0008d7d1b160fcc2108ae4890f000419e832b046a2b2c556848707e60fc42d982231afa4c5c6c045b39c324c5c718454d802654c497d43bb8d9200940ce848f0ae60eec2d9854c8b271acc660454d8d921b2c2c98001067a0cac19986210e4e063ca0386230dfa08d46e3854d0b7a1acc65a454daa721532393c0130d921b2c2db85708d6700040f38d788b27004ca988592877700940ce86c9091e15cc1dd85b38b0a390a1ddc0130d961b241dd448f8026000436586c906560ce415e95530d6a123c1ddc5b3296215c42d485a50b760eec6f945b38aca55d22b9c6b528e5130e0008d791c0a0a6c69a44438002110c6ba8cf1044e376a24bc025067a0ccc2d984970b5207dc72280f10c4209aa24bc0250c4200942d9819d0d66125c19c833305e61aac2b9813f09861694036833d01e6140c27886c704ce03c43938623087e204470a89cb123202644dc472780260cf428180ad0d961b240138571008a160c72140038006373a24bc4f909fe125c9bf84c5028d1c8e01181428d6701b4079850309e213fc35e848f0c4610fc408849f0d66040444481428b6700940ce80f30a0613e419984f1067213fc2d986bd24d6123c311843f1022127c35982f1092e3dcc26746b380de07dc98245c58b5207dc94645bd83c236822d9c19d1bf5164e2de85c4892f1aac43f44879b56391a221c001090e110c6c54487844608846824443844a33aa0cec013033a16a40fa80250d921b2c0c785710b0a4b542438e42833b00940ce86210b4e1afc27884ff090e110c98b92d5092d110e24381ff0c46375c72b80011b0e36c46688e53044607020cec025090e0672001cd9d1ba6376c6ef80031b950ee60008d9d1aea078c65e419d804a1884012819d07720eec0ff833d0666099c00986cb0d921b1c2dd85c31aae15c44e589b91232181c72b43bb89fe13e42628001067a0cac19986210c46099c11a8dd71b620eec221859304922afc56183cd1589164e0008d8f04463972221c00108850eee00083bb088707846c343bb956a2ac41e68ab68773000419e832b066636046d483b90c42188c1338e35046a38c46e782490446078455543b9800236040ef81ff1992373c017805b0c4638c42bc822324ee1d6c3d587370c4238d20cec6bf09f213fc43f857305ce121c26340259c12))) (q (ReplayFast.packedGroup 6 0xa861dc800306fe0e041b3895b120224dc1a88285040a1e143c682a1022a05ec45244f18772000c1be83810b9215942ae856f0d22194c897818f218a006401182cd028640aa24ac00306ce1252261c18f031a09c40dc819720b9125e0cb827121010ee624b800306fe0df41c083670a3a0ee44ad890112fe24dc1a88205050a1e0c3a892688773130c00183b906fa0dfc48780190046050c098839720750ee624b851d09860ee434d800306fa0d9c0c18019004613c436d940f0c52165c30084ff0c82050c2de885f0fc2242caad45bd831e16f486382cd205d16f60c7824902624072281c5fd0d6e092c1248f8e89ff125c001837d2b3a24ea278c00306fa216c3ab84f124e224ea278c8570e8a000c1be945f02f6348443b44c38736000a24bc3b907fa000c1bf837d07020d9c47b8a1912ea24bc4a98495850a53a4221c75124e10efe98d87428773000c57483bf0bc20e041be837f06aa12541dc863f12b614a4a819392877312541aa89590772287a1dfc38106fa0dfc2218a13092a0efc4ad863f143d12564bd863f1275110e2b585650dfe186c312443988fe4c7a1dfc35506fe0efc31f83b9926a08141dc43bfa87625621dcc3670c7e0a143ce885d19ba27ea10dc20524ad01662fe862480071824001805902fe05ec01180110252086c1dc855d0ade194c27884ff0022063400f8d991bd608841118d0d1cd2340c24f43b9804600440bd81290aba15bc32986c70742130c4ac895312b60dec40d8e17127604ac4e2421b831a000c2ae856f0c1201643298ae91b22378c0c78dbb03c222ac2e5802480b318241dc830f077e086c02c88aa843718241df800307720c3c182821b00b3063c0c68dc300b2366210dc6c7031a22c446588b306a20a141ba8d991bd6086c111879527410efe1d083b98c120cac37e83a2800718241958193031a000c18583a30d6a0af2001c6090656064c0c68003061254c41d182bd0576188c31b810b024a03cc2218e5110d1000e3048503065613c40c78193031a007c1dc83a3057a0aec3118495024a2afc00183bf087216f42218ceb11ce362c2138d7c877315942ae85cd0c1213e436384ff031e15bc17e86910efe349457b88fd143e25ec3358a09092e32ac1dc4497831e0644138893504ca099c30e84969a4b063c0c68de71b2a07846df4af78c122bdc363897f1202063c0c880190046000c138893704ce18840a181311ad92bde2b786c70aca1a440c7818d00062bdc6e181e11b312bde0c78191031a1884311826715ee363c6b88d95049219744874af7831e07846df8db50cba088c46b40038aca15742e6818f031a35d41dc8deb262a1014310862300051dfe17e877f118d2afe0c9818d057a0aec31b810b024a3944433477f916615bc36385650d22232c32e83a11ce9182655f8609032200640c9839d0efd21d60c7818d10e92afe3048af7157e0d642ae856f1a4a194c5748d489a4b17242e38d249a930e7c8ae4abf8c122afc57b4d258022006404b4af7832200640c9877f8efe0d0255fc39f157d2b9e08a8fe4957f182457380f3031a2afc6bb8f37157f0634113822521011d2e3a58227044a41f23a5cf2104463cd2304cae71abe18241ce95311aa60d641ce9531157e2bdc0c781911a4a1d2c0778d6104ca2424138910695ef15742b78653031e06344558ae915ed2afe1ce953106b22afc4558d6111a52afe1ac9531031e064400c80231aa634943a580ef1ac2099455f893b1212050c09881b9202534960c7818d044e26ea3a5c18f031a1d2c11189ba8e97063c0c68f251cf2078c78a46bba262088c85e46099abe2b9c2ae818f0022064400c856f032606341a083a302b2001469288a902fe02bc3048d4906121aec0c68de91b2e39c41118ae88c1305640088019061e0c1418588671156182445988b106a6345410283770e95357e0c88193073e0d041d08019000a02bc0c6818f1a4a0564a98817f1a93219c68a943511852b9e0cc8ae723ed2bde57b8d49218a078c7624d55a11643fc1108f3e95cf0d741ac8011003235540ef839d073e357c6bc80f101e6025c1f5840b080a008c0088129031e35fc0cb8ae71fba3d7c7e98fcd054e3f7a6bfc18f031a076c7bb906f210a417c78b9097210535e61ac8d55073a0e7c6af8d61873a0d741ac818f031a35844dd8d699d7a078c85f4d61831e06344dd8023002204a40c7819703c2079c5738e8a9abf06340c788d31abe4bfc0ef80110032025c20690fc9abf06340c7819104e22424132826701e218747684d559aa60d741ac855d0ade0e741cf8d551aaf17243294d559aaa355c6add4691a59355e0bf89530a3a1c546964d5590e6520c2e488a09aa70d74433835911620e740bf88c31a4214743a1874d2392214493491ef11662afc4634d4f8322064c1ad955d2aae0d02509ca130c7e254a6a4c1e703c23ae269ac01900460512425c18f0326212a55fc18f0032008c0c9837d157e2712689d4d9291127160c78193138933961ba927924e1331633591d092bf394443b43fd87fa05f40bf86fb19ca045449e84df19e20d244a6957923921e84662893d12be495449d4ce590e621ec26f8cf1068a34221fec17d02fe0ff4439887b09be0d146728cf11a1338bc4494ce5868a137c379854128d638bc45287a12a0a224a1fec17d02fe008c008812907fa) (q (ReplayFast.packedGroup 6 0x54431b877306a60d2c3bf830d11421d2c4bd4785a6d60e3a3bfc1510aba15bc6ab43539356236c43d830d060e0d4c49e89611a420454142946c8ee7054431b8179000615742b7869b0ca60bfc3b9887b259a258442391c924d2149c4c947738c6e0d2c1b6838f0f4647343b9958710d11dce31b92cc8e974dac92a4741a4ce27c239ecd5928aa503a391c8d71036240235dc87710362292304cefd20a605347fc44958a721464445439989a233c20b1c51d03d905460a8849502fa058c1cc85c928d61e8c3d491cd0f3e0634261895311ee284c93a92650e9603344ee44c38a3a14e224ac15106c212520a8c1790006060426182ff02c60d2c717946b0f421e8c3d291c90e8a1cfc0a8887712e216f69a584f18216473a0a8c13124d2149c4f891cf02160542261c1630732008c0088129000606048e78d09239e13c408a84c289e338bc4a644c3a6961d1466441638b9205e400180110032008c0c688db0986268c0be887b06a613c417f893d025204548e7899b028a04cc7e18fc102a208840b1873c89e30064011814312c204c42b280190a1213c408584ff10de14ac2689463277d13fe4b0899b1982514470344f192c226ac2b2856f031a473c34a899b198219843a8902d201a1d141109584898714744d5959d0a7225843fe82ff239a481449e44958326063409282c28773094412590c08737063c0c883870c2a099a1ccc345068e234a150cd2110d9087e4438d21128905e6a98800302f2087c04a8984843f0a842e48179043e54c40ef818f012a03cc07889c7073209cc48c8269109618544b2881b13950e660c7818d217e43ec79493fd1f22026c30e81c322010a862e48179043e54c40c7818d012a03cc07882a1123209cc85f93fd1f22094430e91008543063c0c8856f04d21fcc30a91fa843f54c404a88e082f31724a988081000605e446d88fd043e195415081310266235c478868b12020b369148cd685430db4150421f86da087c150c1550e7647240ba852711d5087e0c7812b02620bdc46b417982f2087c1a3812b2a6200640788081031e06440118193028a050c3f982a105e61304345836d059a09cc87e42a1870a0d9c1a382a104e60b3649b852913e90a861b383470e820e2a10fc179025654c400c80f10102063c0c88023032605140a187f31226087c1798385135e09e66ea945c843f19543458399135d05e6a9880f30102063c0c6817905ee0a840c782f707d606341a3821f04f20b34098818d04f2063c17b8565003204cc4b8852f246e510a166c18d06da04c44bf838f1a3e1e940858717059a1a8c0be863710ee0b0408a893a859b564c4ba421f831e0bdc0c682cc82f354c407880f3031e06440c98655043e1fcc1788aed0d160d9c1cd8179143e24d49bc89fa82f30d1c0bc838e873719544d7891307334de44c9421f8caa063410f82a18542258210fc18d043e0b364bd82a1826209e210fc347043d09e680f900104423c3a10fc6a11082086e38e946a82f34f1c35041538ee61f52001c00306fa05e40a9832306162b0c10d4153843605e4001837f06fa0e041b383230aca0064011856f0d2209e4480893702a6050c0c782cd06120ee44654153840a063c0c9818d04e2232c184953105760204150810b0262404c800903902a60b2410f873f0f0909e62b7800307020df42b28691043605e41bf8367031e006401182790612050c1cc8529073622b4463865d0262406c123824928090e6e0c7818d07361974098900d03c2406a1cdc8fd04e224d21ccc18f07360e6432e8935077306e409890108737231c32e8399826240b2166d105203e0b3485f42a180321c8a13cc18d00060c8c0bc81930576042c15e863704360d9c092852904f2394445042798cba4cfc36d421b82f2000c1be83230326063446b821b11660c2415e82bb021618dc092895e84370df41bf890f0646064c0c6827104360c2c15e86b5220d086e1918193031a086c1cb82bc848b187483d421b86fa25ec2b783810aca1a441bf890f04e2077c4bf818f0032008c0c6839b25fe441c899865b25aa050c4b88405081a132a0bcc00306fe0df42ae856f031a0ee40bc82450ca6086c46b893b121e22cc138819720f9086e0bc800306fe0e0410d895b092a240210dc55d0ade0914329800307020df42b2869102f20ee41bf818d043623344848935115a065c32e90ba843715742b7865304f222ac46388b10a520d5410d4279831e06e486290f304e2197447e424582f20ee4001837f07020d9c13c82a11202234c46688ab06a20a1429481b90da20e6442388530f2a091436e42a184f205e4001837f07020a844ad8495926e130c46542a186aa09e40bc83b900060dfc1508909115a0a140cb92032b0d0a8613c82a1037209c41ccc18f0dfa431a150c27902f21254458427982f20ee4001837f06fa063446b893b121e22cc138819721021ad483e41798b92000c1be837f02f2243c1c0897f11ae0ee42ae856f0ca609e41cc8279031a188c84691030446455213cc355031e063489890f50d76092467a86ce82f30ee4001837f06fa0e042b2855d0ade17243488653054205e449a865d22b60e648da4179854214a42ae856f0b92194c27883b900060d9c13c895911fa0a14a7487510f2204c4167824702f109e62b7838106fa15942e48691031e19748da862104f1) (ReplayFast.packedGroup 6 0x21b46b4495b8c96256a4b3c6fd115d25961a5945892bf473436a495b8a221f049b844558df611524acc1a711fd254e07c805f0e051c2e02f809b0e1525361479410928b108497893648af715ec1118ce6927713dc27a926f24a206aa49bc41309d11dfe29685090b9a13743bf493585664d1216cc04325f9042617182d902111d7e212857903361d7cadd492f82b61db49ae492b95aa28b45848b05043f087c69049278f421f5248cc20d1281243e11b8909a8fe10f2480cfe3029a3b3a2b4c5691e5d1936180864c845b000411648fd865a528a47bc001213d23c60c9896691d7134449548e786b651ba437c38715611c4e1be8712890f14244374047808e121a470c3011629235e2bf95ac8d4f160c35348d38536519a466c5292995221e19788868863000497c40a5886202922c9c5870b25231e1958d44918b143c65948bb863a529a450c361275119361c1864c854b0004152489b860222ea155c0010555223e18291c2910f0cf446248738a5e2704375485d852218d23d6d4950f411d261c086f5284d1aee23b84988a0708346b742a1819e482a10dc85d0542086a24ac5031f7e091c87842a186b606440c6823301960a841ad955d0bc206643a48191031a08cc0579005092a1aec3118cb88d771aec45047498322064c3638381068112561ad830b15e90a860c8818d06b608cc057955d0bc2401443983510da6213c3cf817f0986226a10dc85d054255741b18495031a08dc057955d06c621ec68a874d10a206448e080cf043648144d592cd0c6e1d243e594d90ffa262c1fe89a30022008c09489211336135424e83b70f5a264a150c88710ba223c2f08191031a00841f388c7200a34b4057884f04660e541af82a10435231e0c6819100420dac1f388b18bc20f4a447c5e110ba223c0579005019621ea447c5e110ba06440c6823306c60d7c43d8d5b1279221e447885d031e06440c688b106b6221c38248b1831a0644010887b031e0634a6c88570ea21cf41cd89ae914b06440c68d151a4202bc8f2893c911f21740c8818d0042223c1f34893a9b21e8a447c349031a5364664488b870e0d02443c0ef046500861b1802090bb000c46d8151115609d439188cc8f3b2174a354265831e064413247238006236c1cd836d1202063c0c8879d11fa1c8c1c1826584ce09942fe8d648f3b32b44788529031e064c1a5945913ea235c095867f0f3922066ac824b281d21de01a927324ed21b60c7818d137607840f38eae90d3353c0014865831e063407992fe90c70ad4189479d87060bea10dc21b1279154e320863b0aa512560c189ac843f1d143fe89208437060c1f38953092a219410d87fb0ffa47243a291cd237a490408586370f3a55e44a6421b90c6087c31b821b2481218e00880230251087e4328349043e218c0b3421f90ca087c431c743239221a43cec47309aa4dc433f84eb10c6132210fc3490436087c696421b8436214210fc921129a52b4287879d043d219649d834924aa1e8c3d4879f10ca2514287899f10d324844a648658692063421b8d1311a51e76212951c892b060c4a983e706da0d2424a926283070f9c0c187418692198e1b685bd871e1e143d186370e8a16f2278c63709e112561a4818d071e1e141e990ed0f460894a6c8ae883070f9c0c184e3069238bca3589270f4247243a0421b8692086a178c6f30a5a337a0f5c2bd10560aea0c1c18307fa15940c78019004615bc0c981eb0d320c0457a8323028a0bc211dc3d3044a43b20f5c3e7069238bc0c183fd03d60f9c1a4897128b228320f5c18f06021e720c1c3e70692060c24a81eb06de08ec4328a090a4226243ea83d30f0a1e842ba88530dba4f942e786670cc6366a3cecd3505ed08ee0f5836f0ade15943478349031e064c0c6871b0f0a26cc31b863f02162534161832329ed07ae50f8191031a07ac480879d0e8a473468a8d2d240a02bc2f0823b12b51e761a48cc883d70d24664818d0e8a47349a58d151a3234b49669205021602bc112822713d218dc4ad82c1072627b417f87a71396232c3b7808903d512561f38495141a25fc01dc03b0f4247246b3449586de1f543d08853092a4f144b8939b13e112565048cb712f50f9e1a583e711421e74452836f092a2c1c44944958f3a22941b78495069614ac2688473071e33bc3d0474b8a5a1d2a3ceccad11261254296834b09a211cc3ce946b0f4247241b689f524d204ac43b868b0991217e28484d1108314b43bfc6f70a91138e2969420892b0d2c684889b2b2622941a5818f0326125443b83850d160bec1b6812b0efd125644d89f90f521e7c24a43e7935a15940c780190046007c1fe86fb1082142c42f88a5112e14b4572887702861524436813109b2138c449888107ce222c07580e3079a3daa42fc85f10da0264445484187fa0d2c0c8818d110e2104452885f10da336c93294ef10d217848e0485f831e0ed442ec7a12392214c39e484186da063c44b8877026227d43cec527111508ee1af823a8eff14744fa477386962814902474b8dee2e0a186d20f124105e63a28d2082a305e40a886b902a215742b78653061a05f40a8817900060bfc15a82af13c21d2c4b089a3131604c41b983c308b6264a3a5c1510c6e0d2c1b6838f111e1e8a1a9c51d24d10c360a88179061a15742b782ff060e194a186c00302f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc7e4895c8d331e8c3ea44ad875a0ea4290865b095a4f12277c3c10d3218dc6b184ef0f7f17843df926e895f1cdc3f384ae909718dc36985e11ac5114e1d483ab0a4e114c0bb4823904614a41d683ab133a05f444a94190fa9208e294837b0e4704cc43c440190f61c8c20084dd0a1215242968a0f0266145443c836d10951c8e43d887f026204cc4b9852908021374284854913e61c8c494882309f613e41d683ab06ae1f6c3a18d211276253c4eb90ad1a3223ca43fc52906f621e243dc401073121e61d683ab09d21d640ba48758a4655e43a987e91039100637b8863080121ce1ab86ff0cc626c2433c125239d10060bf86f70802219c0be88a7069613742a08e2f112a21b62398cef10d31e841da4867880205f443e440189ba0eb41d583570fb61f643a187a1108e1d449a58d210da249a408586370802219c099946b239e2672433d45d02ea0db44d8440182161004a2e895d143a2602200c14d07420e9c1d4914122721004767486586960eb41d5801b8fb6006a431c5270a5227fa425c17f136120c629686f30a91208e0be8894903b0eb41d48133095d1c8e1d5881d0a4e1c8a40ec75124cd1a961ac92908b6316c4352422b84560aaa404c649004520066c9812506c24fd411582ba8feb0a249ef82c305fe4692024c20d064a0a3c11a91f50092007a22ac4d908a91f068e4885311011db610689410de210cc07786750cde06c411c473787561c8e1d687d88d33143c72892cd0216213c95b93428ad33d542b4469187060c0ca0f46538bee4822326c5810b99192e39b86ea8ae3084c05642d98dea015a0f7c1ef05b1000e001895a8adf000c497456b800621ca248c0030921159600189c08abb000c43f455b8006200205fc003017d13fe001855a899b000ca5840138006004a1fec00311b10f9e001864a877b000c46a439b80061932176c0031135099600188b88437000c17641b1800622220c9c00310f106460018822831f000c566418d800620220c1c0030f810546001876c804f000c3fa4023800615c200fc003004d006611681b08023014449a400387ce00440c0800302a2077c1f3801f0d7e0c641b0801f00061afc0a881df03220f9c18c8019002205640c74011803e0f9c37b887b02fa000c00f815103be1bdc2b28623031a06441f386bf063247042ae85cd0046060c456801109ae490c15a8396831f41fc380402380320f9c1de819307060e6c13289ae8033000c1f3815103be0c5c35f801e8007007c31080230006007c00c86bd21f9008e0c7815104d203c44364019899a063c0a8818d003e077c2b2855d0032008c2e6821b0c4618841cd884b280e23d41b3837f02861c8c43683fd04ee101420684cb1159133600f85650ade1aac310821b0736501c1c1869084370ff4001c21b0326086400143fd82a2077c436818d0aca15742e6840508160fac00f86210c4641bc87f90fb220243dc87c84471289064e1de819287cf007c001835b0c4655721cbcda709fa06aa06bc1e71d7500e60f28eac803f007c0018219103a054410d8864803f007c01c8151031e063484781e1219d00e61cb84cd01ae268c1cd89af2b3a00e44b040d7872e0e6c00f84cd01ae0ff4180817d07ce25844d7837507fa159400c80230ade06340a181310a5249c4acc875102161d144528d150c9e473c46d822113361a6499744cd803e0ef61de8150872f007c0a88397077b09dc10d4397803e064e0a8891304e2086a06bc01f01ae054410d827704e20e6c48940d7803e054410d827704e226bc489815103be0c5c01cc38304c9007e0a881df0aca15740c7818d003e064c97f401f807205440ef818f003206342e3930525fd00462b5855d0022007c2fd80d71366236c4c58f32807305440ef818f002200640c68fdb2102441c97f8039072e1a6c35c86b110ea44cc14d857d0c52190c418923b012e0fac20584cd22210e5e0a8818f031a4bfc0ef85650aba064e2e6840d22510546433815103260d6caae86230326219c40e88b5031e06346f58869072e0ef20c9c1930302219c0a88191031a00820c9c17f0aba15bc0c983fd0ca622d44dd893d115605f4008802307ce04a408a8fd88327064c433815106be063427f82c30c6e06448e088bd0612479c05785e100424c2c1f344ff90ce05440c68191238217dc45e82ff061217242ae80110216218c4dd85cb0792121c27f48bd90ce06440a891e7031e06341de48b590ce054410c821a915b26bc4d59375133522ae4d5863f127921ee1b68d0490cf272c0be8867116a0d2c1b689c7115622f413988ad0736232c132945910f522f643388b51396230c1b689c71156273c2f588bd0bc214741a583910f4247240bb80d90022006406680f513bb389c04b49cf86da271c455818f29de26e442382732392214c456873d0736232a4e5c867116a060c0c0486783220634001881d06b602bc11a85e102f6401443349c78696063410c821b13720e442f087a32aba53641b18866903b06440c692eb00051cc6398881c931717ac4c549c5939e49224ddc17d030522ce19884fb0dd921de04d887690f70e0c45943e787ce21ea4d9c8db10f602dc4c549938a1234ba4c4c22703b526161b5863f23d125d642991c90a5225d40ba497f850a1e0a4bdd1c910a651744bad3db19ad25c623984d1099121b60c7818d1376) (ReplayFast.packedGroup 6 0x24c24b9c473098a01ec96f49618b8e25824b8c36906d62e1a415d2431056513a1d4c52f0751258626a84730a5e19dc57e86f1132e477c262495da39221a24adc15b27b9222e363820d1115255676690cb03ca43ea4a9c51d2a2d253e2ec94de928b050409f801e92871d7411c493f84ea0e4a2efc5df004524f614482fa92771a343428d3685530004154493997be4814633493588f21322498c3c52b4124be23c8634925306e416747d3a79e504c3e949278c2a379248ac3dd081d035e06b906c922734845ff40a5814a538a481c265086523e610d861105b123d68db87fa91e705347f348dd85fe1a4a46dc21b2b1d23660988c2291ab0a3c00f41ab88ee06aa465c65505a9230e1c193f8914f229c52742eb85d618c4a2447df8aea1f7a45ec34f02cd22e68e488b7a4ce31523efc7df264d22d637c9416915b1c3c3f148ab8e8a4712417c4dd1ac520662ba86438c8620bc3f047f18d92493a336c66d0fe21f823efc8190fbd229e5518cdd152d006e00d89528e17006c38545538036154a004c01b00111c4600d87108e07006c38147df80361f7a3f1c01b0fc51f8600d87e08e1f006c387470980361c22452c5b71b9122761ad8428913749a461548958bee03547c1488d89c2358a36cc6030db21674228488981aa482a441cb65086e323243fc4e52ad921f643c8aa090f71bf44ab484b90961b42410c01b06aa1fec3fe8853239a503c66b95870da618a42cb85750bca208243cd20514b921d61448cc68fd70bf43f548738a4e325a436c943098501260d8804884831d443a987830f260902432c51b08b6104c93380e30c0e48c2431d50124d107ae1af81a1051207aa420c607281120c61b7834719ba09cc8df47158e2a481240ec28905fa55823f7c36d04e6554493347eb86b20a2466384e88f9708341c190ad2506371446381d3036119ee3a188471a7634b20d5c11d035516f619191b689d31d4442b8cd728ba114e32a812b076510a637e94c2880302bc87643ad8e861fec4238d1524ba14ea00dc40100350eae2df949b00450e9e33d86710045006e1d38453074e006c50d8429075a0eac4fb85250b7a277c3e584e90e861d6493392711a423464498897712aa23e43eec2fd046116f61d3801b143627dc2928429075a0eac2de810b022a25541ac87cb09d21d0c3ac8d151ab2499c93880af01b224c44bb865329520bf414493e701e916f61d3801b143627dc2928429075a0eac2de47cb874e006c43c8a1a895f0db487643f788f237e21d4c68b10dd006e1d389f7074e0ea44d2842906ae0eb41d5852700350ea61d383ad07560ea450a87490dea280c29187d90ea227dc6b3926712ee4fbc49843a988520e9c1d683ab0f96280c1fb897713ee147c3ed84af07521d0c0958655076634844aa43f7874e1f2c501866107ee0ea23e5c3a70a5e27dc3ee87590f951f761d583ad0a4e13a23e5c3a70df2505c4fb926712611f161b18d4c8f63084410793808e6f2c0ca7744ad8bc223ea214c4ad08511c8e28c8932895b10041d3817b08a726941b6834b075a0eac1c787a10fb6149c4fb442ba4ca09cc9cc4429874e2274200c51d08010c36186920488030eb41d5921487ef147c4fb43f583720b521d3c3a707ea05fc4ce852307ee26c440e87ef0eb223941bb842887530eb41d4873687ef05fc1bd83a707ea26742908722874f13441fa817f074e26c41fb8995080210a6271891488030ddc22943f782fe0fd41d389b107ee1d2c4c643f782fe0fd4200898708b226521d3c3f502fe0eb41d584ad131a0e9c0be887d0a521f6c3a1884706ae1ec21d3c17f07ea12b44c68401130e0e9c1d683a9075605f443e85290fb21f743ed87c30f961d0c214842b1a3234842f080af11ba24fc90e88b701120fda256c3f502fe14ac1d683ab132a14943ec847310ae1d442568719a81e112c6ac44ad88022e0c01283a7075239048b49183263e0b5c256919a8e0f105c01145bd9ec64d2a257c3ad075212ba1fac40107ea05f4441836d10ea0d241c789bf0f4613c68e68745269613c496644578fd6115a256cf53245e438c310870722364674777822503810fd61fa836d02fa22341a488750b7a27ca1fac3f5095a13441cc86f710ca21ea256c17d11110fd6256834907ea1f1427186f710ea217c293836d07520eac494926701c61d548e487190f42115c1c585fd04e656e444a47c590ea283c439839887eb149c1b683a70752249c8e4885302ee503c22587d50f4e1f141fa47e78a5625c2256c7e710c6142442089eb10621f9c431836d095a275c432c52b10d9218e3f384d1113520c63f3883113ca21fc510874b1062151c1cc8875141520c626f85091062218c432489b90ea275a411c0250a0d0f861f083e30aaa002c1e448158792121a405c6f707c24eb440a47e78fce14b437b882310151f9e20083a7075a0eac43f89cd13fe0db4431817d08b2114c49b87dd114e24e43a687cb1a32348468a84290fce240a43fc52910c921e61d683ab10f1208e268882310fe21d4507489590ea23ca43fc4d102fa21fc444c875112921fe26884df0a5a151ca0b8875069210741d4892914160daca4589e721da0f4c3c2894f11e602bc2f0842515ae18dc8c495271ff51cde39b9054902b184440a487b82fa229a43cc5290fb5208e26883891045114e07184528fcf)) (q (ReplayFast.packedGroup 6 0x2bb429e86d90ff501e603c81a70df20e7c4e6839f12eb05ec435c53d0ff64724a2e8d5900be0dec7ca88030b2e1ff48e687452b3a04b4486893f148913ae0bd853d0ff64724a2e8d5900be0dec7ca88030b2e1ff48e6874510ba21ac096893e873f14f43fe91cd0df20c840bd839f074213ac3cc87451156567457b4799ab3a29ca275d59d139e48145e8432186ee254c06f853d0ff6472493395470ffa47343a292af1f2a165cace813b025a25b432b80b502f629aa03cc1a702f601e213ecca1240a2fea03cc0790a7a1ff43fd91c9034e1be493381cf04fa14f43fd87fd039e0ddc4a991c924ce214c1be940f049e0e8414742998a7a1ff43a287fb06ae4d2cacd879501f218a414c8770852349944fb920516450a3e3cf87fb236e0a0c190835706a2296a0e7d1c906fa1be41ac82fd039d09f657283d117f5073e14491b7198e2b9203cc1a70df2073c0bd81a7074201e207dc27d0c5603ec3cc877a80f3069c03c853d0ffa295458183d106b22dfa03cc51d0a7a1ff48e687450ff6214c0d3837d06f6335c8db89750caa0a2403c8b4510ba510c57f84f509d6566ca6c934b0c6e48f4a6a41cf82f60c0c29e87fd239a1fec1be86f9073e2c0c1bd91b712ea0cd414782890522073c0e6885d15fe06c44f54aff8a7a1ff43a28afe960747345e38a5524ca481458d88ab16fd1636ace8b02877316341dc8f9304923e2a2eec5dd08352c162d78e449607291468c8b0c95ff0f4468c8b0a8db31f0489043c38a7a1fec3e688530a361b641bd940f19ae0f0c90a85ff0c5a04b44f8486b90d60f444834af794e6346459a4af5824e007a263c4c709892b969338a9c93ab0de44ea8ae495db1474ace853918621ff465c874502f62fec6908a9c95cb46a4572912095d3560407a4ae58492092c8748fb50b96546a56ac9cd14aa32e41e88b7e8bbb17741a04acd8a32228a561d19d2236092c7d749cdab3a2e3a2c6d11f21ce091c7d940198b1a0062479c6f911e50ade22d89cc85530adc15448f98abe23e2400c33510011a961be86a485d30dd4561407985d201e255ac20d0fe515761c1855c933f0d5c4cf433386662ad23c2c3490f0927d61b689f4958704dc66248a9866222a22adc35f0ab52afe1f8936695770dac558c51d12dd28864ae9266834f069c50fc51d14370db44b749118692502231dc3490139069e0d3863b1222312c22e8c3e9223117c22d8c408c77069c31d85c71222116c62c84c30ffa4734902926517ae31a459d4991822a566231dc63b12232e4c625883786ee19b6071948e8c77116c53c856d898614de1ab88370ff904ee28e83c30a6e04c43fd813b185d0e4e68c8b42834f15b41c981a709462e7428e8b9312220dec25d87f70a76165c3fd87fd23921d148e6926902ea04bc0969425161e19b434d893f148e4e2c5b883510da61b442f1863a927f4b3431480b48cdb24445ce8b9b0cae48145b880b518d2291a05acd151a5a02d405985e30bce22b21c9c66d127e146c29d87fb100e1c741c9493f8cda287c0d3851d2a3214ec07188070e3a24fc2e48afe8cdb147450f869b094614ec3fd87fd2392214c8e68a1b06f212ec3fb8cdd0c0218149348a211322312c5eb83510da61b4431dc5e70c7619b2510ca1f1436147429d87fb23925174095926906f21fdc32a885319ba1ff4505830105124ddc1918cc7271629e21c9c7c10725287e2b681a70a3a14ec3fd8a1b0f8214cc38091209437069c28e853b0ff647249338c5a9433253405f4a0da4da30820d3c1a70adb14742b6853a88a3083c108841a834f14bc5068b930a3a14eca1287fb0ffa2c3c8e487cd239a49a45c0926d247e1a2c2fe86f1172a2e6c20992050fb611445b8846b0796133c0a0813f034e05446c98a469427147429d87fb2392284c3fe91cd24d228569328b2a942749a46054a0d8a5e14cc28e853b0ff61ff48e491cd141a49b491f868b070a0ddc933895302ea312c06c812b24ca2cec3788c59240a2f5c9bb893d2516283e07a80cb0301283628e853b0ff647249348a0a94130d7ca6c8a091155282e9338c0c93170ddc4c54a0983420c5a501caa916da10dc64a49ff96862a0421b8c5293f7171c63a49f986be22aa4fbcb5f086e2a6a4f9c8070e3a0daca9449438a32228ca1287fd16824e9458f41a7a39a34b42f094d902a20d7c0d3894293e31e5c3f149ed94fe481452c49c9868e2722215c34b085527ae0a882388aef146c2bb49e998b2316ca1d8c0c93cf2e545878b930a325092024c20d0091141628293628ba7174c30d48aba39a22aa4f2c0430082197c95349dfa20e433c0f28ed691574f0445549d78d0a5342479c60d13811ade479903a892b125435b4995932a44824e7cc0707a22aa24e6c5192775272e2e18022938f16841ed49c1870215aa2e9c2110ba501260e88049096a0d02024c29103a601224dfc2ab046526ee1a98aba93671604a4849b18a5e48fa4d7d59d185102a6054942890bb217452949ab80da01c49df485da40a290a23cc47910b9131e75284c6929b04fc4a6485d8d0a21720cec19d09352696a508238852b140414a49a3a6fe13124cecff31dde0534826499b847216341194995a1d2079477b498d83a20504250429588f20a547bc80229317038c4a949878a5e505a4c0c62512ef16dc0d845df8c4616dc2ef49318ca2) (q (ReplayFast.packedGroup 6 0x1474934938b179a116caca473786da147433f8a8d11462834493938b17f61cdc2f085eb11f62d82024c001009128361b6938b13d228343d088472b1249945914a8d86da14743fd880723921c748dd81772b1204ac06c89d50a1a4b04a354a278a3a289c4518ab5151a2b542f085eb11f62cea56ad38b181a2f5c93483511cc52ad64938c5a951b28344f48b3b108e4992513c51d0ff61ff48e491cd24d2289c50a88fb0bc21b4c1a8938b1791289e3fe91cd0ff6249c0ac8a2705da0c04a4a8a85a4ca2d0a513c7fd239a249c5138bdf24ca0d445a184ad0da5289e4f487fa84fb287c13e4059a812178402c4a2386da350a286c38302b20d8c10680cb11f61fc44cd850c943314744f484a6941b05641b1820d11f6533c3e58ce9004109f628e89f701fe01e413e852f10de0ea4340868709861fec3fe91c9239a49a450a8939836223ea13ec0790a3a27dc07f827d0a721ff4ace91cd12723052501c38304d250fc0e8818292730e0c0ac893924ca2d0c10689fb944e0aa4010427d80f214744fb80ff09861fec3fe91c9239a49a44f4827d142927a61c185112392214ca64873d064e084c0e88183143205ba13ec079041a008447d80cb06c614746c98ce904fa27ec45189e893f71fec3fe91c9239a49a46099205179127de07f908893ab0c0499e455b8602156a3e6c51d0ff61ff440391c90e3a49a41da820d182a2994a64832323f90e4e3a28a811a4247f41af8bde856f0e4c540427d8a3a0ea4a6794cd156a14e42fe80d90ff61ff43e691cd056e09f207fc17b01fd227e085889e939f1fec3fe91c90e8a49a46908d1916391dc63fe952f0ee125d63fd87fd23921d149348af6875b0d5c1d647c79a42346459440ff81fe01e43a487c711a21bf43a4851d0a721fec3fe91c9239a49a49328a3102762902468c37f041a227428e84a7239253249348a728f8f1d242c684370dfa06fc3a4851d0a721dc63fd87fd23921d149348d21165204ec58e458d86b622748fe87510ffa1474a499269114630c207fc07901fe14f629788b481ff01e425180ff0a7a16322f1c12f025a165c49f458d847e082c20fc7230a3650ec29c87fb0ffa47349329205146228bc17e9494841710dc1ab948b0b1a522c1ab84370a3a130cace87fb0ffa1d148e68d1502ca4b3469680b3083e042c08686370c72178c90a87c708e228741058771166a0dec3ca453d86b614f43fd87fd239a47f490285e7841a0dfca6487990fba298a07fc07906fe128c4ba8a0301fe27da2c6cb29164623442b9841308b6179c1e1453d8a7214f428d858c85335324a4240ff8a36104c22d88a3284a1fec3fe8a3f2392214c8e6944506ae0b2c1bd94c928ba335c966862b01fe11c4101829892eb14741ad837f12ea228c54d9493194125d610687fb0ffa47f4a648aa884ab0dc40dc82548e472a743918a408453346405b822890d70df433f8305262210a236ccd21164113ae64a851d135e14e43fe91cd240a2fcc1ac817b05fa0a246638a94851f34842e38be0834f146c643881b184232e40bd897480f301e40d3828f1756146443584eb0db21bf409d8cb902f61d0c221cb751a42292a147c28f034e01e441b8442851f069c03c828f013226564ca959d1841265637e813b197205ec3a18beb1a422a324baca8d19da2faa435cbb30df249b436cd59d170913ae5d8853928761fec3fe8b852392214c8e6945d19ae4814095865507662dd2221cc890df25674506428f86f20264643881b09864abc70b8c210ffa195409591cd076648145f5407980f24994427879f098501e62218079034e0a3c22d8bbb0e9205ec2c68bb8851f069c221807908b6146c29c87fd12360a3a221c079034e13ac221845b08be1d244fd4443834e01e4275817b034e01e422d845f0886171c5a34443913a171c5428c191236110a2b6c6f924d913ae275817b0ada163622d851d0a721ff48e6891b240a2a7452d959d134e29aa2b6c45b0ada2a6a275c17b0a36116c29c87fd1236146c29c87fd239a1fec4298a9b2722481495786552a8e04ac53583b314b50e7e9328b1a851f05ec52641cfa4ca5674597407980f2069c14781cf0a3a0e7c26d817b0df249b427544db8a761ff48e68bc7284a27349028b1b16fe0d6c17e817b16050e7e0e789750a3a14ec3fd885319ae19548e4945d0256356406c81cf0ffa0ecc0bd91cd0e8a217468a8aff29b202bc2c980f4839f073c147c4db0dfa468a0e7c1cf0a5e2acc2e088f2839f0a3c0e7839f0db1073e0bd851d0a761fec8e492670ffa16340e78cb88b1b473413e428f8a3a14ec3fd91c906ee05d4095895324ce214c1908cd7281e27541be8655049e05ec1d083b3051d01e60d380790dfa13548d1413b86fa0c14a618325236d03ee917955880f301e40d380fb027605ec275c4eb06b214f43fe874510d62b54297838124be4d8437588f30612421c2c681a913d653640798995144513ae275853d0ffa4734297925f02f623cc42e89cf15fd13ae27589cc827703ec03c813b034d27ae2fa8db6939f0d6c9b085c3062904ee36c852f07021bac32a853d06ee1ffc38b86a102751b66190853d0ff647249338aec81f714f43fe91cd0e8a01e40d38389094632e40bd86d910ba147468c8aff1a5a4d2c68a92cd29b2107c213923d0fb203ec88846d9a4da14f43fd91c924ce) (ReplayFast.packedGroup 6 0x2b5a15bc2b7098515de1ad89d8856f1fec3fe91c90e8a0adc22d8576856f147415b858da4ce15de54b8d2117e9117e53d8d2117b107b61b69588816b15dc22f80b500f216344c78b670a3a0d1c0f6458d931e032c28e836d0b1a364c600420f81960bfc0d091e70cbe083c1fe808d039a4f822c6d5890f521e7c4518c9a8aef117c05a8079131e058c551453b866a0c9c15f44db8e1a1f8222fd5930169107e2128e80872749a45c442b796f21f3c52740b580f202d415b817b2872107c29c87fd239a05ec1c988fb0bc21b4c18d890a883f05eca1c817b083e2cf40bd83ad875a509220fc0d107cb303c09883e5075b116c62a439fa4ca2cea1c9c53715090ade03c82b70cd214dc5cb886518a90ade0bd80b481bf49945b29205164902d603c80b501be0adc26d807911a20e4c29b8722872723443fb42b7873e0e4c1d689210ff61ff48e48745075e0ada1d6c43716790e4e1d689210ff61ff43e6909907250eb6a1c8c61075a472484c9271181d0e7e37e81bf0a3a16341cf877112410e7e1cf851d037e107c4e7853b08be208220fc51d0aee228c21b8b5a81bf02d403c80df09b61cb45518aa9083e24843fd830d0bcd1cb628e872d0a6e107c550472d86fe083429b8a9729921fec451420b9b8a064a06fc0b50a66060428e80df124214dc3fe874504161f1c3d9897487370d64396420b86b647f206fc0790a3a08fc06f8ca719da0e6c60087dd0415037e03c823f13a2082c44140b580f202d406f487da84a28c23fbcaa3152e28ec28d893289b72a0429b8a7a81bf037c29b84da81bf2a8c5278865152d02d603c80df016919a65ce84bb18c1037e28e86690fee037c25d89cc81bf147406f8c368fef1fdc49087fd0e8a348448584bb06ce2e7443d8b7e8fef318444e839e8cd314dc33487f69043246c3a892690b8e306a3fbc5390ff647249348b890a721fec4298cdd0db3472444d46698a6615dc29d818106fa10a418283251236215c2f2865519ad179617a82f30b9216dc72245778ff61ff43a28d211a3215dc59e8bd9060227e22bbc6fd0275156e42988a6864312ec5ce40b580f202d4190851d0ab614e43fd88530f3250ec52292d914d9156e52984bb15410c8603c80b50a3a0c844e684bb0737567461b4321873650ec29c87fd29ca303c5c4891b06410e6e29b8c3501bf49a48e483ac816b01e405a80df07350e7e21b8b6681bf147406f85390ff61ff48e48745239a34641cf950f16cd037e2ad85390ff61ff44298745239a539468c8b1711de0deca478e1719ae037c0968659127d156e441853792421fec8e483ae816b01e405a839b87362a8c26dc4bb14a90e6e1bd890b14f6293c26192af2a8e1ff432a812b239a0ecc43e40b58a3a0e6c05a44bb86ee242a05ac0790a3a02d429d87fb239212ec630950f173912ee28e853b0ffa1d14690835b09b60ddc4858c0105fa22aa05ac0b5073714dc29c40b586f6242c29d87f709761fec3fe86550b2e47243a291cd28ba3484095812d025e0e6c32b80b50766266449f439b8e8a244c62f833f85fa27e205ac94b01690bb63d0867b27790aa6176833f0ab501e603c836d0aed048633f838302b20d84180855d05124cec4ea898d2602008c09f839b273a048400f82bd04260aa22bbcab100f113ae10983270a2205bc50180e903050a3e2f08a22834f0db46d94079834e03fc1e88079034e03fc14783a91432314a1e8d59d1815058e1a4816287870d1c1a48a368597539c07a405980b2350a147d089034f05ec03c853d01fe0a3c0d383c30b8e31b422e8c88851f01e40d383c307a206fc1bf80ff132a117414785c715050a3e1ab84eb05961d0c14744eb8b8e305a1e8c1a70dfa01e41bf94c3060a19fc19282f502560dec70b41a781fe069c03c853d09d5069e1e883c301fe069c29ac37b0a6a3e521e8c3c300f203fc493837f047e27441e88577052e1b641bd823f0bca206c7ca84c31042523a2f2c35513c62a4c61382cb0262211c9638d2d2b0e19a433285750bca190a36ccb5710362cb22bbc37b0a361b642bb881b1f2a523c29c882192d2112c41049d1841a146c1bf94c9094d249e28d89270a710f463a191c910a63564a07844b13a10f0e0bd83c300f203fc37e81bf0a7a27c454a83d117e527c628d853b0ff61ff48e48745027649a43eccbcb1a4229a21e1c0ff00f214f41e184ea8db32a4c6908bf08aef1b6451b43c3951a146c11f84a30a761fec3fe91c910a647343ec857724d23564a078969184e2084ac3863d089a0f0a3ecc51b0a761ff48e687fb10a647241bf8a8d047e128c51389d106f65324a2e8d59281e335c101812d0c0617fc22687d90c5a0d5436987950bd2062c4f84a8d8a360dfc106853b29921fea2bbcb570aee2cb24e8c9d116a220842614927924e1fea513c7fd239a1fec5ab9205292a0bf45904a0d88d61f6a4fbc7fd1599266e1b7809c823b048c08e8a0291fb16fc44341738392508c179812b02e623f2493c3a12929235631285810bf508b61b1820d0196266a010c20d004103461c1815906c60834065802123ea1434068822c8e6f048c08ec11d095b039c074801e84fb072498987f281a3034407380e911a903fe4fb80ff00f209f451387370a3a14e4493851d0ff61ff48e491cd24d2283493294ef095a2cd2506c7fb23920db4403871d2b12)))) (q (q (ReplayFast.packedGroup 6 0x97417d427d870609f23d6d33305f50fde3d6838e831715941fb41898312062c3ca46758c2a10cc33a8dc88f3f051c8174785a6fa499a326c80d0c991dc62948a0d19dd1db6284849a8eb3054411b472d86be1f2a117c357045d1bb629686f7070a32bc37686830d1218344d980228e470e1465786ed0d061a2430689ca8cd34d3c312465f8eb224da31dc265195d0bae29e82ea8bcb1f043d0458d85120b0a0b9c30702e512e600580ea89230d444bf445b8c7e1e12229c12b0fcd0f46099839a863f0c7c32a89b704b10e6e22d8d2085230e6c05a807908a60f44148445382f602d41cd845300f212441e8c51714360f42248cc23151e31341b484b90c75114e03c80b502760e6c14881472b3a04cc49087fd239a1d145348d2d097634542f08b85015e482459682250df240ba148d59d1845058e28e8cec813b0a441cd8079016a058c229817b07a20db404e4453ab3a2f2a04ec517068a02720b1cc2317da0d44098851d13ea058a148c39b016a01e414889210ffa1d14ace87d88523308c547829117d9110e2aa8490873702d4221813b0a3a01e42c6839b02b20d8483f85e508a618546c980ef04d250ac0e88801017e179e171828a88a7114c8e487fb1241179650d8c4c88a755e4a9688e4888704ec05a80790b1a179449087fb2392110c33c86f10866114a221c443061a55e45ea45e5943e31322c6c17b073512e628c8c8289231844248439b87364222229d57909762e4a221d57918a10e6e03c80b502760e6c22182fd05120d6449087fd198e1be4a3784bb1495110e03c80b502760e6c49087fd0e8a1fec8e484bb1a66110c06c81cf8df218540e7439b951e14746768bed06b20bf41448cc725010d762c98236827702d403c813b06ba263c647435dab2604ee05a839b18a602d41ae8bf3027601e405a8c8f12421ff48e689af12160a2417e831b1c3e1b421aec079016a323c1ae830d19290d7637e813b06ba01e405a8c8f135e12ec182946f17650e6e09d80b500f214dc0b1c17b189904ee09d80b500f20d2c0b18a8f152a145c4cd413b827602d41cd892109721fec3fe91c90e8a34842c684528b5f0c0443a458d92421fec8e483af0976314c0df8bb288a70ebc5f9439b827602d42c6839b0a6e26ba1cdc0b508a612e41cd8cb88b1b14dc629439b851224843fe853307361c0225cc5371529114e49087fd0e8a1fec8e483af152a34845f9413b80f2147405a8c8f151e313403c80b508a6323437e813b17da32e41ac830b12ae308c1968e4906a504ee1bd8d21022a1d0cacc813b11b1114e1bd943b19da200c70b8c2308a62fb2235d2bf112e2c14470445b822a4ec2114c3570bd60814114439f86b64d8215bc28507250a4628e891e839f250440288be816b287c05a41498c22008a084c9f30a71037e37886150b923c1485540b5839e037c0a4908900f202d414885170a721ff48e684b90a2e14e43fe91cd0ff647241b0815920fe0e7c209845b097634cc4f380d9242a1854109846b04d250ac0e883fd1b26200408480be839f037c0a482b7016a01e437c85170a721ff48e689a7028e073c22d813320a10ade06f8149016a01e40bd89a70a3a0adc45187fb0ffa47248e6926924ca2cc225cd59d14290eb61f584b881bf0eb40a480df02f6145c29c87fd239a02d41cf845b142612ec2c68f050c2a279a2c6c45b12850eb60a480df02f601e4148cb3d0a3a0eb206fc5330302052405a807901be145c29c87fd239a0a444e781cf08b6567443e42918df20a4422fc88f0cf23c142d7860d07550a4628b85390ffa47343fd87e52392117c30a84330caa0a440998d3309660364227826905de416222fc5170a721ff48e6845f08b612ec57f885c88bf145c29c87fd239a0a4206fc51d01be117c56682b688bf1fec4e791c906a629b215bcb5b086e2a5a06fc51d0df20e0406f830513b219e419284330bc9037e29c87fd239a037a0a4c2b718d205221c9c371125105260a482b7072642221f2c6c7070e396c106835f12824f34073856f02a237844744393816a01e41758393016a0e041af86f926c20c2494b8079028e145c29c87ff0e7e1fec8e484bb137604cc817901d03ca05521c9c0b500f20bac03c959d171230ac22d898a856f052405a8079056e0e4c1f285e70196145c29c87ff0e7e1fec8e483630a2205bc0858e0714162e021c9c45f0a2e14e43fe87452b3a2f246908a64856f0adc05a807905d708341ad83810d8e185437c8cc311661ba43b682eb11150ade0bd814900f20adc28b85390ffe1cfc25d959d2976291408a8b6e856f05ec28e82b7114630ac5fa8a97176a0dc40988990856f1fec3fe91c90e8a16341c94149829231a48448149134e02d20a4c14901a2052405a8079056e117c2f3c5170a721fec8e4891901b234ca22fc45f0e8a27dc62a42b7829202d4106835b0d8e185437c93612b1e22cc1704149816a01e415b817b0bce0d8c065865f0cf2145c29c87ff0e7e1bc40a4816f021652ea32fc4bb16e20c345cd45e7972e147429c88b90ff50ade05a8079056d15de378939e856f0adc32f85770bcd197e28b85390ffe1cfc25d94bb16e2045452345e78a2e14e43ff873f097652ec2f3845b0cbd179e485831b0976179a32fcb77022a29322f3c35b0df252cc28b85390ffa47343a2885d02ce1b4ca6c80af28fe) (ReplayFast.packedGroup 6 0x211a20ac5d10c161054413499586f60ddc5ce498d8de21854219866f12b5262e3a187450e3255ca4bfcb9d189223fc62d4719a392214c38c497d9892117462d4953825627d24a0ca55153a2a2c47fc37701c611744a948b7916e2e5a46dc6150de2185c2c088da91c30e1417d484b832e23822ded5430c4916be2de85ae8f0f17840cc82d68c2f1854378862484cb314430b8f83087a21bc2c282650aca54ca07dccd728ba1cf432a80fa8e9f11fc16b423180e6510207fc383041a05644fd40b18a660a5c30d80b1052203fc1af820d06fe08c4067935d137d02c6058829084df3e54401948f04de385a058ccf9211205ec05844db8e9e212a058c51d052e186c1ac85390ff61ff48e680b10512269c17e8cb9292a331c0618a412b0e18dc50e9461023e007c31093ec81630a5c30d851d0a721ffc38b87fd2b3a06fc29980b10c2a1be429e958f0caa21fc3508a7081630a5c30d81bf06fe136c28e85390ffa47343a2959d06b214cc5398c3d166a25f41ab934b1a2a34b4966810b021a044c05782250162178431b8639186211044a080c3078e307c43f924d08ba128c2089121242a0e843c38cc70012015447f44db8a3a14e43fd885323921ff4ace837b29925174a078cd7040604b41e784db14e10f3e2cb91cd259a18a41e744db8a3a14e43fd885319ae503c2cb91c928ba04b4a64820306f61ff48e6959d0cae0f3c5358a310bfe0d54ac3863d12fd0f3e8e683571a5a4b341e787950aea173c26d497f90a647241bd94c928ba503c66b8203025a165c1e784db0f2925d6085952492db03a46a540c38426039c20c80c30159252e27f8004839702340e5807e922f52043fe48f5a8c2245a471c4ed27a9224635b8ed69103554c6fa4855a242515c7cb41d58c2607523efc20d06be378236ccfbb232211248d1465f8cbe246230dc0790ad712ec04e45058cc21a8210bc47d030103fe634818081fb0d844f0407980f202744a580fd042e03fc37e895711ea0a4207fc29102f6141207ec09d129601e407f8359042e03f4148850506161bf44ab832d198e1d449338c9b1102441a282c41d0a0903f604e894b00f203fc10b83591476224455180fd15420c2c37e8429028e29b4098903a842f269c1bb851d0a72523c3fd80e30db103fe0bd894a816b107405a407980f2107407f4079813a252c03c817b042e1414287847306161bf432784d510aa186cab485c919f514161bb851d291e14e4ace80e30ff61ff48e68975185e29ac618896d01fa4b3447192af0c52180430287de842f01e41ac86c707021be42978ab326c215ac47985f30b0a141410b497586b20df414482fd236e331c54e496984e2345a07ec35501f9256e31285b7031924361ac895a898f486c26340fd840a0ddc28e85391c2e50ec4018f950ae61fec32c86570c0217a43ca87e101fa1c32164c2c904b115ae1af93b3019e27ac2b54253840a09c412942558ef20952483c09918cd23d619783232765207630687af8b7e008a24fd2670ea21d1469d8d16813b1ebc24f881d013a2de429b959d16fe117c5b7409d893e1ebc04e881d0a3a05ec521850f133e4a0240ec49f013a1ebc29984c30ffa20740bd887f1485207624f8b7d0f5e130c3fe87450ff64724ace8b6f0a3a241c251856d16fe0dec7ca880328ba356432b812f025a2ddc06e844d242a05ec521934b08e2044c38847af893e287c5b8449f893e252c40e817b0a3a1bf418583590a7256743fe87af148a237e663832d12ad207624f88df12951ebe3fe87fb06160d641be82890b5e46dc52a449f929620740bd8359093e23d428e959d0a721fec3fe91c910a61d148e687af171e24346ac945d281e335c68a934b259a34b404d812f025a173c32b8659006618f445648f592d229541be828905fa23d4261449f852205ec29986f9134e25d428e85390a1e1ff43a291cd10fe4d2c966940d08e6042c31b849f11e525d6ace8a44903b05ec529851d06b2567429c881d171925a6522881b14a9256e184936092970a4467c90888ac31584a43449f878a127a4a1c7fd10ff143c3a291cd26963454966887f1a59085e28787ed08e619441e282172652127a4a0c50f1b4e0f046588e268fbf146c29c87fd239a3e541ab85730da20f3c3ef493f8b92243a43fc0af021618dc2f0843f1c4e21fa499c1a10541186e1af95b92766084427045198a36146454e44e18b46186a121c4e110950906339949a82e304c41208171048e090c9fd490f819e17dc487492986da35ea457c6f90c2a22ba493c6890d0624860c6870692330ddc9e14913910e099a470c1db27fe251a46cd26702f21d42468c2850372359c09e93f283d317847c141bb837607a2383c43d249a0f1438341a580e6491c0d248bf809e0f2203dc07b028912e600684b89173024c047801e9157168c2e648a7818e368a2b5c32f042215aa451c00b025117961b685e52b11226e562926890e721cc632488190ae1d44440489781ce50fa445c95b09fd220e981945c90fb051c81d487584ee09cc56347cd89fe1f32439c09918ad21963a288c490bb33cc21e482186f25052402cad3050a2b6a400c37b027a19ac94f93188fef2edc0dc8afa8fcb481ca0547dda6aa41ba3ecc13325891f3e29381a68f9b10f421f83c70832007a3e5c5291a4d1f1e0e980228f83148c43947b38682)) (q (ReplayFast.packedGroup 6 0x27429c87fb2392214c10f92c10ae617841218e2717b23e0c23989e9079d087e0bd80030276144c221821e8357287c0bd800302760d440d5851b0a7215cc3fd87fd0bc2472442991cd0da218dc06682432b66389c9268f83078a13f420b82d9061a0f3e04e835328ba1cf466b8c0f025648bc9ca430d813a06447bd87c70e790b6600185330e0219a20d5c17b01620274001813b0a062d0c066824318c206ac436897d18ce093c2e48ae282e70e0c0b94049841a0e0c3f88193041a0e0c3f8920103a601240d88234849f077c42541ed82122a6a04ec24f013a0d44264824f05b20dec485809d10da14741868a53149e29341e78a4703da1e843d4871927690f3e26a8a4d0dfa171c524845d23450c36148824f05b205ec066830d143e11cc04e886d06a214745cd84d50ae614e42f084db0ff50c360bd824f05b20dec485809d06a2248c5cb42d9849e0274001835105b2132452a42d98006093c28e817b0fbe25bc5ce424f8a3a0ddc18682d906ae13144138f950a725674957948f021a1fec3fe824f079d13160b182d9861a026430d84c514b60b641a884d3105a29e2269c53701322a5c26a83770dfa3e54a47824b2251131630d830d013205ec2628bd7069620b2262c291019a05ec186886d06a2131441684d289b73e0c67744d386ee000c23884d5255e385c2b9865502561784a19924c898b05ec29b8099105a3152186c61b0522000c121830d02c630045fd882b0989132608a8826861b090c148861b00060c345318aa312822b941a884d309b50c361218abb0619131647f8be8861b05ec148800318c225fc0d5c0cd0355042628d8714800702c400140b58de22072001c2430212287c00180b517b20ea410f41098006027428e81090619117e4a284c8861b0ddc00180b5291e038c5eb421fab3a2f2203cca4f152e1fbc51d4003861a287c22f829100f219dc29781590d8e11cc3f684d5098a105c20c89730006060c2d6953713c101e6148845f016a087c4c68078892f4c7c90f41aba4de10640d5445f90da0c3422f8a1f0a5e056414880b50d8e1fb420c849717360ea4ace8c12892f316447f81ab188d117e4368a1f016a090c62f41aba89e134c1e081ab117224540c144438f8a1cdc286430d816a422216cc86d153502d60bd856b0e9223e405886f907021474148824308be263449f830d0b924e24337929705b217f405a809d164a2fd44b48ad0816b02d45278a3b092e28a205ac443016a2c5c6958b888ad702c437c85330ad6261c3368291048629744a184c28cdb1be430a94170a2a10cc32a89870522090c31285f30bde240c676886314d915ae41b82910486027437c866d24da50342b588f30fa60c542e085f3122e277c2c295a28cdb0ddc3368bf4906f1be414880e104860e0428e8163106e49b4297856b0dd6265432a8863137d20de5278837152d20762e4846a8e4b16a417b464b8e8a22f22bbc06d028915aea0685c311e515a64a785068a2f23242c08624897703c403240b5888602d448f8b308887247c56c40b5840a065c138905d0372342c6154079816a01e4626893f167a110c53d8d210e86472445b4443972e03341bb88b70ea253a41428443181d0c86192958281c30d6c07093b3019e17dc150872504223e0c1d1864b13950c360c6830c86370ddc468430d903a1892132c18d0c49090e148821f0162090c13280cd02f6263c099959d121612eca178bc906ce027406c861509d609aa132c21f04860a44132898d0ad509964c7821f0a2e14e43fe91cd0946090c05882910a66242c25d831b013a1b4c30a85e10c4a1be443f8a588487087c05885170a721fec8e4824302f6263c1d78bde8487087c28b85390ffa47343a287fb239202c414884a304ca14dc53183571a2a4b346968d33127e02bc31b85e101b22ca446280f5044e090a132c21f0a2e14e43fe80b10522128c299887f14c65394530424399e6019210fc2910a2e128c14b83510486087c066817b0a721ff48e686d30bc23e0c13286f10b9215dc1888147026640ea132c291043e03341a885170a721ff48e686d30bc21fec8e4830d048605ec20e8cd9097609945cd421f84860d4414b82910a2e087c18685390ff61ff48e491cd0da6178484486f90c4a1854190845f0b9224fc4ca9269137d0c8625d8a5284870d4414b82910a2e0c3429c87fd239a1b4c2f0892b019a05ec29b89470642140c66c8b43048625f42b443218a2e14e4403871d03da0c824a3ccd918cd15a62b489469257145c29c87ff0e7e1fec8e4830d043e0a5c2518533139a171c2e48537151624ac0999562939b0ebc55449bf948a28c424b8a2488871bc478285770cf2110c3068f8307ce3dec0c64907a99e26fa238c90718b103862e5890e81bb1c2c22680e101ba1f6c38884a90c5a11c24e5c4e12b7126fe2fb82a1132a033c99b47cd8a1e1f324ddc51f272d26de1c1941c80b7149c02d45df8b7e177a0e5c0e9039526be01f945a84a70dc4129418b8ab2062a4cac90f27111f7e1b689948f97031c3ef47c18a3a1f2a2afc51d0f81110e2af844291f3155447c499b813a2dea30dc2970c3501e614b8078905b0dac41645df8c42177a199c32b066526662b481da922f2b2c04e88ff159d15162a28f31044a3c7a2a2d0b10a8a448a413c51d122e14e21a6c34d032e4fda2e8d265292a) (q (ReplayFast.packedGroup 6 0x1c4e0168468852724bc14981448d4b0e0c9e4468da57a010c07a45ab8cda165c21b857284bb097495244b58536088406d43b38c3e1f32093c7fb0bde10dc3f8400199721884000871303a6049c1d9400180020bbc4df86211971000665c82fd07064c94310828905fa000409385ab0d1a4fb49564001896a16941ac8289096a0bf415f862f273a00041c188c9110e26ec4b694a4896b0d6417e906300021c4c1d981d103a612d4352825d024f0a2417e93ed06b20e0c4d0828905fa4fb41c18897255a049c4a249bf85120bf49f683590706225c4e981d313760a2c57a49bb85120e0c4d0c00120c60afc9ce84b50c92232248ed35521723e2422581da8f5b0e0c3d648158be2187c48e404f809e20524cfc59b20c9013e243804f239d0de64cf84db06f2130a4cfc36f06d6117a1bac453061a0dd43ca835b1ccd035e06b90c681bb14a406e447188e22e6a4c7cc4314ea148c0999598857b0d7c146864705791f3e26d8513118a0d2c3e7498d8ae614740dc889e93172af456f809915c516361af858c93130b0c1448316930f0ec417c497fa276452c2118f3e8f630cec3d8497d869238ba4b7c36f23ad05c60b8897e8caf1e8423984d119dd16be18082890f4216bc3d143398cae0ce40bf8a32867325bc51f897d1482539451d865709a20ce24bec6570dee195c19c896f09a228fc51c897d147525fe098950692fb0db432b81332af21d4c3ab87e910b64f1452084dd146a26ec32a8661195e28c24b7c33909be195a19cc33914660db432b834b1c5e0e3c51d87a10a5611cc677885f14810ce60bf865685771c540cb87d280030ce400082ba8d9b4e1c3664969850a045414e495981c623124a8c4370e2923a634987010162416a063c35f068223a44ac80c7128d253626d81b910e51b8e31281fb0b0e1b8a4a3c3252539250e1b689b89283149c0ba493f813214e22efc8870bbd24b604e926708bd201626d92670a6911a61f984688007000c40247f780061fda43ac00310e911a600184689257000c6fe4923800653aa39cc0030e71245e0018c32922b000c58c490b800624b2481c003190923fe0018c9091a3000c4ed44678006119a462c003171522f60018a6e916f000c5e7489f8006309244cc003183921ce0018c1090e3000c61c486d800630ea425c00316c521060018c96906f000c63b483380062a7a416c0031915209e0018c5c903b000c652481980062682403c003189d200e0018c448fff000c63147fd800625423fdc003164d1fc60018bee8fdf000c5fe47db80062f6a3e9c00318051f1e0018c048f53000c599479b80062d723ccc00316a91d260018b3e8e2b000c5b446cb80062c02364c00315a519de0018ac68cdb000c55c466980062b6a333c00315c1195e0018a3c8ca7000c53e464b80062a9a316c0031511186e00188988c33000c54845ef8006297a2f4c003154916b60018b088b2f000c515457380062bca2b5c00315d5119600184648a73000c54c4537800630b229ac00318ad14ce0018afa8a3b000c5d7451b8006294228cc0031779144e0018bb689b7000c5cc44d380062f0a264c00317ed13160018c9c8987000c63244a98006324a253c0031951117e0018bc488bb000c5b54453800631fa226c00318e1110e00189c2882b000c63e43cf80062f921a9c00317490c360018b4a85db0dec29484f110ae1d4466b81750caa114a0d1c5f5034501262f085f50332012216cc68b08bd0a463438618815b02b445c407b88ee01ea137c6c90d96008a09ec1b9027a4042121c3232011087e6aa8223044a3c5a0f6d0bf268e43e204fc52106de0bb421b91c910a651746ac8cd7281e199c25487db013e113420a41ab958a35ca0b9c003167e52ac5ed413b8c3a269209ac525108104260018873173102c60018ca2813b327c001c0b1026a05cc148882b0a1e0274001810909aa267c42b875101f5042604e81350006146c1ab823f0276000c1bd813502e60a4404e835702122fe4a1d8573104e2f342f0810b129a09bc0e887cc82e704d4001851b06ae02741218109047e2fd409dc98b02ca3454089810d01ba129a001c13506ae027414881ab02c6090c084800318022ca428e8bfb0a1e20ac5f4845d0a72209cacd87fd021618dc3a291cd242e34546968cf3131104d609d8109026a29640018a6310e2090c04e829114b6058c517817314c21bf428d85390a6a56743fd91a314ae1b0ca4a417386aa0dec28d84c31f2a200c70b948f0ae61fec30185ff0cae04b422685e90fc61e5c3ed4163819e194a09ac1090276000cac98a628233206496641118bde46e2084c17302c60444084811906f63e542fe83510ae6178409a4109ab3a04ec0848a708233147409d81ed0a71044628e809d047e0d3c4138539023204443fd87fd01ba192a0f6c7fb100e472438e8353298e29920b1c1730276058c001879882e705cc28d8ced03d9037642991c906f63564a2e940f19ae062406e41ed813a06ac0b9851b03da0c14a4a84a683db05cc09d851b048607b41bd82c71f2a200ca478e170b2e113409692150c5a1e6c0848832835704ec844417382c60a4409d809d0006143c1a882431546146438a853915521fec3fe87ff0cfe47248e6873f02e61b44516863724864dc444f8a8a827704ec1b68ab1027705ec0d580b100062f7c28d813b019a) (ReplayFast.packedGroup 6 0x31cc04f8c8101322e9c04f8c810bea311c20a817d092e1a6410691fd0646532443445f582fe105204fc5f5092e027c2d7cb4d0b5e10dc635409f882a05fc623836d06ae1bdc315862d13f25364159809f239a34b43a2841518d6246caaf923d084e1294ad3462d9992311a315cc4712d62f9a2d7c415013e05fc623409f882a17d424b809f1902217c2fa8497069216ba2fac17d0829027e20a82ed18f231cc970809907d22e9c04f8907169916be7178c788b1f16bc5f14561864a0c8cada454d8a12137c2768ac88a6331ec29884970a9a25f4624454d82fe114a298c17d08a504be1a5836f071e1e84429940f0a5247246b989f50f4647343a2934b1a5a4b3468a85750c7200cc0a9812f025a026c32c85cf115913b627690cc8a2f109c2128fea8a1f05f424bc62d092e05fc53a44978a1e18b4295849715160d2c32b946a8a1f32b454344978c5a1bdc6568399150d0fa61f48c09069622640be8a67092e198c60d449787d232b460443e982fe226202dc41300b50eae1b79514860f163c1e442f581de364a127c36d073a134c1a8890b12d6336428d851928d619fc3d087a30e3a13548e48853239a144c2938175025604b457e92df25c6117c36e86030bfe0bd428e80cd049d0bd649b92410c560bd2127c5130e320a5c2e3922f112a25ec48a824f060e19da1cec3950ee6136a1cac17b2916146a1a1c5ef117a2be42f44303a4ce14da17ac7970c821f8a16dc7511c6506a62fa81a90ca24e8a166c5330992065c3cd429980ee3e1a063c56f018d0a4e29489f484cb149c29c425b86ae224c1c641cf90e6130c32e87fe836b22f40dc851a82f30d2c1aa874882ef05dc3ed83490bdd05de1a2834f0ca5057e45e85e90cba192a055c0ab068104063e3881b0fa5035e1b987950406338a061ce9304463a3a052c1310266308a000c17f0001012613788c88003029432a8001020205ec0af86730cfa19fc37e889d00921f1c3f787fb0f820dec09983af01861d5c9bd82648093057c052867f0cfa10a419386a507d20c1444e817b0202012400081770cfe1f0406b85ad08ba2e8440e40d78cfe19541bd8d212b2e1d0c365884b1082472442980d7032e356436f844f210905de182889d0cfe195432583390b2e20cc294837b032e04cc1d7875710b61b7c2fe896726aa0bbc800415f8002057c3e98001014a195408082cd0f8d057e0bd8101014a19540bb864b094e057c8f7417782f6029432a8cd710b21c5c0bb85e90c7e1a720bbc0a50caa335c0bc885682bf211c4278853072a335c690864a82031be4080837f07460d0c473817b014a1a2c34486830cf2012400088af0c2a2acc0e782ef0d4e09949aa851501b203bc0af85970d920f44365415f82be05dc42583d10ff505de0bb87ef0fe204cc05b8f0e82ef0454690819728f61d0c18e91c902ed057e19c85ef0bd2065c9a6410186fe1be405286890d061b1c16d8615073a22cc28b404980920c0c0e4800106fe0e8c4738325064e32ec3f993f901e208042c381b50762275c0c9404986060dfc0528101066a32ec10a81c900920004310942b01e208042a685c30d0a0ec40da41018c424fe2024c35b0e0a03bc07380492411035e0ef821926a902960bf825b02020d5c0af80a506060c14000823f0742035c2f082930fa61f1ca4994e5024e1fbc41586250bfa184c96a940f0b9a215c2c2886485270294182810104b60e8408a948b1a42394425387430c6e524c8e488531ef61c54a07873d086e17f40e9826511fd098607989af13b9035e1ab86d3200a11bc42381150226043406e87c68073035c97f81e10071096e05283a1086504060bf80a5020205ec219864b000205ec2f783030b2e0e0c18285e904c20ce40cb863f06a25394419853905260a6430c85eb12be357442b87510bfa1cf412d891c8533065c4ca81db217a1c642b087892816042ca2792d485270a642f74261841a0a62080c3a1014b05fc052869102f6040437e86f904c20a4c32585e906a2525431f88470da10a4e052869102021bf437c826102fe0a4c15dd48b094d0a4e08080a50d221be41309495196909860bf817b000217bc3e39493292a1fec0938743108e19ec4ca9585279634b2080c17f014a26dc0e981d10d220e0c0bd800111ce1ba41d19355064a0d0c17a812b0c4a17841308265052618dc08087c71cd65172080c2bb020251d42cb4101822a04042d687e51a41098615d80c328ea165c2d68101822a2b141bd9598818717bc3f887c711063462052c001070605ec31088e702fe0e8c19282f502560bcc0e482610186029430a82bb020251d409342bb86721fec22e923506f6264212ec21f27f9040634681ac818704ac2cb86c91a421d0c8e4945d039e16b2052c0c3070618841d1832505e609840e981c905ea0cac194817f11ce097435280010c1e18544ca850f0756040429880f5008e13fc24b944f020e0f0405295a505763a840ed90830e263f1a15dc2bb03ce088c76a845d0cb6212a298c1c904ba1a9407985310c3a389a080c38300020974352862107460c9417981c903a6098430783ab0c2a030c17a832b065205fc080849701ea14c604b861d135d125e02380c909fe2514083853109ca125a080c38300020974352862107460c9417981c9132a0bd41e0861d0f9a389c08080f32b4a3af487b8fd321f6))))) (q (q (q (ReplayFast.packedGroup 6 0x6c43238ac5057e042c0a743bf826217242f8810b057a08cc85086c5077a1f04acc862b0b2d0af666982bd12ed07760bf835b065e4ecc1cf889d0dfa4d4c9c682430b8e077405780f30bea18ac2cb85ad077e3452315c0891d9d17d6334889f12aa02243b284211df116be4ac853689ab1bf41ad895702fe05ec1b3832d06160e7c44e81bf0c9e135415f892b021617d49a58743239251742d745f5aa1620ca2f8c2bf0c8e25da2eec7ff104e4f14261435586ae0d5419c45b588ba10dc254458b8b16199a2d7c81d2a1e117a2c5c9290d9515c649485188ad7463c8cf83ed22ed119e1af823887d712b42b8408b87d6022a1fcc3eb08cd0f661f583d887af0fac1eb401d87f20072043c0870039116622c801c87e70fcc00e4085810a00721f8c3f100390fbe1f7801c87db0fb400e45178de2145a16dc6f505b50cf619e87b085b314bc16c41638a4e197a070c16301c112062d0848088d300c4234456780c2267a0c5c56703150a46297829087ef0dec1fb454d87061eca298c1df0fb9145e1c386748a1f09bc482448180d212040e345059fea145c78444e78b0a22fa00bc017114513961d892ba8967050407481d10f59093e127899a896338cc289449790ea245413a866c88a74b7c23989a288a34a942d982f3064a2692226c6711269057e10c885d04b904060af81010887129ca4587c6820314a40808871291622da080c91f0201057e45e85ef02be33943254441844615e4123827b0efa1dec40b87ab0b6910fe2ee8506882b04fc14543e98122023400f43cf895a09a21e6c0730eb9003e0078017012d0dd6480903686a71144249434f884a41d21a2c92b20490bc61788338861b0f3400e42db80020b6a178c37713210b6e95f888f160a27f211dcecb206605347ef42358f0208d478d82231e9d08d61108225213906a6690811526ad05c6a4584c882cf1ea421b889e8113022400e416585ae162a07dc97f1e72108479e409f8966139c258403b850a0db41a28170803b007407d84970076200c11d8c49013e310c0b2926d07d2310427882da82cb007401d880304761bdc624409f803a00ec620823b1892200c04f8165094603ec24b852d02ce2e449338377110a1bdc3a8898f17a61f243a2810b0c1a346431d81a9166d059e00e803b047631242718802813f0fa40b3809f06e608d20b3c3e90cc2007401d80fb092e04dc1cd8bd314220434089816506ae08ec62489830a46359c3a887530e8a1cfc3c987e91a32059c0aa84b3166e02cc02e83e50e122e4439083f50115059600e803b187e200c11d8c490a5a0bc43a887530e2e059404f86f319bd059600e803b01f6125c1ab874502ca042c0b380af239a200c285823b189234b496685e10c6e11041e286f7087e105c31d850507d10bc600e803b1882200c11d8c4909c6499c5c8423b803a00ec40180fb092e08ec1768c42847708eca72809e847700ec00e837b10061bec11a8399188508d625180fb092e007401d88030df6263cacb810b0a9a2f4a01dc17f00760bc43a88235197208ec1f44235807603ec24b83cf022a3484a45846f0e861d1c04f85e10f1a08d418683e9060a03ec24b83cf022a56bc10c8fe7211e17249b6430d879e00ec07d84971a421d0ca45809f022a11bc2f087470f1a08d41a789691a56088c2b5830f220d08d607d8497069e0c3444e835b07d20a144b4819506ea08d406f8203271e0d4a178c0fb092e1d141788d21079d0bc68e68745007603ec24b8359269634b408582f1013e0c2c46f42f181f600ec65c83e90262125c34d881b0342114c29e940d06a617f4479844d093e06a4186403b81f6125c37e86f9013e114ca4583cf00761d148e6934b259a042c31b8a1d10360fa201dc0fb092e1bf404f948b079e1be4229881b007508ee22192688343051c272905281f705f400e817b100500ee27483e8803b007407d81a102fa00ea0d0c01d01f61bdc1cc850f195a2e8c4e28c6e80770d2c24b841501f614c41b684f11581007617881a10a1e03ec0be849700760074588836d0475007607d817d092e143c04f86f7003a0db422d83d321da2dcc2f080af0c4a27ac308877e803b143c07d801d0802474a01dc1a106d609cc13a803a8b1f17c4306862488031bdc2968722807703ec37b840100760fa49368cad169100ee07d817d092e1bdc1cc803b1691100604f80fb02fa125c22d834b07120074565840107d249543d1831713f1007607d817d092e00741f4840188021bb200ec0fb02fa125c1a586f70a1e0b1c92a83d321da1e8c2f080af0e8a536490e934b03f6164c2c7810b01ea007444841a1813e143c20a80fb17520dac139827506962d3c577817d092e116c0d08be885e3105407d86fb0b5e0bc407d41a183d6068468983e88a1f03ec271850e8b5f0e64298450f882a14c407d850f0e82125a2c7c4f101f507ae17f81ea882b10541a5836f071e1e8c07d817d09e2125a287c17d01f5105607d817d092e10541a5849706de25aca2c83e9076a38bc2c74415813e53944de812e81f70d2c20a836d0a1e03ec229834b07520d4c670844c8a1f0fa41a581a70887149c22640fb869603ec20ace2f106d03ee20a844d01320d4c1a5836f071e1e848e4885309aa03ea20ac34b28b20fa41b78443013e04bc1c784970f4227a41a980990899027e20a850f0b5e) (ReplayFast.packedGroup 6 0x1b22114c271045118661b58ce08c0f49942d58873075621b22d5c8510e3a211c8e4925524e2130a129c179100e049e2f8889e81af240c06b851d013212a43cc80e30a4e247c93381270eaa24343bb82530b5517d60bd80de8be32b140d345ef813a14d4a2c85368bdb09dc2f588068bd3090447e45d7844a39da2dec1811b260c4a269c8c509a6206c22f459f8cee23144cd950d08bd064610881912549165e29381311baa49a22b9c537013221b22b3c4c30a6a181c26d455388be51dc462425784ae266a29ec8b10c4914e600b86af06e914c62f6873112c5145e28b85d711b5146e83f83610301135616680bc892f163c0a4c149130110fe28484dd091a11fc2459544815702ac21f449388ba16b40cb87c6886b142c854441f9f02101e8cd917307da462a0f9c1f3216d0fee21a888a87f3109c1fac227057d0eee1dd917087df173c124859b0c150f9603489c687af45a477783ef23050f0e1138e78877f44442a3910c8727428c2a3909a86e30fcc78185471df10afe15f8b3885d722fc249855505d6005491b435593120c621a7c185044e0ce4059810d0e050d3677c83f123150d1e1f7904686870d0c1f683f11dc50d0e77683f322cd02ae0558506863f0fcc8b9431b8af215fc8b542bf857e2d5a187d14f1daa0fc48a240fb92fe0d3c07d42eb8aae0f1420d42d586920d1c19c42d19dde107c77c42cfa34645e41f983ed1dfa3e048c842c983fa0b02159d10d22360fcc761429d80020602136c5330b5a026433b4265a39206aa104c9030f32346c28e4207892e136c3a482710ccd080e21b891481ff147413980fe83c720f43d187451c5e34843f741bd9b3e20f20daccad1095045e26d87db110a209a087c30d013d037e0c080d784da22f406f81b50a360dcc06b85ef06b204c408785e91036192c08b873b037a49a43a987570f26216c30a93610a7a1be4486958f1066051c2cb86552a160b540858155036e0a2c0f281e3017a09a425682b300a203bc9a083c2837b145445a411786e647241328174821f06d428d80d7037e17ba06bc10f01ae14e2087c26d117a0a5c0da851b06fe037c1aa85e9068620cc168853d0c95035e293826d117a0a140da851b06e60dfc06f83550672186c098886324d2035c3a887530eae1e243c1879310b6080c1048207059e06dc2cf8267021e17f42cb940f061e192c37a896110f9043e1428197069a06f414e8553022e043c38841b584da22f40da85ef050a037c19c837129d21d4418f41b5836a17a443d80df0672081413688bd06e20d541c0864b24e21d443aa87830eee14e4071860705924de20dac69b0369037e13688bd01be17a440d864b06360bac28d431b81be06d613681b481bf077413685ef01be146c18d864b072617242cb4393917a0efc93893d1056d0c6e06f851b0bde09b445e83fb12c2165c18d883281bf0e4c06f864a872709b445e8373077e0dfc2f7828524e21d4c3c982cf036e4a0a18fd2670a7109b613683d70bd109b61be86fd12ae17bc44e8339060a000428d85c90b2e065c1388530836b0ddc2f488bd077e206c32583810df214e4071852724ce1d543a987770f2606d42cb890d0bde0d0c431826d106506d645e823f036a0fd418f839287af000428d893f0c96269c29c85ef24ce18fc9c18752878717a400088bd27b2192c37c853d086618542de4303860623121dfc131117905c626281710a710eee77b83ef23110e561388394873f0c8c996439d888e11247ce40ff900e03fc47f4395832e02f21c8c7150ff6261448a43698e02441a02bc6f900ad052e2cc844702950a8e2c29570850f129c31f87c684b718ec30687c884af0e74269425189a60e544cd42458896166c2b382511025083e2e583168297052c1eb41bb8a561fb205ec0bd20ed065627687b682974a241fc40bd817a3a7c0a584d10975052e05e8e9f081a0654839814b20e20fb40ed414b83b641bc05e8e9f0dc24174022840d032a41cc0ff814b012e168c035907b04d23dd442182510a2502f60ed819520e60fc4203907108d202f483c8599048902f61f8846920f2187483d844707f24a2405e41959f02076c6c28fff08063a7c1f9814d20e212347e240ff857e03fc44f819506d20d2c34d8389071e1e8c6348a090c3106563f8863f077503fe15f836d01fe18640ca845b0fe1065615f80ff0c32083c15f80ff0c320e4428e82a306be0a5c1b682c70696234442491e913721e843d187a70c7a18e42f087750e8a1dbc12d90ed269606540578113021a08e4101879503760a1c386872f0fc202ec2e7809b04ad0e4607f861911a20f9409784a8854709d4107c1eb0ae503fe1b682a3072203fc107851d04ea15ca1c8c7730fe10a8e065834b07221e8c3c585111b261f143f8810b19fe18fca6d82a2857f1e640be833907861e641cf8b5909c60afc589439f8f321f5438d87a309e22d4a15fc36b19c22d42125c1b901123a42119c233057e092c1239018857f3d941248f6e8467404481482511ecd0066144835f26ba08343e593370706006411942bd840a24643bc882083bb171c18581bf0dfa255c0bd835b065e135444e85c903ba05fc1b3832d073e0afc43688bd0a5217c415e810b04665664850892b077a1b1215fc30b037e1bf44ab817b06b60cbc26a85c903ba05fc1968367073e0efc04081310b6e)) (q (ReplayFast.packedGroup 6 0x48c08184790e0d02ae0558c69030202ac63480df067e1d4400087eb125902ae055817b01be110c0bd80d38002094405fc09902e102ae02687ff0fb6522c06f80d102110136055834b071203f404e80d3070e185402689ad017e03540da8a0524c90356717882c817f144491087370f890136055834b009a037c43f8cc8809b034c055834b071203f404e80cd19f2140c07f8127124e51ac0a3831301aa37043d08f0f256a472405f815f04424004a7d8cf3009a4d02093c38901fa027406980cd086621bc3118f8281ff33e40668615025624ac493811d09d62784461856081a702ac06940d59256051c189901e81a70d2c1b6838f0f4247242af8e2f1ae62104071851881570d2c1c480fd013a14bc1b68473071e1e843d191c9239a02ac4d681590a22034c06a80ff24ca53bc92085e10c6e048c10380bf024e0bfc28d81250a75048e0658363067a08e206ac38901fa027429781590d8e11cc28885070832033467c8417024e1f1406a8d290bf2060c246856512e5034e29783a9052221bc340893901a6033449040d3817e499432f8e33120502fe0d9879a815702ac1c480fd013a04d41a5836d071e1e8c8e687a10eea11cc29786c703020e144d883a90d16056428885fd0c1a184430f8507017e364c12b81230e0e034c20d894f063200547c888bb03b21e5412690be8247069c23c41038a2211ccad990a9078e122c16c40d38e0e008c0d1820924ca0e42055c38901fa02740558621026902fe0668fbc81570d2c1b6838f0f4647343d091c9135a02ac06680cb0cbe38cc32894ee81570e2407e809d06da26b40559401064614bc4378511026a0d2c1c787a10f1e364c0b7831304ae048c3118f2921f6440487f8243283602f412e875f0ff61ea409882b681570e2407e809d026a1b94343868108e614bc36381590a2202fc092810302d205ac49080aa817f0e24239851101a63f4c18983170b7a33e406280bf0b96552205fc4c1097a02fa069c38901fa0274288813508e605b46c985bd220243ec0ce84c1097a407c87c844701a505b61c4851108e60db40b6849b034f18dc8f4416d898212f405f901f01e618ca05fc313062e0bd414580f3017e07d403f413588e614bc363910724da37a42de818101e605a40b680cd1d8e141c98e8fbd22524bdc4cb41278696095c13986190f3503f61c486d706960dbc07e8058823709d42f286c8813b0274510845f06960db4010838f0f4247240d580d9023614340c0411b86da0d2c08d85ad071e1e8c8e6845d095209dc0c08cf90926190208dc021013a288422f8383158a0d2c0e4811b05fe254c992411b86962b141b6838f13ea38bc3d087a5025620748e4871703560364555827d094e0a1c32a869e81fb036465f81aa80b32b141a5940900b203f40c0802102361724136847d049e2654487809904ea135208dc5fd02b2046c093851319b610aca77879b0bc2032c12182370c4a03d421886ab0b66164a093c09908fa093a08dc51d0132240a02ccac506960db4380805881fb06041a5836d00420e0c2868ac507ee0e3ca04879d0f4217f40e481d12992225c10a811b0e020c641fe80fd11a9046e1c1836d06960e3c3d094c906961e740e985e8823319b433b85ad106214ca010c11b10e6130c01092e1104d00860d6811b098614940e78873103200844918127026a19c4044881b24e24b14a7a87ff0ea21d5c30185ff0216473442d86db0cca069c06f891f023234b20d3c78b271614443ed87c526e212443a486371a8104d62e4811b098621cc40d87fe824f046c26188731036171c3ff411b851e0d2c01081ad023614940c08135024e19c209ac27704ea069c47d87ce824f06040d6811b0a4a0a3c1a58127034e23ec09a87ce824f0d2c0f68607024d07b60c0828f019a33e40af85c90625069e0d387a8836738cc3d44021804206b60d985348043008488381ad0e01046e261865910d9008601086bf0e01008601085c9023506b62e48020823744840d6902f0236073e0988872835b44a48908657124612fc97b91192266073c1a5838d0f42214c0f640218ce200849a3892304a621cc29a84c3035a04c418b8525045a0c4422384492806503a188d2c32049094e3388021268e248c1a581b3035a0c5c1c687a110a608b40f691210d821ab496184cb068908b688c86c10d5a4b0c265892b204507b622384450dba069c43641ad836e43ec0d681ec83670d2c2f741ad888e112488088251f21034e09885368043060406990fb06d242fc08d8873129a04c480f92cb04a606b4010822d0365094e4398131203e4e2c0a341ad835a05cc05e411b8696248c1c587a1069617bc2f8871910d9034e0c0831118d20c440c080d319f216aa069c17910e6130c08487490262181c96282530bfa034c07e811b079d19c6334866712ca16b22d5c5ab10da1ea41d5889e8cc724ac3cf45ab82f251642d584a988ba4994254465f8f52499444f465d9e06469c1f891948cb7083439686a50add19661a585f08caf24ac0a388e885930fb41f8913d1dae122c24682c88ca714d422c88068ca31e6c2f589028c974b9438343158b960c5206ac5f711120354484464787da3a62320d389017918f6abc83af098518ee2a283a5057d18e62e685510e490eee1a183ba8c5b142c205840d0a9203cc27b92188c5707dc029461b84e2) (q (ReplayFast.packedGroup 6 0x185c000817b01be034404480d3116e165c26440d3809200242e380c50c2e00040bd80df01a202240d440d18cd216b465e86c88067002402486170066008449581bf02f603541cd80de8067002402480d30c2e000401983010512034402c80e701d20a741b088f481a300cc00482a90aba012430b8001104e1d2431e87510e8a034406f8d191a2a201c05782410e0d034623e80088067002402486170002031407184c3104e1f6c1bd87c10266264406f80d126aa00ca071c0090092185c000836d013a0d2c1c780e321321e82071c0090092185c066c36d02f20e3c3d091c900b203640d540338002209c09980090092034406281730e92199c06980bd097600cc2f68225019a22340448e768067422c80582e30065034e02480e10c1e034c00440e180121ad431240dd8b8e002206ac009125622dc26487c70fde02c433587530fd2171c08740d38c260f9a024c0d501a60024062851700420dfc2f081990c3a229419a83270b7e16dc35894990091035600480d3018a145c01086fd06fe51bc193861d1149034e2f08a23000200249f884c301aa034c0e98241036206343a485d1100d035630e80090d721afc36180d305c6074c2f0824101aa063424e88110c110356085811d08de037a069c61d01a6002435880d70706099c19a800901a60bec06e83830d7211e406a40dd84d203a413383350012051408386b90c6a035206bc5b70011034e00480d30cfa184c4db40d380120e0c06980d58b7e187448940d38ce65342062c5c9001102fe1a5829281631f1c93888b68157090400440a3813a359402c405b89861f64413405980b20272026c271027900ce75481e520d10026004803301461be4055804d281a02c2026c0a3015600cc30a82510c2217f400486f9009a05c4933875100b623cc058c92b028e068418a903a80b7037c8e68d2d0bc21d1468a80af0ab226cc383805a815700cc00480a307021be402680df121a12dc05587510f2202fc06286150c1a1844058852f08e620ac4e086eb0ab217cc1e289311a021c1c07983ba81630c0c1c0892b016212c2062c6f900ae2acca0686251b821f5c27b87be817f00cc05186f9070212dc1ac804d01be1b1c00480bf00ae503431288b328a6370447885e10b4a17ec1a0846f0d520a944ba40bf81561d4401980090c2a0c0c019861501561d4425880a30066243430a80ab0f221d4437c8131070202c693489190a2a1fdc46586ea815700cc05186f9121a013406f80090e8a473468a8d2d015e178431285fd0c2a18449e780ab00b627ac479892b028e203c80e891b1319016e06f91cd1a5a197c32880d71236016c10140aba39a34b42f092cd0c6e1d1468a80af10fe062c38340a383020136004804d02f621cc0518c6919f21d244039265108e472493485270a69028e0bd804d0fb60134004803302f621cc1428351039e0dcc3ff8511240a4f4c423810b0f1e1e543e28a0105a61d244138655040a14bc43784da8067002401085f5001200cc43684a701461d4444d40a3924600843a291cd1a2a47bc69680af0f8e17841ac80ab04724cdc05140ab88ba03542da40a3842227e41d080aa806700240198101001205ec0104033801200842fa837b001200841ab80a3017e034c06a88570ea20314a078cd71ab2517411f873d06fe17f432a80b101b209ac19a821501c2178423790051a5a03e401980dd108d03861ab83590c4a17142d480f5074202bcaa98d1500461d3449788511c9503561ab83590e8a473468a8d2d015e178421e8d3b044e087405e878319f60a0c1848cc681a71c5440d87a8818b1d446ac92710b5d02fe00480a300420d64a4993b30bee033c694821111c63e0c90e80ab074227e442b875119ae517432a80b102564c5c26740ab89c21892051c0210146524c26985730132206c26240a382ce206c4a888fe803f1814300864280130024051817b01be0bf41ac8289198e13a400480a305120d640bd80df05fa007c6638751000224b2051c0a301be02ac00f82bb0146034c00440ab814600240008251003e02fc3e340a382f60026004804d0ffe1d240c080a31072211c932880719f21f6c31f86a281470604026801f09860dec42985dd13d2042200fc0ab001201340bc874903021ffc00f84db06ee081405187db0c7e03142fe8535100a038c3c287510eaa1d4c14191cd0eee1cfc6878259100e06dc066892711c20354413926d028204fc1d940d58256128c0d282ca818b06041c289b1104e543c3a891cd1a1e201c066892701c21bba051c18102b21d2467c83611b26049428d8807014617ac2ab87f50c6e1b3200fc181070a185444b80d50fb60a2417a8d93285609a406288a103a2179c00f40d58752209c30a8749030218fc06a8d0f100e0334493886f01c307a493a40d5852e04cc2918179108e21348e4878d02ea34cc18e80d9053e50ac0b940ab8ada05ec06f89a700020944004837701fa2394acb87510ff61d1468c887f0fe1002616380ab01aa000437c817b134e15b41ad82512966038406f835706ee03f4472888502661d443f884c902c61d142368d15015e02cc47287530e7e1b243fe87510266542c089810d02aa0204041800901ea1c3425c8783293a535a07ec7ef11b2210206ac0ab009a06040688c690196144412b87c506ee042ca8588270a5e26c42398611102a) (ReplayFast.packedGroup 6 0x437a0bcc2370c7505de00d903e82eb01640ae91f282e711cc09a4171827e16c4084416fa29244e41f98ece82db45048a483ed227105ae88a911b07da44320b4c1db07da426a000c62d0001059e417800082c710d40004159877e00020aac43f000105261b8800082830e4c000413fab52000209ec195000104ee12d8000826b2114000412783760002092c76d0001048e2008000824313b4000411d860e0002027c04f0001046e433800082330bb40004117894a0002089c80b0001043e278800082131f9c000410393260002080c455000103fe8d7800081fb138c00040e98e960002073c3990001038e475800081c3121c00040dfa39e000206ed5a70001035e5c1800081ab14ac00040d389a20002068c4df0001033626e80008197136400040c989ae0002062c509000102d637b8000816314b400040ab8df60002051c6ff000102762a4800080d7150c000405b8a82000202cc50b0001015e29f8000809b0004064850b09fe22a49544049800214ac1cc86ab08a500ce0bf8000804305f400040098a8e0002001c6bd0d7e0dd2000c02101de000c0c080490002031400484b9009a015c3378c690c8a00cc94d404d800600041bc804d06964b6c01080d904c9013600180010211008601080490006283a010c0030012012402c8021130217f402b800101460422019d49d128d0086001803300b6008406f817703c6000c00081168043016c024800900b2015c065806b0bc2013406280490066000c004805900ae0084000809d049e046c4a1406b80660d74024405b818a000402d806b00de51f2035c021001219fc02c8049018a0bdc0a0813f02a2035c0d8824308a1016e35f800880b302ac010c0330092000c062800900421bc42c785bf0436015ca4c8325065a0cd409d86e880af1bc42df849680670124001800900660084378858f0b7e086ca9d814880670374019404d800600042b3805a8067013402480090602279400080b505123d741af804900060314004809700de01ac038819127660164019404d8092002418089e5018a037404b82f900de1282024c0490012000c02682170041013602480c50006000410380090de225842358662809303140018001040e0024026805712c202c41a5857126aa0d2c494804880af015c058c04d0006000406284db0e921f6c9aa839480af000c066404d818a000c000866702320024062800302f200041038961000603142c540038002031400486fd00060b6c4b0817b070224ac06f895700ae0134364855f0161015e37e838112ae23e42c7835b0b7e0f9c10d802324b6015c19a813a809b0314004800305b605ec06f86fd0702255c47c800103ae25840a3892b0abe02c44cd87ef0ff6013445b40b19322247c1bb88c48007002437e80c501a6002437e80030b8e034431280b10112035400080c501c222740bd8981077a037c2cf800925721f1c45b81b92a120a0ca4c40e181aa0004070845f13360dec29489910be9038600485bf018a06bc06880d501c2035422e87fb0a5205ec17840e184e20e5405e87c7057a0b3206ac009016204ac43580d10dfa000c2db8625000204c446280d5267605ec0ee818d01be1ea4114889e81ab0024058886b116e17d40008d210e86472418140d18162002406280d1025604c4435866881a3031400486fd01a603142d6837b0a52035406885f481ab031400486fd01c502c600180090dfa031405880d501ce0ddc070866902661f04071ccb902f61b244c880de81c3000c058813300121bf406a80e706ee03844368cb902f6038c06f40e18012171c07040e78012000c2e380b10002031433b845f0266038206ac0090b8e0004062813101aa19dc22f80e1811209e206ac0090dfa000c00080c5058e4e340a38131016216fc11980d901aa16b446687530f260ba436481dd06160d644ab864f065a37d206ac1b920261b0c80b40b1801216fc2e38001018a1b2c28c80b11256051c9c68917049603c411940b18002146406286cb00121bf444e8cb9035e012642583950fdd000e0048001018a17f406a80e112560124185800302f6037c2cf837701c602c43f7950d122d02c629080b1132222da058c1b90161038e3e387c1132102c69299318800719a42d6800310021b2a024c0090dfa031402481dd0161012600486fd018a01241ad83a3065e04ea024c0e102f617f402440e18012035437e8001018a0df444e8429060a32e40bd80df01c2038c830812b07621394a4e80e90d5e039a074c001122a1fec3e082f081cf43f406280e7022a3f1c249837b0f825662073c001018a186c4cd40e386fa10a418280e10cfa05ec37e8cb9106a567c177853881c30c941908b0505e5035600080c5001203541be8429060a19fc192832105e6050441a40d58c3a17f400486fd018a16fc2db80d502f601241ad89a5066a0cbc2ed829507460e9c01186b90c69012606293550091035600486fd018a034e0ee830b01630d644ab832d0c9e2202024c0df00020314068804908ba1ea4a8687fa8093037c024899b116e09540584049872a065c2a94033904e14d4329830d227d000600480490c2e00cc00081bf004204840c04001801216fc2e380330092185c00080210cfe12cc3b180d30482064a069c0090b6e16fc0248617004219fc31280e110c211e499a85de8003012400485c7018a)))) (q (q (ReplayFast.packedGroup 6 0x256a03bc00301e200cc01d807500ee009c058920d010e0084050408780060184022873300b6125203bc0610006011439980f104d101d601d80610006204430e804b81e63e0a01dc0610006204406b80f30076188c471403b80c2000c4088f7d008a03c439980d70d6a188413480330042009c90680ea804f000c03080d5102226ac239818f004a049c01d84532ada105c013403b81aa26ac022817502e2251491340038076000cac680ab0095000e01d958d0006012e8d18efd07e24642001c03b2b1a018400180f500964d642c2805b0c42009403b84ff00ea0644029826880eb018400180f500964d6402d802500ee13fc310803b2b1a1614010803300ea021c075cf8d01d202860508bbf03022ee2050c0a1124a2e5c527812f178102860c08a4d17761c6c5ca40878b5207342e6407580c2000c07a804b26b2016c012807709fe188401d958d018a42bc0a3807f0b52075c0fa80e90d26051c03a810b06e901d607a8077085e01d43fc84851fc501de0ad8477263d01d62c280f50096008427f807f0b52008c23a953b263e04a469f403b80c2000c07a80c5215e012c06a847301ce00942c2935908a60124310931f085e1694198815b067606643fc83fb0b9a028449d81df098e348c7208e55048a36ba013c5a5004d00be3eb86b111b9000e00180d5007600bc6688ccf01de031423980e70092141c311862102f210641688086800700ec03a806109ce16141e483b1000600bc77e4003800605e203ac03b005e03bc03a80770c463bf203bc41d02c6021a03ac6210c3a3e0c06b402f805e00ee03b8762805f018407583f1223600bc72081e703ca076c871807511ed00be07583f101de3d4c07b8033005e00ec0fa914880770fc488d919b00ba438c1ea919d0c42468a017c3f123363d4c88d805d00c200bc91e85631f06546c06b90e30c420f548ce402f87e2446c7a9919b044a00ac02e80610b0a08dc0ed8aaf0af215ec11f951b21c616841ea802f233a04c401d86210b464134556914901ce341c2e640f78c46468a075d18301d60d34311919081d744542f080ef1e9a00ac03080eb0c42031404e8f83247a4d6484d84b9011208fc2bd40eba22a03bc7a682250bc200ac71580610b0a463431281c10156437c0bc80750b52058c07588f70b9a08fc0a081df0af5021e7778ec31df23bec77385cf0b32111c23287d1103e0fbc3058eb5047e26d2042c57f0442060a030c1a1033a0404043808500c2050c07b90e2828706840ce8101010a0184043814301ee05ea0a1c1a1033a04040428061010e0fb486a80f78b5207cc0b640859f463eac1f68fae80c30674079810101ee021404d806081ef3d4c7a283ed1e9902160ce8101010e021401482f90b9205e41674061833a03cc080816b00c2153c2a585a10b36460c8b08f4d231a108c30e841f044a14c2030c19d01e604040b5824700c2021c0d080f7028645847a684230e721acc30e841f044a1da40ef81e105f2010c84d414380da0fb42248f4510523c6416381df001e050a07bc19d020205ac123918302d203dc00781df1a2105a60ce80f30202460c7a9816b048e0184043806d0aee050c25182c70902071c2278767233a1cac30e841f074a258a043c19d01e604040b581a1010e45a47a98faf209a460c01b809b00c605a487182470b4204b609681870e1e1dac09881c682d303cc7a9809b006e02040f7873302d2189c02081851fe6006c394875b017206a446b4087833a03cc080816b0342021c7d18f452082458404d844901ca435403781ef03ee51f43999095047e00a402081850e1603e47f640e58892018c123882901ca04dc96787bd07c9021e0ce80f3020205ac0d083ed1f563d34824809b006e108c02f80871fde010439990df030e091c39c86b30c3a107c4b18729025a1c0a043c19d01e604041f68f4d084600dc0d08fab02d605b40ff808702f616a40f792d5213612d42b5408781f2026c0ce810102d606840c3824700361c2c39486b312c6066a042c17f034603cc07780d502fa035c2d386230c42065c9178f8d010e077c042408782fe03bc0d180d501ae1884079817d0c4648bc7c68197056634a46e68ea7010e05ca0d1c0f32b1a05f20d0c0f1033b04040be4139848e026c030813903b608842bd88cf22d618748b64139848e4bcc0fe804304320be413d903f02721dea0cdc61d083d05be1b682d5071d0216159808702de066c86a8edd22ea021412283d51f4603bc7a2416f83b61b8c0b7419b87e63ad477d8245058a3a1a043c0870af5065e8b981958292466a043c087007a3b720b9c1db1efe42cc8338245216104062d380c50042563406a80e7020203840b980b50b0617349178f810ec6114c0ca801729720bfc100419582e6038415c8016832308c40e5418da08a0fb4828418b81ce0f8a076c24901d9060e211887682f30024019802102f205f491e935909ce188c014804b0a8a08dc15f82d1010a02240c18f5303b63fcc8cd819b069e1d6a0c1c34d07e210947a64179830603c407980330012204431086b30c4605e41d281ef04d23e345d5418381e203cc004911b23063d4c7d780630136204431091691586467422780e50e6a205c3da8623080d0606359830d230505fe02c843d0876188c27b809c82fb0f5c0be8edd07da3b9a0bec3d707e20fcc8b0417b9f02) (q (ReplayFast.packedGroup 6 0x176c16e807f0072021c55b8437145101fe144854d00661a5c0598a171315004e172868f05c24b9412f821300fe004a059c54d0912079c3ef8133029d02b6062840b1f0a1262050c62122a5026e310803300ea000c2e5831922a5025e12e809680eb03442e3800280e303cc07880ac80df0334857406788963e6202fc447089e3e6a027c0b50162040a025c5270379010e31b811a808340d481983ed2061005600a903f068e3a6a00ac01507e20fcc81e403b831a412a01bc0c5023e1aea014c5a30ba5007606680dc803716241f8823a802b191c74b400f801e01d400d80f1019a034c007801508c613f421e85e1001200cc02b80d10b02187469485cd0aa216a43738269003a230431b8029092a11c45ce94e5172d00a601082d50d9e214438e816e803b006c07880d1019a0054007843d0c3a16042e685a904d2034c694800900ae15443738081004200cc08581570e761cfc8e487a5092a05bc5ce83af172d006e00d80090069006e00a800901a603344a4804501e9005606980cd2b1a03cc00480cd077601d4007c0cd0012003c00a80f326b600741f68f49019a0344019800f002a034c4c380f101e64d6c0278043097600741f6801b20423da41108449006e40542d081e11e31006e06680330012003c00a80d301e203cc906935b009e00a40208043097600741f6800b1f4e03341f6818501a2034c224809b0036012c11080e51f9e00de2d485cd136601da00dc09b0892019c1f680f900361c2c38487d1047e1eec232947d09e6109409983e521ae43642c08550803b034c00a804f008612ec0c2804100520334004935b241a03cc07889870102003c068803b006e40f400e8f9f1e823fa402f87c3013603e48e687030e521d6c05d80b911a610940b086d4806f03340688009002a03cc069920d009e010c019800f130e00ec25d806f006e028406d8297063100ee10c82350b0200ea01bc0d10066034c00780cd002a261c0798009241a01bc050831926b6013c41f800b0842108c0388cfd006e16042d490ef0075028600a804f008603349ad80d3241a03cc4c3803301a218e44d98581046a025e07d82be80df0c5c8198f3b08460292027c015019a025c037800926b6034c90680f301e2003c01980d1009e26cc2e685a303aa02cc1f680a1058e0c5c89e40b3816e02cc7d640b7892a459c7a88423175502ce225919681430fb47d381591e92436c224809b1051013e06680d1001200ec00a809700de034c0078581009d021e56e8cad15e1013e9ad920d01e603c44c3802100664bb425d8049009e01c411182bf08b201de5ad8cad167501c67a383ed1e9d013e1108053057e0ce421180b321ae410c8b180e51f490126024804f00a710941fa40499e560fb4796403b915619343124015801200cc02b80d1019a031400a848b08fe123491e803b0546161418c831706aa03d42c683290656141c4a786250baa17ea00ac00f001203341a180cd01a65632007c0cd01a65634004800f002a00d606683ba802b003c00480d3019a12340389358801f03349ad80cd01a6002490680f301e2261c00780210066034401a8097260a00a402184bb030a01243ac899906360afc19c8505022a067c3ad8f57002a014c7d480671ed9014e0598177084e02cc00d904e8093034406680490b02014a024c0cd006a025c069920d130e00cc0688049006f034406685810aa2173440692a713ca0cbc01340358012034406980cd00de00dc90680f301e200cc31285a30b9a161c4d984bb13320afca9180551e863e84869803503c204e202ac05507f23d2c78382a71e4d01568c28fb1054e439201bc0d1019a034c4c380f101e6002402a806f0b0218742e683b90b2a43a408b90511f6a3d5c04d80370259012607980f10066525c18c804909763cf47cd9137227e0a04865407187623fda022c071031500ee066848d01a64d641d880450b120f8401d407580ae00241e2847f01a2033406285cd0b4618942f0842d0332208a01dc48d0916034406980cd247a0084151858526b200a41d8804504760fc474a8e8d1da63a8473d863900ea019c255857d053600ec00a80a480eb161498b8551061d018619482c2809f445c1f6910e80930c6487d400780c201241f8919b000e013a030c007230a0d34027c0090cb901260038ef1069a00247814015830a043405b80b30e1e1d840cf4007800e00540048194802b001c0a491a6800f0124917801500ee001c2d3958d26fe0b140698127085e013c07393170c42077c8758fb72356466cae18f58809f032c06a844d082e1eba024d58d009245ac069831e802b01dc0248007001a56343b1801522d60c7c030841b0bb201d2006c3e101aa0bac08e800d001648dc39385550906013a03bce190b0a133203ad16b063e01ae004862480c3001c035840880933b7c2c285a7009207e41e4404980b2169c66a80072b1a48bc16280d51d6e3a240698127085e3bc404e80491d06188498b809b1dfe077c0e1404b9faa0fb47eb403b826229b2013c319127a0c5a001c003004e018440880590c3a1884025809c804f000c03080450e6603c413480330076042c013920d00ea06047c68a17172901d60018061008a1ccc40880f104d200cc07480270076042c04080211f1a293c5cb87df0692347a01dc0610006204401d84f51efa01d403b80ab0c8a) (ReplayFast.packedGroup 6 0xedc006805b80b604d2032d1891ea2108c8b3405b81ce3ff201ac01b018a07ec895846128fd003609e8033001a0294955885500b62bc4626803504ea09dc5f68bad00322d4a02dc133001900f6005840b22f200f409e800d01e603c40008f5b0db2108c9554045826e0f6201ec405001500ee8a383ed2279002e01d8045001500ee01d800b01ce00f407881df03fa03cc032805b0083459c8c491191f5a02147a8403b81ce002c018801580b60052018c0e70479005602081ff228d002e005807d004a3bb2005c003001600542468ff6804b039c02d400b8016005603e83ba80170fc40068003091a002c20e858501a2009435b8089029a351c7f893171a62015c0fd8fd1264600ec7e591ad0c3a3d84220800680174d6400580e7029a0f8c7f8400da0a200340669052801b00c400a90451ad635b4408800d1d3a0fc48254031802a4114018807f20960fc474e804103fe40ea03fc03100fb039cac6403b8e9e1892018c0150782411200ac0150062000c202801501e63c440788f710b22412a018c015076e10347c0803a802b3a741f9803108d2415c00a840300fe412c041814b00f901fe201904b157e01f630e9058802b40bc74e803107e618248a9912b201e2e7c2bf81e71e2203bc7b883ad0e42484c00a40498266012203cc0d50192035a02dc05900720f2c02d83ba80d73bcc77a8eb301da39fa01cc003001e00e4062805708fe170c2dd826f0bc20664283878700b201bc030c0a901e900e60018039000a01aa01cc059000e000c00785c30b7609bc02b802100c210e4067803900260c34004833b066202bc00780330c4a03bc2fe8cf7002601f4257807880fb29ec03f8b3c80c3000c007802100b2123424580f50066002406c8013061a01840fd807d009501fe24f8b9680fb0b248a8404b80ea012c53d8c5f17b218fc573404b80ea01f40258aa080fb012c3b98a5c80c3004c186805901ea036401982a100c201de19c804b16790186003899907e2018411183c280c3175c05e405980ea000c00780570122023402c847f091612340c785c30b7620440ff81fd04de537416082a102ca0084009830d00c201dc19c948b16c901de160815e80c3057c592405980b603c402c405b8012000a02cc00301e6003c0ff805b00b2004a02dc61d087a001202cc05f22b10156463935d06a6119a029c10f0f450126a9a888318cd010e0049150804716e40114041881600f2011c0590082044401140418b0616040b3403d801e000a01cc15b129500d603a8035004200e41b68cd908b62a3a01cca7707a2313201acc5119b2323200dc40f02f9005613f803d00623ab2009c0330072004c00a802100690056021804f0162004c02480e7001e044c2e1813b002a0a840fe801a802b00e434d80130162010c024800f0b8604ec00a831301ce051c02781130d8e015402d80411aa2407c23f8cf3263e0b5c10f40158026039c02180b10092003c2e1813b028e16ec027811300721a6c363828b126601dc029805500b600542468061091654ac34a80fe80c3005424684752a7618bc318807d00c210e203ec015091a0b0c19482d7000e266411a83f1018501de00780b10d8e03cc1f4892108ea05d2029c0130162012400785c30276013c07381130037051c024805b002a014c24681fb0035016e099900280a707ec74a40438042014c00980e7152e32b4021405380a6010c07e80490026039c0078123000a25c429e40558026039c03b40538072004c01ac0e70069010e53c804318b6312c02480390d36004c073800f18aa522c21b8bd71676048c6068a090cc220ec35040438026039c01980210dae010a024c01301ce00840198003009e010e01a803980ea00e40198c588073008400980e7193255e48e487a10ea61cfc3a887450a4604cc01c8ca10162031404e800f01fa2ee41b58a9b12f22fe42dd95991a2a042c0578043190e34645af858f0b86202423d4043802600e465080b1018a027400785bb01fa2ee44908649139211ec5af40138156004c05a8ca10146316401cc36f00422a6c4ae88e502323262009c0b50146004c0108035806a27bc64d8c55025e2a5a01accad29ca316a009c0350012004c0014035814602d462d8119004229e2009c04f00260ed43d191cd021e2a74902924100862fea009c34b06de0e3c3d0805b00125412002c013001e00d40ff80390b46003c2e1826f00ae033406280048073004c0078621006a07fc06683bb00260334ac6403580260334ac680530b46004c00785c304de015c0668621018a187403a8039006a00169ac82a308fe002c002856901e900e601988110b2607dc07980f100ca08dc0148049007245c402a912080a7014c009800f0066187403a8155051601f404681fd01e61d6404b40499332088c024407d8026055400780cd0c42008401a807d235a0f8c9f08ae880a701d430e8621002603340078d850b860ec41e4803307764d2407980f100ca08dc01480391eae0fe48b8403980a63d241f68f508053469c8ca83ed22f9004e3108033018a01d42d18003024202742e585c109f213ec04d80a1062e0a24009932b05be54ec01185db06824ca415781248027026c03a86210066000c2e580a1062e0a24062809d0a2a13ec27c85c1009e048401085a3015a18240858f13056a0ab406e83ff002637e42a680230052))) (q (ReplayFast.packedGroup 6 0xf4c87687a30bc2109405789f9045e229c121846700024d746c6847708ea143c1ef875c801b00241a4800b06da1f543d08189025d002e00180090b8e013c010800b001a2aa45508133017d003600483490016000c2e3804f000e20f471787a10f46281c6538c8d23921d148e685291222054c2f1945c8017000c066800906da171c027802101aa11cc1a5838f0f421e8c677810f155100260048003009e001c0198021001600346298c610266148c1cd8bdf13fe1704008875124d2003c60a401180060334062891b045e000403d904c801f0d7c001804f0066239469983670fbe036410686a50f964884454820a801b002c0198007001a5394626881b181e002421b948b167a2f64007865b172d003e04c8012801b002c00480030b8e013c0038033004226a46338c5f06f604ccacb83af00924b145ee87510eae0d7c8e6885b23fa4b346968cd7173615d4314801e8017002400185c7009e00cc005811918cd002e01980030012013c005810f0ea2003460a813106e62504009400d8066000c004804f000e002c087875108e6039c062948b17be00844ff80d503d61054001804f000e00cc009833d24ce2e741c187cb00320ccc352801480170464004c0030b8e013c0038033004229dc5408a7f103653945328a7b01aa032453c80990826291c3b88383108e49944f683390e5a4a0c0e8856e800f001c00180cd09dd001e0108033000e000c03a8a7f009e2a04a72800b14f5001e00486370042001c2fb82d50bc251ac3d191cd24f9002600183c100120072005c00300f2002631180078042000c0668e270056059c1e08397004619243178047002e0424a1b40058066000c17386b1041d00060098009000e0014000801b1dee3b3431186211de23bcc2278e8501de3bcc00185c70b9600cc18b800f199a3b040068e7f0022267415882b5055a076c0058da500d5004676092c300223acc03483d48003000407880270c4200a2013c003012a00cc2e380272656038c00480270aee000c04a85c700660c642058036804f009c004813e804f000c04a85c700660c64027802d051611d401385b90d1d009e27e8003012a023c07980930066171c45c807107d60cbca3e8026805b000c2e380090066025405683188057000c047809504c1003e18c8ecc8013001c00480011ded0036001815d02b622e46654007801a0024003904d001a00bc04086bf0036001402e8003258600ac00781db2542369404587210e3e48e493d8003028e128c1ec80330a96464a007c1fb001d00ae9618081058e0b7c0088031254200ac01681fb22563d4c69e803928fd004616f92c303be3694a3f80512256004467d81250a02041c01c82ab079a03d2006c02f000e0204002800d024200ec163904d258600d49508da5006300c4871403b801a001c82680e7028d00c602e8031000500e61158dcc800f001c017c0432291001e003802f223500c68ab92d2805f0024890400b91da546a003c003019a001c0f381db0256020400540078256020400392a1001a002e895899c800f000c002805d01161c7c93d800b000e00348d090e30d620b940fa800f80660c5a006c0cd0005002e255859d07b1001e93d87ab0b420032002d18300124622001c0032b1a0012001c0030012001425f800a800b000c004800107761614001800f0b7609bc23f8057018a00142f0806f0c461e1c0cc800100c2141a002c0330b0a000c00785bb04de034c01c848b08fe015c062848d000a00843dc8007005e03d49ae82370486002406c8507247a07ec0f895b90822002c2fe8013025601cc0a38145020a012c179851f0caa00c2017c0cf2ae1001e40881fd054100160018009006600bc00180d3007200043128007000a03bc14c9119044a3d42002c6250006003c069800500ae16142dd826f000203d423f931f0006034c01c807d1c7900be00180090b0a000c0698057005e04ec0a3800a805f000c0698625000a0f1c02b80210002161400785bb04de11fc01783650076064c01e80a7095a098c861403d81ea4c7c217804d06620cec67b403b8006034c31280050b0a00bc02b80210672000400785bb04de00e423f848d007603d498f807d1a72347408a848e805f000c0698625000a122c02b80210002161400785bb04de11fc246802f007603d498f833706520b0c0fd957c807703bc325402f8bfa1614001800f0b7609bc069803908fe015c06280d10326004ca9d828d0caa00bc349957d19760724194839f0256141c06c841100ee147c018c457013d00a60098025227e017c8a64025873a019c8a140158182031a000c0010006102c090805b000200f400091a2801b01140e24001881a002c000807f001a009400a4001801601fc00a83b7001a0fb401f8f5100ca0002012c00b076e01b496e803a802b002c03f802501ce0052012c00b00fe003401280f122ce3e9c031844908ca1f4493d8059094613041ed859d23010096005807f083a20440129166801b00340189170801b002c03f912101a201049a481db01e63d5c0069189076e088421382a7005243a42c0862a80ff01b40c54031806200948c44041a242002c036934903b615fc8a892dd258600fc8748f5703c2088443b800d81e23ed2000c0af076e0004206800b00760fb49a492c32232438485181e101e20102000c0af000603c400080950242) (q (ReplayFast.packedGroup 3 0x14a44b7945d031219540958109075604bc54740018002003c00685290012002c1b6802106960ed405f896f0f421e8c095865503124734084812f10f1003600780090016000c0278021069651ac3d1877314c6043c6004005800a008419c80090016000c027800f11de04bc5b3400580420ce400482d500a651aa000c009076a003407380d50006002400380cd0f464734a7785e1248218dc06f80e1023e0154077815107ba25cc00093bf002600143108024801b000c004800b009e0084006800f1546206c1da8a6d0f4242642ad400f995a0022006c009069238bc00680030b82002400380cd018a0db40278c8f076a) (ReplayFast.packedGroup 1 0x80050012008416a800f28d61e8c00591cd0006013c003802124ca2a540878c8e80170024010800105aa001c005946b0f424724007800506da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37348 : (runProg 6 (evenMask 217) (s37348,get4 s37348 0) p37348).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [16, 32] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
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
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h12 h15 h28 h44 h46 h62 h64 h72 h76 h80 h88 h103 h104 h106 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u79 := (R u15 Z724 15)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u56 := (R u120 Z2840 120)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u126 := (R u62 Z3158 62)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s37348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,(R Z7309 u28 28),(R u1 Z3 1)⟩,⟨(R Z1036 u88 88),(R Z4648 u103 103),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1848,Z5642,Z1848,Z1848⟩,⟨Z2802,(R Z6518 u28 28),Z2802,Z2802⟩⟩,⟨⟨Z141,Z4150,(R (R Z7511 u64 64) u88 88),Z141⟩,⟨(R (R Z1227 u8 8) u56 56),Z5147,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u106 Z2166 106),Z5787,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3037,(R Z6724 u44 44),Z3037,Z3037⟩⟩,⟨⟨(R u65 Z434 65),Z4366,(R (R Z7639 u28 28) u88 88),(R u65 Z434 65)⟩,⟨Z1443,Z5403,Z1443,Z1443⟩,⟨(R u109 Z2324 109),(R Z6074 u44 44),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3313 u126 126),Z6876,(R Z3313 u126 126),(R Z3313 u126 126)⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4511,(R Z7768 u64 64),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u93 Z1583 93),Z5521,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z6368,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,⟨Z3550,Z7090,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3820,(R Z7333 u88 88),(R u65 Z30 65)⟩,⟨Z1107,Z4727,Z1107,Z1107⟩,⟨Z1936,(R Z5672 u103 103),Z1936,Z1936⟩,⟨(R u120 (R u116 Z2871 116) 120),Z6564,(R u120 (R u116 Z2871 116) 120),(R u120 (R u116 Z2871 116) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4178,Z7537,(R u65 Z221 65)⟩,⟨(R Z1330 u28 28),Z5180,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u106 Z2188 106),(R Z5836 u103 103),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64),(R Z6795 u28 28),(R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3077 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z502,(R Z4390 u103 103),(R (R (R Z7666 u64 64) u88 88) u104 104),Z502⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5434,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u45 Z2394 45),(R Z6138 u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,Z6956,Z3352,Z3352⟩⟩,⟨⟨Z920,Z4533,(R (R Z7801 u44 44) u104 104),Z920⟩,⟨(R u80 Z1651 80),(R Z5543 u103 103),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u49 Z2591 49),(R Z6408 u28 28),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,(R Z7129 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,(R Z7355 u44 44),(R u65 Z63 65)⟩,⟨Z1149,Z5101,Z1149,Z1149⟩,⟨Z1975,(R Z5709 u103 103),Z1975,Z1975⟩,⟨(R u62 Z2964 62),(R (R Z6602 u44 44) u104 104),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨(R u72 Z276 72),(R Z4284 u103 103),(R (R Z7570 u88 88) u104 104),(R u72 Z276 72)⟩,⟨Z1357,Z5331,Z1357,Z1357⟩,⟨Z2225,(R Z5988 u28 28),Z2225,Z2225⟩,⟨Z3097,(R (R Z6821 u88 88) u104 104),Z3097,Z3097⟩⟩,⟨⟨Z558,Z4428,(R (R Z7698 u28 28) u44 44),Z558⟩,⟨(R u93 Z1499 93),Z5461,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2471 80),Z6214,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3437,Z6992,Z3437,Z3437⟩⟩,⟨⟨Z957,Z4568,Z957,Z957⟩,⟨(R u106 Z1749 106),Z5576,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u120 (R u116 Z2666 116) 120),(R Z6446 u64 64),(R u120 (R u116 Z2666 116) 120),(R u120 (R u116 Z2666 116) 120)⟩,⟨Z3651,Z7174,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3934,Z7491,(R u1 Z100 1)⟩,⟨Z1193,Z5124,Z1193,Z1193⟩,⟨(R Z2052 u8 8),Z5742,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3009,Z6680,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z318 15),Z4330,(R Z7604 u64 64),(R u15 Z318 15)⟩,⟨Z1393,Z5368,Z1393,Z1393⟩,⟨(R u106 Z2282 106),Z6030,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3242,Z6844,Z3242,Z3242⟩⟩,⟨⟨Z688,Z4470,(R Z7734 u44 44),Z688⟩,⟨(R u93 Z1532 93),(R Z5487 u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2512 113),Z6274,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,(R Z7052 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z990,Z4604,Z990,Z990⟩,⟨(R Z1812 u103 103),Z5608,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2734,(R Z6482 u88 88),Z2734,Z2734⟩,⟨Z3704,(R (R Z7240 u28 28) u104 104),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3765,(R Z7313 u44 44),(R u1 Z18 1)⟩,⟨(R u29 Z1051 29),Z4682,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1859,Z5653,Z1859,Z1859⟩,⟨(R Z2809 u56 56),(R (R Z6532 u28 28) u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u12 Z161 12),Z4156,(R (R Z7515 u28 28) u44 44),(R u12 Z161 12)⟩,⟨(R u93 Z1281 93),Z5152,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u106 Z2175 106),(R Z5795 u103 103),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3043,Z6743,Z3043,Z3043⟩⟩,⟨⟨Z455,Z4370,(R Z7643 u88 88),Z455⟩,⟨Z1450,Z5411,Z1450,Z1450⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6088,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3320,(R Z6909 u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4516,(R (R Z7775 u64 64) u104 104),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5526,Z1606,Z1606⟩,⟨(R u113 Z2553 113),Z6382,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3563,(R Z7094 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z35,Z3825,(R Z7339 u88 88),Z35⟩,⟨Z1119,Z5082,Z1119,Z1119⟩,⟨(R Z1945 u46 46),Z5679,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u49 Z2895 49),(R Z6572 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4188,(R Z7542 u104 104),(R u65 Z233 65)⟩,⟨Z1341,Z5191,Z1341,Z1341⟩,⟨Z2205,Z5867,Z2205,Z2205⟩,⟨Z3082,Z6801,Z3082,Z3082⟩⟩,⟨⟨(R Z506 u76 76),Z4399,(R (R (R Z7672 u44 44) u64 64) u88 88),(R Z506 u76 76)⟩,⟨(R u93 Z1487 93),Z5442,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 (R u15 Z2398 15) 45),Z6156,(R u45 (R u15 Z2398 15) 45),(R u45 (R u15 Z2398 15) 45)⟩,⟨Z3372,(R (R Z6971 u28 28) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z927,Z4541,(R (R Z7814 u64 64) u104 104),Z927⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5550,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6416,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z3618,(R Z7137 u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R Z7363 u44 44),(R u65 Z67 65)⟩,⟨Z1155,Z5105,Z1155,Z1155⟩,⟨Z1984,Z5716,Z1984,Z1984⟩,⟨(R u106 Z2982 106),(R Z6614 u104 104),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z286 72),Z4304,(R Z7578 u28 28),(R u72 Z286 72)⟩,⟨Z1375,Z5339,Z1375,Z1375⟩,⟨Z2238,Z5996,Z2238,Z2238⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6829 u28 28),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),(R Z4440 u103 103),(R (R (R Z7705 u28 28) u44 44) u104 104),(R (R Z563 u76 76) u79 79)⟩,⟨(R u29 Z1503 29),Z5467,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2482 u104 104),(R Z6232 u64 64),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3455,(R Z7000 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z967,Z4580,Z967,Z967⟩,⟨Z1761,Z5587,Z1761,Z1761⟩,⟨(R u120 (R u116 Z2672 116) 120),(R Z6454 u88 88),(R u120 (R u116 Z2672 116) 120),(R u120 (R u116 Z2672 116) 120)⟩,⟨Z3672,(R Z7207 u104 104),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4130,Z7496,(R u1 Z104 1)⟩,⟨(R Z1197 u88 88),Z5129,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5753 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨Z3017,(R Z6688 u64 64),Z3017,Z3017⟩⟩,⟨⟨(R u72 Z332 72),Z4336,(R (R Z7611 u64 64) u104 104),(R u72 Z332 72)⟩,⟨Z1400,Z5376,Z1400,Z1400⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),Z6046,(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,⟨Z3259,Z6851,Z3259,Z3259⟩⟩,⟨⟨(R u80 Z708 80),Z4477,(R (R Z7741 u44 44) u104 104),(R u80 Z708 80)⟩,⟨(R u29 Z1554 29),Z5500,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2516 113),Z6288,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3501,Z7058,Z3501,Z3501⟩⟩,⟨⟨(R (R Z1011 u28 28) u52 52),Z4618,(R (R Z1011 u28 28) u52 52),(R (R Z1011 u28 28) u52 52)⟩,⟨(R Z1817 u103 103),Z5616,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u62 Z2752 62),(R (R Z6490 u64 64) u88 88),(R u62 Z2752 62),(R u62 Z2752 62)⟩,⟨Z3719,Z7248,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3773,(R Z7320 u88 88),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),Z4692,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1871,Z5658,Z1871,Z1871⟩,⟨(R u120 Z2818 120),(R Z6540 u104 104),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u72 Z179 72),Z4165,Z7522,(R u72 Z179 72)⟩,⟨(R u93 Z1293 93),Z5160,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u106 Z2179 106),Z5808,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3047,Z6766,Z3047,Z3047⟩⟩,⟨⟨Z465,Z4377,(R (R Z7651 u64 64) u88 88),Z465⟩,⟨(R Z1460 u76 76),Z5421,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z6118,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨Z3327,(R Z6931 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4521 u103 103),(R (R Z7781 u44 44) u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5532,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z6392,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3574,(R (R Z7107 u28 28) u88 88),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3848,(R Z7343 u28 28),(R u1 Z39 1)⟩,⟨Z1140,Z5090,Z1140,Z1140⟩,⟨Z1960,(R Z5686 u103 103),Z1960,Z1960⟩,⟨(R u113 Z2934 113),Z6584,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z255,Z4262,(R Z7547 u44 44),Z255⟩,⟨Z1347,Z5317,Z1347,Z1347⟩,⟨(R Z2213 u44 44),Z5966,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u116 Z3087 116),Z6808,(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4403,(R (R Z7686 u64 64) u88 88),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u93 Z1491 93),Z5448,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2433 u79 79) u103 103),(R Z6186 u88 88),(R (R Z2433 u79 79) u103 103),(R (R Z2433 u79 79) u103 103)⟩,⟨Z3380,(R (R Z6975 u44 44) u88 88),Z3380,Z3380⟩⟩,⟨⟨Z932,Z4551,(R Z7848 u64 64),Z932⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5556,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2615 113),(R Z6424 u44 44),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3633,(R Z7147 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,(R (R Z7376 u64 64) u104 104),(R u65 Z71 65)⟩,⟨Z1167,Z5110,Z1167,Z1167⟩,⟨Z1998,Z5722,Z1998,Z1998⟩,⟨(R u106 Z2992 106),(R Z6634 u44 44),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z290,Z4317,Z7588,Z290⟩,⟨(R Z1382 u28 28),Z5346,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u106 Z2269 106),(R Z6004 u44 44),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z6834 u28 28),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4449,(R (R (R Z7711 u28 28) u64 64) u104 104),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5473 u103 103),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2497 49),(R Z6250 u28 28),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3462,(R Z7008 u64 64),Z3462,Z3462⟩⟩,⟨⟨Z979,(R Z4589 u103 103),Z979,Z979⟩,⟨Z1783,Z5597,Z1783,Z1783⟩,⟨(R u49 Z2693 49),(R (R Z6462 u88 88) u104 104),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3689,(R Z7226 u64 64),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4137,(R Z7502 u88 88),(R u65 Z118 65)⟩,⟨Z1202,Z5135,Z1202,Z1202⟩,⟨(R Z2107 u42 42),(R Z5763 u103 103),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3028,(R Z6706 u64 64),Z3028,Z3028⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4346,(R Z7629 u64 64),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1407,Z5384,Z1407,Z1407⟩,⟨(R u109 Z2316 109),(R Z6056 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u120 Z3295 120),(R Z6858 u104 104),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4490,(R (R Z7747 u64 64) u104 104),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u29 Z1564 29),Z5510,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2521 113),Z6352,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3521,(R Z7067 u64 64),Z3521,Z3521⟩⟩,⟨⟨(R u116 Z1019 116),(R Z4626 u103 103),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1825,Z5622,Z1825,Z1825⟩,⟨(R u120 Z2764 120),(R Z6498 u28 28),(R u120 Z2764 120),(R u120 Z2764 120)⟩,⟨Z3733,(R Z7264 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,Z7328,(R u65 Z26 65)⟩,⟨Z1095,Z4706,Z1095,Z1095⟩,⟨(R u109 Z1906 109),(R Z5664 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2831,Z6552,Z2831,Z2831⟩⟩,⟨⟨Z194,Z4169,(R Z7531 u104 104),Z194⟩,⟨Z1317,(R Z5167 u103 103),Z1317,Z1317⟩,⟨(R u106 Z2184 106),(R Z5825 u103 103),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z3051,Z6770,Z3051,Z3051⟩⟩,⟨⟨Z476,Z4382,(R (R Z7659 u64 64) u88 88),Z476⟩,⟨(R Z1465 u76 76),Z5426,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2384 45),Z6130,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3335,Z6949,Z3335,Z3335⟩⟩,⟨⟨Z904,Z4529,(R Z7795 u64 64),Z904⟩,⟨Z1639,Z5537,Z1639,Z1639⟩,⟨(R u49 Z2587 49),(R Z6400 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3593,(R Z7119 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3858,(R Z7351 u28 28),(R u1 Z43 1)⟩,⟨(R Z1145 u88 88),(R Z5094 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1971 u104 104),Z5699,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u62 Z2947 62),Z6592,(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R Z268 u8 8),Z4274,(R Z7563 u64 64),(R Z268 u8 8)⟩,⟨Z1353,Z5322,Z1353,Z1353⟩,⟨Z2220,Z5980,Z2220,Z2220⟩,⟨(R u116 Z3093 116),Z6815,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u15 Z524 15),Z4419,(R (R Z7690 u28 28) u44 44),(R u15 Z524 15)⟩,⟨(R u93 Z1495 93),Z5455,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z6198,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3390,(R Z6982 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z941,(R Z4558 u103 103),Z941,Z941⟩,⟨(R Z1734 u42 42),(R Z5563 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 (R u116 Z2660 116) 120),Z6436,(R u120 (R u116 Z2660 116) 120),(R u120 (R u116 Z2660 116) 120)⟩,⟨Z3642,(R Z7154 u44 44),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3883,(R Z7394 u64 64),(R u1 Z90 1)⟩,⟨Z1174,Z5116,Z1174,Z1174⟩,⟨Z2031,(R Z5729 u103 103),Z2031,Z2031⟩,⟨Z3004,(R (R Z6652 u44 44) u64 64),Z3004,Z3004⟩⟩,⟨⟨Z300,Z4324,Z7595,Z300⟩,⟨Z1388,Z5357,Z1388,Z1388⟩,⟨Z2274,Z6016,Z2274,Z2274⟩,⟨(R (R Z3232 u61 61) u64 64),Z6839,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4458,(R (R Z7729 u28 28) u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1527 93),Z5480,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2508 113),Z6258,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,(R Z7017 u44 44),Z3467,Z3467⟩⟩,⟨⟨Z985,Z4600,Z985,Z985⟩,⟨Z1789,Z5602,Z1789,Z1789⟩,⟨(R u113 Z2719 113),(R Z6474 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3697,(R Z7235 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R Z7507 u88 88),(R u65 Z128 65)⟩,⟨(R Z1223 u56 56),(R Z5140 u103 103),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z2121 109),Z5776,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3032,(R Z6719 u88 88),Z3032,Z3032⟩⟩,⟨⟨(R u1 Z408 1),Z4351,(R (R Z7634 u28 28) u88 88),(R u1 Z408 1)⟩,⟨Z1411,(R Z5391 u103 103),Z1411,Z1411⟩,⟨(R u109 Z2320 109),Z6064,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u120 Z3299 120),(R Z6864 u44 44),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4496,(R (R Z7753 u44 44) u64 64),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1568 29),Z5515,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2529 49),(R Z6360 u28 28),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3542,Z7085,Z3542,Z3542⟩⟩,⟨⟨Z1029,(R Z4632 u103 103),Z1029,Z1029⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5629 u103 103),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2779,(R (R Z6506 u28 28) u44 44),Z2779,Z2779⟩,⟨Z3756,(R (R Z7277 u44 44) u64 64),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7310,(R u1 Z4 1)⟩,⟨Z1042,Z4675,Z1042,Z1042⟩,⟨(R u116 Z1852 116),Z5644,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2804,(R Z6520 u28 28),Z2804,Z2804⟩⟩,⟨⟨(R u12 Z149 12),Z4151,(R Z7512 u28 28),(R u12 Z149 12)⟩,⟨Z1254,Z5148,Z1254,Z1254⟩,⟨(R u106 Z2170 106),(R Z5790 u103 103),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3038,Z6726,Z3038,Z3038⟩⟩,⟨⟨(R u65 Z440 65),Z4367,(R (R Z7640 u28 28) u88 88),(R u65 Z440 65)⟩,⟨Z1444,Z5405,Z1444,Z1444⟩,⟨(R u109 Z2325 109),Z6082,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3317,(R Z6877 u64 64),Z3317,Z3317⟩⟩,⟨⟨Z830,Z4513,(R (R Z7769 u44 44) u104 104),Z830⟩,⟨(R u93 Z1590 93),Z5522,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u116 (R u113 Z2550 113) 116),(R Z6370 u104 104),(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,⟨Z3559,Z7091,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R Z7334 u88 88),(R u65 Z31 65)⟩,⟨Z1108,Z5074,Z1108,Z1108⟩,⟨Z1937,Z5674,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2877 116) 120),(R Z6566 u64 64),(R u120 (R u116 Z2877 116) 120),(R u120 (R u116 Z2877 116) 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4180,(R Z7538 u64 64),(R u65 Z226 65)⟩,⟨(R Z1333 u28 28),Z5182,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64),Z6797,(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3078 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4392 u103 103),(R (R Z7668 u44 44) u88 88),(R u106 Z503 106)⟩,⟨(R u93 Z1484 93),(R Z5435 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z6142 u44 44),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3353,(R Z6958 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z922,Z4534,(R (R (R Z7802 u44 44) u64 64) u104 104),Z922⟩,⟨(R Z1654 u88 88),Z5545,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u116 (R u113 Z2602 113) 116),Z6410,(R u116 (R u113 Z2602 113) 116),(R u116 (R u113 Z2602 113) 116)⟩,⟨Z3615,(R Z7130 u44 44),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,Z7357,(R u65 Z64 65)⟩,⟨Z1151,Z5102,Z1151,Z1151⟩,⟨(R Z1976 u104 104),Z5711,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2970 u42 42),(R (R Z6604 u44 44) u104 104),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨(R u72 Z277 72),Z4294,(R (R Z7571 u44 44) u88 88),(R u72 Z277 72)⟩,⟨Z1358,(R Z5332 u103 103),Z1358,Z1358⟩,⟨Z2235,Z5990,Z2235,Z2235⟩,⟨(R u116 Z3098 116),(R (R Z6822 u44 44) u88 88),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4432,(R Z7701 u28 28),(R (R Z559 u76 76) u79 79)⟩,⟨Z1500,Z5463,Z1500,Z1500⟩,⟨(R u80 Z2474 80),Z6218,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3451,(R Z6993 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z959,Z4569,Z959,Z959⟩,⟨(R u106 Z1753 106),Z5578,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u120 (R u116 Z2667 116) 120),(R Z6448 u64 64),(R u120 (R u116 Z2667 116) 120),(R u120 (R u116 Z2667 116) 120)⟩,⟨Z3653,(R Z7176 u88 88),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3938,Z7492,(R u1 Z101 1)⟩,⟨Z1194,Z5126,Z1194,Z1194⟩,⟨(R (R Z2053 u8 8) u56 56),Z5744,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨Z3011,Z6682,Z3011,Z3011⟩⟩,⟨⟨(R u15 Z320 15),Z4332,(R (R Z7605 u44 44) u104 104),(R u15 Z320 15)⟩,⟨Z1394,Z5372,Z1394,Z1394⟩,⟨Z2285,Z6034,Z2285,Z2285⟩,⟨Z3243,(R Z6847 u64 64),Z3243,Z3243⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4472,Z7736,(R (R Z692 u13 13) u16 16)⟩,⟨(R u93 Z1534 93),Z5494,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2513 113),Z6278,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3496,Z7054,Z3496,Z3496⟩⟩,⟨⟨Z992,Z4609,Z992,Z992⟩,⟨(R Z1813 u103 103),Z5611,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u62 Z2742 62),(R Z6484 u88 88),(R u62 Z2742 62),(R u62 Z2742 62)⟩,⟨Z3706,(R (R Z7241 u28 28) u44 44),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3767,Z7315,(R u65 Z19 65)⟩,⟨Z1065,Z4683,Z1065,Z1065⟩,⟨(R u116 Z1860 116),Z5654,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2810 u56 56),Z6534,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z164 u8 8),(R Z4158 u103 103),(R Z7517 u28 28),(R Z164 u8 8)⟩,⟨(R u93 Z1286 93),Z5156,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u106 Z2176 106),Z5802,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z3044,Z6751,Z3044,Z3044⟩⟩,⟨⟨Z459,Z4372,(R (R Z7644 u88 88) u104 104),Z459⟩,⟨Z1452,Z5418,Z1452,Z1452⟩,⟨(R u109 Z2357 109),Z6096,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3321,Z6918,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4518,(R Z7777 u44 44),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5527,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R u113 Z2554 113),Z6384,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,(R Z7099 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R Z7340 u88 88),(R u1 Z36 1)⟩,⟨Z1127,Z5083,Z1127,Z1127⟩,⟨(R Z1946 u46 46),(R Z5681 u103 103),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u49 Z2901 49),(R Z6574 u44 44),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4254,(R Z7543 u104 104),(R u65 Z239 65)⟩,⟨Z1344,Z5313,Z1344,Z1344⟩,⟨Z2209,Z5954,Z2209,Z2209⟩,⟨(R u116 Z3083 116),Z6803,(R u116 Z3083 116),(R u116 Z3083 116)⟩⟩,⟨⟨Z512,Z4400,(R Z7680 u88 88),Z512⟩,⟨(R u93 Z1488 93),Z5443,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2409 109),(R Z6168 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3373,(R Z6972 u88 88),Z3373,Z3373⟩⟩,⟨⟨Z929,Z4542,(R Z7823 u44 44),Z929⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5551 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6418 u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3619,(R Z7138 u44 44),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7369 u64 64),(R u65 Z68 65)⟩,⟨Z1158,Z5106,Z1158,Z1158⟩,⟨Z1987,(R Z5717 u103 103),Z1987,Z1987⟩,⟨(R u106 Z2986 106),(R Z6618 u104 104),(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R u72 Z287 72),Z4310,(R (R Z7580 u28 28) u104 104),(R u72 Z287 72)⟩,⟨Z1376,Z5342,Z1376,Z1376⟩,⟨Z2239,(R Z5998 u104 104),Z2239,Z2239⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6830 u28 28),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z564 u79 79),Z4445,(R (R Z7707 u28 28) u104 104),(R Z564 u79 79)⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5468,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2490 49),Z6238,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,(R Z7001 u104 104),Z3456,Z3456⟩⟩,⟨⟨Z968,Z4586,Z968,Z968⟩,⟨Z1765,Z5589,Z1765,Z1765⟩,⟨(R u120 (R u116 Z2673 116) 120),(R Z6456 u88 88),(R u120 (R u116 Z2673 116) 120),(R u120 (R u116 Z2673 116) 120)⟩,⟨Z3675,(R Z7214 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4133,Z7498,(R u65 Z115 65)⟩,⟨(R Z1198 u88 88),(R Z5130 u103 103),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2083,Z5758,Z2083,Z2083⟩,⟨Z3018,Z6690,Z3018,Z3018⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4338 u103 103),(R Z7613 u44 44),(R (R Z352 u79 79) u103 103)⟩,⟨Z1401,Z5377,Z1401,Z1401⟩,⟨(R u109 Z2313 109),Z6048,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3260,Z6852,Z3260,Z3260⟩⟩,⟨⟨(R u80 Z709 80),Z4480,(R Z7743 u104 104),(R u80 Z709 80)⟩,⟨(R u29 Z1555 29),Z5502,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2517 113),(R Z6290 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,Z7059,Z3505,Z3505⟩⟩,⟨⟨(R (R Z1015 u28 28) u52 52),Z4619,(R (R Z1015 u28 28) u52 52),(R (R Z1015 u28 28) u52 52)⟩,⟨Z1818,(R Z5617 u103 103),Z1818,Z1818⟩,⟨(R u62 Z2754 62),(R (R Z6492 u64 64) u88 88),(R u62 Z2754 62),(R u62 Z2754 62)⟩,⟨Z3721,(R Z7249 u104 104),Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3774,(R Z7321 u28 28),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),Z4698,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u45 Z1873 45),Z5660,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u120 Z2820 120),(R Z6542 u44 44),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u72 Z180 72),Z4166,(R Z7523 u104 104),(R u72 Z180 72)⟩,⟨(R u93 Z1299 93),Z5162,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u106 Z2180 106),Z5810,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3048,(R Z6767 u88 88),Z3048,Z3048⟩⟩,⟨⟨(R u12 Z470 12),Z4378,(R (R Z7652 u88 88) u104 104),(R u12 Z470 12)⟩,⟨(R Z1462 u76 76),Z5422,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u109 Z2364 109),(R Z6122 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3328,Z6946,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4522 u103 103),Z7789,(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5533,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2558 113),Z6394,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,(R (R Z7110 u88 88) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3852,(R Z7344 u28 28),(R u1 Z40 1)⟩,⟨(R Z1142 u88 88),Z5091,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1967,Z5693,Z1967,Z1967⟩,⟨(R u113 Z2939 113),Z6586,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z256,Z4266,(R Z7548 u44 44),Z256⟩,⟨Z1348,Z5318,Z1348,Z1348⟩,⟨(R Z2214 u44 44),Z5974,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3088,(R Z6810 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4404,(R (R Z7687 u64 64) u88 88),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u93 Z1492 93),Z5449,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R Z6190 u28 28),Z2435,Z2435⟩,⟨Z3382,(R Z6977 u88 88),Z3382,Z3382⟩⟩,⟨⟨Z933,Z4552,Z7849,Z933⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5558,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2616 113),Z6430,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3635,(R Z7148 u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z87,Z3880,(R (R Z7382 u44 44) u64 64),Z87⟩,⟨Z1169,Z5112,Z1169,Z1169⟩,⟨Z1999,Z5724,Z1999,Z1999⟩,⟨(R Z2994 u126 126),(R Z6636 u44 44),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩,⟨⟨Z291,Z4318,(R Z7589 u104 104),Z291⟩,⟨(R Z1383 u28 28),Z5347,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u106 Z2270 106),Z6010,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z6836 u28 28),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4450,(R (R (R Z7717 u28 28) u44 44) u64 64),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u29 Z1508 29),Z5475,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2505 49),(R Z6252 u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3463,(R (R Z7009 u44 44) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z980,(R Z4590 u103 103),Z980,Z980⟩,⟨Z1786,Z5598,Z1786,Z1786⟩,⟨(R u113 Z2708 113),(R (R Z6464 u88 88) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3690,(R (R Z7227 u28 28) u88 88),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4138,(R Z7503 u88 88),(R u65 Z125 65)⟩,⟨Z1203,Z5137,Z1203,Z1203⟩,⟨(R u109 (R u106 Z2110 106) 109),(R Z5765 u103 103),(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z3029,(R Z6708 u64 64),Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z4347,Z7630,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1408,Z5385,Z1408,Z1408⟩,⟨(R u109 Z2317 109),(R Z6058 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3296,(R Z6859 u104 104),Z3296,Z3296⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4491,(R Z7749 u44 44),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5511,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2522,(R Z6354 u88 88),Z2522,Z2522⟩,⟨Z3531,Z7082,Z3531,Z3531⟩⟩,⟨⟨Z1023,(R Z4627 u103 103),Z1023,Z1023⟩,⟨Z1831,Z5624,Z1831,Z1831⟩,⟨(R u120 Z2772 120),(R Z6500 u28 28),(R u120 Z2772 120),(R u120 Z2772 120)⟩,⟨Z3735,(R (R Z7265 u44 44) u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3816,Z7330,(R u65 Z27 65)⟩,⟨Z1096,Z4707,Z1096,Z1096⟩,⟨(R Z1920 u103 103),Z5666,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z2839 u103 103),Z6554,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u1 Z195 1),Z4170,(R Z7532 u44 44),(R u1 Z195 1)⟩,⟨Z1327,(R Z5169 u103 103),Z1327,Z1327⟩,⟨(R u106 Z2185 106),(R Z5827 u103 103),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨Z3052,(R Z6771 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z491,Z4384,(R (R (R Z7660 u44 44) u88 88) u104 104),Z491⟩,⟨(R u29 Z1468 29),Z5430,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2385 45),Z6132,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3337,Z6950,Z3337,Z3337⟩⟩,⟨⟨Z906,Z4530,(R (R Z7798 u44 44) u104 104),Z906⟩,⟨(R u80 Z1642 80),Z5539,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2588 49),(R Z6402 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3595,(R (R Z7120 u28 28) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3859,(R (R Z7352 u28 28) u64 64),(R u1 Z44 1)⟩,⟨Z1146,Z5096,Z1146,Z1146⟩,⟨(R Z1972 u104 104),Z5701,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u62 Z2953 62),Z6596,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨(R Z270 u8 8),Z4276,Z7564,(R Z270 u8 8)⟩,⟨Z1354,Z5328,Z1354,Z1354⟩,⟨Z2222,(R Z5982 u88 88),Z2222,Z2222⟩,⟨Z3094,(R Z6817 u64 64),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z525 15),Z4422,(R Z7692 u28 28),(R u15 Z525 15)⟩,⟨(R u93 Z1496 93),(R Z5456 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6200,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3432,(R Z6983 u28 28),Z3432,Z3432⟩⟩,⟨⟨Z943,(R Z4560 u103 103),Z943,Z943⟩,⟨Z1735,(R Z5565 u103 103),Z1735,Z1735⟩,⟨(R u120 (R u116 Z2661 116) 120),Z6440,(R u120 (R u116 Z2661 116) 120),(R u120 (R u116 Z2661 116) 120)⟩,⟨Z3644,(R (R Z7157 u44 44) u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3885,(R Z7397 u64 64),(R u1 Z91 1)⟩,⟨Z1186,(R Z5119 u103 103),Z1186,Z1186⟩,⟨Z2032,(R Z5731 u103 103),Z2032,Z2032⟩,⟨Z3005,Z6674,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z314 15),Z4326,(R Z7596 u64 64),(R u15 Z314 15)⟩,⟨Z1390,Z5358,Z1390,Z1390⟩,⟨Z2276,Z6022,Z2276,Z2276⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6840 u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4466,(R Z7730 u28 28),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1528 93),(R Z5482 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2509 113),Z6260,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,(R (R Z7021 u44 44) u64 64),Z3488,Z3488⟩⟩,⟨⟨Z986,Z4601,Z986,Z986⟩,⟨Z1791,Z5603,Z1791,Z1791⟩,⟨(R u113 Z2720 113),(R Z6476 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3699,(R (R Z7237 u64 64) u88 88),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4146,(R Z7508 u88 88),(R u65 Z129 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5142,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z2122 109),Z5778,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3033,(R Z6720 u28 28),Z3033,Z3033⟩⟩,⟨⟨(R u1 Z415 1),Z4352,(R (R (R Z7635 u28 28) u88 88) u104 104),(R u1 Z415 1)⟩,⟨Z1412,(R Z5392 u103 103),Z1412,Z1412⟩,⟨(R u109 Z2321 109),Z6066,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u120 Z3307 120),(R Z6865 u44 44),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z4502,Z7761,(R u80 (R u72 Z817 72) 80)⟩,⟨(R u29 (R u15 Z1569 15) 29),Z5516,(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u49 Z2530 49),Z6362,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3545,Z7086,Z3545,Z3545⟩⟩,⟨⟨(R u116 Z1030 116),(R Z4638 u103 103),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z5631 u103 103),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2785 u126 126),(R (R Z6508 u28 28) u44 44),(R Z2785 u126 126),(R Z2785 u126 126)⟩,⟨Z3758,Z7285,Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7311,(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),Z4676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u116 Z1854 116),Z5646,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2805,(R Z6524 u28 28),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z150 12),Z4152,(R Z7513 u28 28),(R u12 Z150 12)⟩,⟨(R u29 Z1255 29),(R Z5149 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u106 Z2171 106),(R Z5791 u103 103),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3041,(R Z6740 u104 104),Z3041,Z3041⟩⟩,⟨⟨(R u65 Z446 65),Z4368,(R (R Z7641 u28 28) u88 88),(R u65 Z446 65)⟩,⟨Z1446,Z5407,Z1446,Z1446⟩,⟨(R u109 Z2326 109),Z6084,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3318,Z6887,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4514,(R Z7771 u104 104),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),Z5523,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z6372 u104 104),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,⟨Z3560,Z7092,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R (R Z7335 u88 88) u104 104),(R u65 Z32 65)⟩,⟨Z1111,Z5076,Z1111,Z1111⟩,⟨Z1940,Z5675,Z1940,Z1940⟩,⟨(R u120 (R (R Z2890 u88 88) u104 104) 120),(R Z6568 u64 64),(R u120 (R (R Z2890 u88 88) u104 104) 120),(R u120 (R (R Z2890 u88 88) u104 104) 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4186,(R (R Z7539 u44 44) u104 104),(R u65 Z227 65)⟩,⟨Z1335,Z5184,Z1335,Z1335⟩,⟨Z2203,Z5856,Z2203,Z2203⟩,⟨Z3079,(R Z6798 u104 104),Z3079,Z3079⟩⟩,⟨⟨(R u106 Z504 106),Z4397,(R (R Z7669 u44 44) u88 88),(R u106 Z504 106)⟩,⟨(R u93 Z1485 93),Z5437,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2396 45),Z6150,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3357,(R Z6959 u88 88),Z3357,Z3357⟩⟩,⟨⟨Z923,Z4535,(R Z7810 u104 104),Z923⟩,⟨Z1659,Z5546,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6412,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z3616,Z7132,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R Z7361 u64 64),(R u65 Z65 65)⟩,⟨Z1152,Z5103,Z1152,Z1152⟩,⟨Z1982,Z5712,Z1982,Z1982⟩,⟨(R u106 Z2975 106),(R Z6610 u104 104),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R u72 Z284 72),Z4296,(R Z7575 u88 88),(R u72 Z284 72)⟩,⟨Z1359,Z5334,Z1359,Z1359⟩,⟨Z2236,Z5992,Z2236,Z2236⟩,⟨Z3101,(R Z6826 u88 88),Z3101,Z3101⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4434,(R Z7703 u28 28),(R (R Z560 u76 76) u79 79)⟩,⟨(R u29 Z1501 29),Z5464,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2477 80),Z6220,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3452,(R Z6994 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z960,Z4572,Z960,Z960⟩,⟨(R u106 Z1755 106),Z5580,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u116 Z2669 116),(R (R Z6450 u28 28) u88 88),(R u116 Z2669 116),(R u116 Z2669 116)⟩,⟨Z3656,(R Z7203 u88 88),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3963,(R Z7493 u104 104),(R u1 Z102 1)⟩,⟨(R Z1195 u88 88),Z5127,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z2054 u8 8) u56 56),Z5746,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨Z3012,Z6684,Z3012,Z3012⟩⟩,⟨⟨(R Z323 u8 8),Z4333,(R Z7607 u104 104),(R Z323 u8 8)⟩,⟨Z1395,Z5373,Z1395,Z1395⟩,⟨(R Z2293 u76 76),Z6036,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z3244,(R Z6848 u104 104),Z3244,Z3244⟩⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),Z4474,Z7737,(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R Z1552 u126 126),Z5496,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2514 113),Z6280,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3498,Z7055,Z3498,Z3498⟩⟩,⟨⟨Z995,Z4611,Z995,Z995⟩,⟨(R Z1814 u103 103),Z5612,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u62 Z2743 62),(R Z6486 u88 88),(R u62 Z2743 62),(R u62 Z2743 62)⟩,⟨Z3716,(R Z7245 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,Z7318,(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z4690,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u116 Z1864 116),(R Z5655 u103 103),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 Z2815 120),Z6536,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u72 Z173 72),(R Z4159 u103 103),(R Z7519 u28 28),(R u72 Z173 72)⟩,⟨(R u93 Z1287 93),(R Z5157 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u106 Z2177 106),Z5804,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3045,(R Z6753 u28 28),Z3045,Z3045⟩⟩,⟨⟨(R u12 Z460 12),Z4373,(R (R Z7645 u44 44) u88 88),(R u12 Z460 12)⟩,⟨Z1454,Z5419,Z1454,Z1454⟩,⟨(R u109 Z2359 109),(R Z6100 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3323,(R Z6920 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4519,(R Z7778 u44 44),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5529,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u113 Z2555 113),Z6386,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,(R Z7100 u44 44),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3842,(R Z7341 u88 88),(R u1 Z37 1)⟩,⟨Z1128,Z5087,Z1128,Z1128⟩,⟨Z1956,(R Z5682 u103 103),Z1956,Z1956⟩,⟨(R u49 Z2907 49),(R Z6576 u44 44),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z244,Z4258,(R Z7544 u104 104),Z244⟩,⟨Z1345,Z5314,Z1345,Z1345⟩,⟨(R Z2210 u44 44),Z5956,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3085,(R Z6805 u64 64),Z3085,Z3085⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z4401,(R (R Z7684 u64 64) u88 88),(R u15 (R u12 Z513 12) 15)⟩,⟨(R u93 Z1489 93),Z5445,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2411 109),Z6178,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3375,(R Z6973 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z930,Z4544,(R Z7825 u44 44),Z930⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5553,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6420 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3620,(R Z7144 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3876,(R (R Z7370 u44 44) u104 104),(R u65 Z69 65)⟩,⟨Z1160,(R Z5107 u103 103),Z1160,Z1160⟩,⟨Z1993,Z5719,Z1993,Z1993⟩,⟨Z2987,(R (R Z6626 u64 64) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u72 Z288 72),Z4314,(R Z7583 u28 28),(R u72 Z288 72)⟩,⟨Z1380,Z5343,Z1380,Z1380⟩,⟨Z2240,(R Z6000 u104 104),Z2240,Z2240⟩,⟨(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R Z6831 u28 28) u104 104),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3179 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4446,(R (R Z7708 u28 28) u104 104),(R u12 Z567 12)⟩,⟨(R u29 Z1505 29),Z5470,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2491 49),Z6242,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3458,(R Z7002 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z970,Z4587,Z970,Z970⟩,⟨Z1770,(R Z5590 u103 103),Z1770,Z1770⟩,⟨(R u116 Z2678 116),(R Z6458 u88 88),(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3680,(R Z7216 u28 28),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R Z7500 u64 64),(R u65 Z116 65)⟩,⟨(R Z1199 u88 88),Z5132,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2095 45),Z5760,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3023,Z6696,Z3023,Z3023⟩⟩,⟨⟨(R u72 Z380 72),(R Z4340 u103 103),(R Z7614 u44 44),(R u72 Z380 72)⟩,⟨Z1404,Z5379,Z1404,Z1404⟩,⟨(R u109 Z2314 109),Z6050,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3261,(R Z6855 u64 64),Z3261,Z3261⟩⟩,⟨⟨(R u80 Z712 80),(R Z4481 u103 103),(R Z7744 u104 104),(R u80 Z712 80)⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5507,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2518 113),(R Z6292 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,(R Z7060 u104 104),Z3506,Z3506⟩⟩,⟨⟨Z1017,Z4620,Z1017,Z1017⟩,⟨Z1819,Z5619,Z1819,Z1819⟩,⟨(R Z2757 u56 56),(R Z6494 u28 28),(R Z2757 u56 56),(R Z2757 u56 56)⟩,⟨Z3722,(R Z7250 u44 44),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3810,Z7322,(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z4699,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1894,Z5662,Z1894,Z1894⟩,⟨(R u120 Z2822 120),(R Z6544 u44 44),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u72 Z186 72),Z4167,(R Z7524 u44 44),(R u72 Z186 72)⟩,⟨Z1304,Z5164,Z1304,Z1304⟩,⟨(R u106 Z2182 106),Z5815,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3049,(R Z6768 u28 28),Z3049,Z3049⟩⟩,⟨⟨(R u12 Z471 12),Z4379,(R (R Z7653 u44 44) u88 88),(R u12 Z471 12)⟩,⟨(R Z1463 u76 76),(R Z5423 u103 103),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨Z2382,(R Z6126 u28 28),Z2382,Z2382⟩,⟨Z3331,(R Z6947 u88 88),Z3331,Z3331⟩⟩,⟨⟨Z883,(R Z4523 u103 103),(R Z7790 u64 64),Z883⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z5534 u103 103),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2575,Z6396,Z2575,Z2575⟩,⟨Z3589,(R (R Z7111 u44 44) u88 88),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R (R Z7345 u28 28) u104 104),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),Z5092,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1968,Z5695,Z1968,Z1968⟩,⟨Z2942,Z6588,Z2942,Z2942⟩⟩,⟨⟨Z265,Z4270,(R Z7550 u44 44),Z265⟩,⟨Z1349,(R Z5319 u103 103),Z1349,Z1349⟩,⟨Z2217,Z5976,Z2217,Z2217⟩,⟨(R u116 Z3089 116),(R Z6811 u44 44),(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨(R u12 Z521 12),Z4410,(R Z7688 u28 28),(R u12 Z521 12)⟩,⟨(R u93 Z1493 93),Z5453,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R Z6192 u28 28),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3384,(R Z6979 u88 88),Z3384,Z3384⟩⟩,⟨⟨Z934,Z4553,(R Z7852 u64 64),Z934⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5560 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3639,(R (R Z7151 u64 64) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7390,Z88⟩,⟨Z1170,Z5114,Z1170,Z1170⟩,⟨Z2001,(R Z5726 u103 103),Z2001,Z2001⟩,⟨Z2999,(R Z6638 u44 44),Z2999,Z2999⟩⟩,⟨⟨Z293,Z4320,(R Z7590 u44 44),Z293⟩,⟨(R Z1384 u28 28),Z5351,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u106 Z2271 106),Z6012,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u62 (R (R Z3183 u46 46) u61 61) 62),(R Z6837 u28 28),(R u62 (R (R Z3183 u46 46) u61 61) 62),(R u62 (R (R Z3183 u46 46) u61 61) 62)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4451,(R Z7724 u28 28),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5476,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2506 113),Z6254,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,(R Z7011 u104 104),Z3464,Z3464⟩⟩,⟨⟨Z981,(R Z4592 u103 103),Z981,Z981⟩,⟨Z1787,Z5599,Z1787,Z1787⟩,⟨(R u113 Z2713 113),(R (R Z6466 u44 44) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3691,(R Z7228 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R (R Z7504 u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z1206,Z5138,Z1206,Z1206⟩,⟨(R u109 (R u106 Z2115 106) 109),(R Z5767 u103 103),(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z3030,(R Z6712 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4348,(R Z7631 u64 64),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1409,Z5387,Z1409,Z1409⟩,⟨(R u109 Z2318 109),(R Z6060 u28 28),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3297,(R Z6860 u104 104),Z3297,Z3297⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4494,(R Z7750 u44 44),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R u29 Z1566 29),Z5512,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2527 49),(R Z6356 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3536,(R Z7083 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u116 Z1024 116),(R Z4628 u103 103),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5626 u103 103),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u120 Z2773 120),(R (R Z6502 u28 28) u104 104),(R u120 Z2773 120),(R u120 Z2773 120)⟩,⟨Z3738,(R Z7267 u104 104),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3817,(R Z7331 u64 64),(R u65 Z28 65)⟩,⟨Z1105,Z4708,Z1105,Z1105⟩,⟨Z1924,Z5667,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2867 116) 120),Z6556,(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩⟩,⟨⟨(R u1 Z201 1),Z4171,Z7534,(R u1 Z201 1)⟩,⟨(R Z1328 u28 28),(R Z5171 u103 103),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u106 Z2186 106),(R Z5829 u103 103),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R (R Z3074 u28 28) u52 52) u64 64),(R Z6778 u64 64),(R (R (R Z3074 u28 28) u52 52) u64 64),(R (R (R Z3074 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u106 Z492 106),Z4386,(R (R Z7662 u88 88) u104 104),(R u106 Z492 106)⟩,⟨(R u29 Z1473 29),Z5431,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u15 Z2386 15) 45),Z6134,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3339,(R Z6951 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z907,Z4531,(R (R Z7799 u44 44) u104 104),Z907⟩,⟨(R u80 Z1644 80),Z5541,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u49 Z2589 49),(R Z6404 u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3596,(R Z7124 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,Z7353,(R u1 Z45 1)⟩,⟨(R Z1147 u88 88),Z5097,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z1973 u104 104),Z5706,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u62 Z2957 62),(R Z6598 u64 64),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R Z273 u8 8),Z4278,(R Z7565 u64 64),(R Z273 u8 8)⟩,⟨Z1355,Z5329,Z1355,Z1355⟩,⟨Z2223,(R Z5984 u88 88),Z2223,Z2223⟩,⟨(R u116 Z3095 116),(R (R Z6818 u28 28) u88 88),(R u116 Z3095 116),(R u116 Z3095 116)⟩⟩,⟨⟨(R u15 Z531 15),Z4426,(R (R Z7696 u28 28) u64 64),(R u15 Z531 15)⟩,⟨(R u93 Z1497 93),Z5458,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R Z6202 u104 104),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3433,(R (R Z6984 u28 28) u104 104),Z3433,Z3433⟩⟩,⟨⟨Z944,Z4565,Z944,Z944⟩,⟨(R Z1736 u42 42),Z5572,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 Z2663 116),Z6442,(R u116 Z2663 116),(R u116 Z2663 116)⟩,⟨Z3645,Z7165,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3886,(R Z7489 u88 88),(R u1 Z92 1)⟩,⟨Z1187,Z5121,Z1187,Z1187⟩,⟨Z2035,Z5738,Z2035,Z2035⟩,⟨Z3006,Z6676,Z3006,Z3006⟩⟩,⟨⟨(R u15 Z315 15),Z4327,(R Z7597 u104 104),(R u15 Z315 15)⟩,⟨Z1391,Z5364,Z1391,Z1391⟩,⟨(R u106 Z2279 106),(R Z6026 u64 64),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z6841 u44 44),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4467,(R (R Z7731 u28 28) u64 64),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1529 93),(R Z5483 u103 103),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2510 113),(R Z6262 u104 104),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,Z7029,Z3489,Z3489⟩⟩,⟨⟨Z988,Z4602,Z988,Z988⟩,⟨Z1800,Z5605,Z1800,Z1800⟩,⟨(R u113 Z2726 113),(R Z6478 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3701,(R Z7238 u28 28),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4147,(R Z7509 u88 88),(R u65 Z130 65)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5143,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 Z2128 109),Z5780,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3034,Z6721,Z3034,Z3034⟩⟩,⟨⟨(R u1 Z420 1),Z4358,(R (R (R Z7636 u28 28) u44 44) u88 88),(R u1 Z420 1)⟩,⟨Z1440,(R Z5394 u103 103),Z1440,Z1440⟩,⟨(R u109 Z2322 109),Z6068,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u120 Z3308 120),(R (R Z6868 u44 44) u64 64),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z4509,(R Z7762 u64 64),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1580 93),Z5518,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2531 49),Z6364,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3546,(R Z7087 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u116 Z1031 116),(R Z4640 u103 103),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1846,Z5638,Z1846,Z1846⟩,⟨Z2787,(R Z6514 u28 28),Z2787,Z2787⟩,⟨Z3759,Z7307,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3764,(R Z7312 u104 104),(R u1 Z11 1)⟩,⟨(R u29 Z1050 29),Z4681,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u116 Z1858 116),Z5651,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2807,(R (R Z6530 u28 28) u64 64),Z2807,Z2807⟩⟩,⟨⟨(R u12 Z156 12),Z4154,(R (R Z7514 u28 28) u104 104),(R u12 Z156 12)⟩,⟨Z1278,Z5151,Z1278,Z1278⟩,⟨(R u106 Z2173 106),(R Z5793 u103 103),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3042,(R Z6741 u44 44),Z3042,Z3042⟩⟩,⟨⟨(R u65 Z447 65),Z4369,(R (R (R Z7642 u28 28) u64 64) u88 88),(R u65 Z447 65)⟩,⟨Z1448,Z5409,Z1448,Z1448⟩,⟨(R u109 Z2328 109),Z6086,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(R Z6893 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4515,(R Z7772 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5524 u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 (R u113 Z2552 113) 116),(R Z6376 u44 44),(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,⟨Z3561,Z7093,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3824,(R (R Z7336 u44 44) u88 88),(R u65 Z34 65)⟩,⟨Z1114,Z5079,Z1114,Z1114⟩,⟨Z1943,Z5677,Z1943,Z1943⟩,⟨Z2893,(R Z6570 u104 104),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z232 65),Z4187,(R Z7541 u104 104),(R u65 Z232 65)⟩,⟨Z1336,Z5186,Z1336,Z1336⟩,⟨Z2204,Z5861,Z2204,Z2204⟩,⟨(R u116 Z3080 116),(R Z6799 u44 44),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨(R u106 Z505 106),Z4398,(R (R Z7671 u44 44) u88 88),(R u106 Z505 106)⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z6154,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3359,(R Z6963 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z926,Z4536,(R (R Z7811 u64 64) u104 104),Z926⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5548,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6414,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z3617,(R Z7136 u64 64),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R Z7362 u104 104),(R u65 Z66 65)⟩,⟨Z1154,Z5104,Z1154,Z1154⟩,⟨Z1983,Z5714,Z1983,Z1983⟩,⟨Z2976,(R Z6612 u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z285 72),Z4302,(R (R Z7577 u64 64) u88 88),(R u72 Z285 72)⟩,⟨Z1360,Z5335,Z1360,Z1360⟩,⟨Z2237,Z5994,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6828 u64 64) u88 88),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4436,(R (R Z7704 u28 28) u64 64),(R (R Z561 u76 76) u79 79)⟩,⟨(R u29 Z1502 29),(R Z5465 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2480 80),(R Z6230 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3454,Z6996,Z3454,Z3454⟩⟩,⟨⟨Z962,Z4578,Z962,Z962⟩,⟨(R u106 Z1756 106),Z5585,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u120 (R u116 Z2671 116) 120),(R (R Z6452 u28 28) u88 88),(R u120 (R u116 Z2671 116) 120),(R u120 (R u116 Z2671 116) 120)⟩,⟨Z3668,(R Z7204 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4126,(R Z7494 u44 44),(R u1 Z103 1)⟩,⟨(R Z1196 u88 88),Z5128,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z2055 u8 8) u56 56),Z5751,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨Z3016,(R Z6686 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u72 Z329 72),Z4334,(R Z7608 u104 104),(R u72 Z329 72)⟩,⟨Z1396,(R Z5374 u103 103),Z1396,Z1396⟩,⟨(R u45 Z2302 45),Z6038,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3258,(R Z6849 u44 44),Z3258,Z3258⟩⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),Z4476,(R Z7740 u64 64),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨Z1553,Z5498,Z1553,Z1553⟩,⟨(R u113 Z2515 113),Z6286,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3500,(R Z7056 u88 88),Z3500,Z3500⟩⟩,⟨⟨Z1001,Z4612,Z1001,Z1001⟩,⟨Z1815,Z5614,Z1815,Z1815⟩,⟨(R u62 Z2751 62),(R Z6488 u88 88),(R u62 Z2751 62),(R u62 Z2751 62)⟩,⟨Z3718,(R (R Z7247 u28 28) u64 64),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3771,(R Z7319 u64 64),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),Z4691,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1866 u104 104),Z5657,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u120 Z2817 120),(R Z6538 u104 104),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u72 Z174 72),(R Z4160 u103 103),(R (R Z7521 u28 28) u64 64),(R u72 Z174 72)⟩,⟨(R u93 Z1292 93),Z5159,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u106 Z2178 106),Z5806,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨Z3046,Z6765,Z3046,Z3046⟩⟩,⟨⟨(R u12 Z462 12),Z4374,(R Z7647 u88 88),(R u12 Z462 12)⟩,⟨Z1457,Z5420,Z1457,Z1457⟩,⟨(R u109 (R u106 Z2360 106) 109),Z6114,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3325,(R Z6921 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4520,(R Z7779 u44 44),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5531,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2556 113),Z6388,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,(R Z7106 u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3847,(R (R Z7342 u64 64) u88 88),(R u1 Z38 1)⟩,⟨Z1139,Z5089,Z1139,Z1139⟩,⟨Z1957,(R Z5684 u103 103),Z1957,Z1957⟩,⟨(R u113 Z2921 113),Z6582,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z247,Z4260,(R (R Z7545 u64 64) u104 104),Z247⟩,⟨Z1346,Z5316,Z1346,Z1346⟩,⟨(R Z2211 u44 44),Z5958,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u116 Z3086 116),(R Z6807 u28 28),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z4402,(R Z7685 u88 88),(R u15 (R u12 Z517 12) 15)⟩,⟨(R u93 Z1490 93),(R Z5446 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),Z6182,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3378,(R (R Z6974 u88 88) u104 104),Z3378,Z3378⟩⟩,⟨⟨Z931,Z4550,Z7844,Z931⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5554,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6422 u44 44),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3632,(R (R Z7145 u44 44) u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7372 u104 104),(R u65 Z70 65)⟩,⟨Z1164,Z5109,Z1164,Z1164⟩,⟨Z1996,Z5720,Z1996,Z1996⟩,⟨(R u106 Z2988 106),(R (R Z6628 u64 64) u104 104),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z289 72),Z4316,(R (R Z7587 u28 28) u64 64),(R u72 Z289 72)⟩,⟨(R Z1381 u28 28),(R Z5344 u103 103),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2241,(R Z6002 u44 44),Z2241,Z2241⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z6832 u28 28) u44 44),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z4447,(R (R Z7710 u28 28) u104 104),(R (R (R u12 Z586 12) u16 16) u28 28)⟩,⟨(R u29 Z1506 29),Z5472,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2495 49),(R Z6246 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,Z7004,Z3460,Z3460⟩⟩,⟨⟨Z971,Z4588,Z971,Z971⟩,⟨Z1782,Z5593,Z1782,Z1782⟩,⟨(R u49 Z2682 49),(R Z6460 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3684,Z7217,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4136,(R (R Z7501 u28 28) u88 88),(R u65 Z117 65)⟩,⟨Z1200,Z5133,Z1200,Z1200⟩,⟨(R u45 Z2096 45),(R Z5762 u103 103),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3026,(R Z6700 u64 64),Z3026,Z3026⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4345,Z7625,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1406,Z5381,Z1406,Z1406⟩,⟨(R u109 Z2315 109),(R Z6054 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3263,(R (R Z6856 u44 44) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z722,(R Z4484 u103 103),(R Z7746 u104 104),Z722⟩,⟨(R u29 Z1557 29),Z5509,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2519 113),Z6350,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3512,Z7064,Z3512,Z3512⟩⟩,⟨⟨Z1018,(R Z4625 u103 103),Z1018,Z1018⟩,⟨Z1822,Z5620,Z1822,Z1822⟩,⟨(R u120 Z2763 120),(R Z6496 u28 28),(R u120 Z2763 120),(R u120 Z2763 120)⟩,⟨Z3724,(R Z7258 u44 44),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R Z7325 u44 44),(R u65 Z25 65)⟩,⟨Z1091,Z4700,Z1091,Z1091⟩,⟨(R u109 Z1905 109),Z5663,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2828,Z6550,Z2828,Z2828⟩⟩,⟨⟨(R Z191 u76 76),Z4168,Z7526,(R Z191 u76 76)⟩,⟨Z1307,(R Z5166 u103 103),Z1307,Z1307⟩,⟨(R u106 Z2183 106),(R Z5823 u103 103),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3050,Z6769,Z3050,Z3050⟩⟩,⟨⟨(R u12 Z473 12),Z4380,(R Z7655 u88 88),(R u12 Z473 12)⟩,⟨(R Z1464 u76 76),Z5425,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u45 Z2383 45),(R Z6128 u28 28),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R Z6948 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z894,(R Z4524 u103 103),(R Z7793 u64 64),Z894⟩,⟨(R u80 Z1638 80),Z5536,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u49 Z2586 49),(R Z6398 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3591,(R (R Z7117 u64 64) u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3855,(R (R Z7346 u28 28) u44 44),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),Z5093,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1969,Z5697,Z1969,Z1969⟩,⟨Z2946,Z6590,Z2946,Z2946⟩⟩,⟨⟨Z267,Z4271,Z7559,Z267⟩,⟨Z1350,Z5321,Z1350,Z1350⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨(R u116 Z3092 116),Z6813,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨(R u12 Z522 12),Z4418,(R (R Z7689 u28 28) u104 104),(R u12 Z522 12)⟩,⟨(R u93 Z1494 93),Z5454,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z6194,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3385,(R (R Z6981 u64 64) u88 88),Z3385,Z3385⟩⟩,⟨⟨Z936,Z4556,Z936,Z936⟩,⟨Z1712,(R Z5561 u103 103),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2659 116) 120),Z6434,(R u120 (R u116 Z2659 116) 120),(R u120 (R u116 Z2659 116) 120)⟩,⟨Z3641,(R Z7153 u44 44),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R Z7391 u64 64),(R u1 Z89 1)⟩,⟨Z1172,Z5115,Z1172,Z1172⟩,⟨Z2003,(R Z5727 u103 103),Z2003,Z2003⟩,⟨Z3000,(R Z6640 u44 44),Z3000,Z3000⟩⟩,⟨⟨Z298,Z4322,Z7592,Z298⟩,⟨(R Z1385 u28 28),Z5353,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2273,Z6014,Z2273,Z2273⟩,⟨Z3211,(R (R Z6838 u28 28) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4452,(R Z7725 u28 28),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5478,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2507 113),Z6256,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,(R (R Z7015 u64 64) u104 104),Z3465,Z3465⟩⟩,⟨⟨Z984,Z4599,Z984,Z984⟩,⟨Z1788,(R Z5600 u103 103),Z1788,Z1788⟩,⟨(R u113 Z2714 113),(R (R Z6468 u44 44) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3696,(R Z7229 u88 88),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4142,(R (R Z7505 u44 44) u88 88),(R u65 Z127 65)⟩,⟨Z1212,Z5139,Z1212,Z1212⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5774,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨Z3031,Z6717,Z3031,Z3031⟩⟩,⟨⟨Z406,Z4350,(R (R Z7633 u28 28) u88 88),Z406⟩,⟨Z1410,Z5389,Z1410,Z1410⟩,⟨(R u109 Z2319 109),Z6062,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u120 Z3298 120),(R (R Z6862 u64 64) u104 104),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4495,(R Z7751 u44 44),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5513 u103 103),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u49 Z2528 49),(R Z6358 u28 28),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3540,(R Z7084 u28 28),Z3540,Z3540⟩⟩,⟨⟨(R u116 Z1025 116),(R Z4631 u103 103),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1840 u44 44),(R Z5627 u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u120 Z2776 120),(R (R Z6504 u28 28) u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩,⟨Z3741,(R (R Z7271 u64 64) u104 104),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3818,(R (R Z7332 u28 28) u88 88),(R u65 Z29 65)⟩,⟨Z1106,Z4726,Z1106,Z1106⟩,⟨Z1934,Z5671,Z1934,Z1934⟩,⟨(R u120 Z2868 120),Z6562,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u1 Z207 1),Z4172,Z7535,(R u1 Z207 1)⟩,⟨(R Z1329 u28 28),Z5178,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u106 Z2187 106),(R Z5831 u103 103),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R (R Z3075 u28 28) u44 44) u64 64),(R Z6794 u88 88),(R (R (R Z3075 u28 28) u44 44) u64 64),(R (R (R Z3075 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u106 Z495 106),Z4388,(R (R Z7663 u88 88) u104 104),(R u106 Z495 106)⟩,⟨(R u29 Z1477 29),Z5432,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2393 45),Z6136,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3351,(R Z6952 u44 44),Z3351,Z3351⟩⟩,⟨⟨Z908,Z4532,(R (R Z7800 u44 44) u104 104),Z908⟩,⟨(R u80 Z1648 80),Z5542,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2590 49),(R Z6406 u28 28),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3613,Z7128,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7354 u104 104),(R u65 Z62 65)⟩,⟨Z1148,Z5099,Z1148,Z1148⟩,⟨(R Z1974 u104 104),Z5708,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u62 Z2959 62),(R Z6600 u64 64),(R u62 Z2959 62),(R u62 Z2959 62)⟩⟩,⟨⟨(R u72 Z275 72),Z4280,(R (R Z7567 u28 28) u88 88),(R u72 Z275 72)⟩,⟨Z1356,Z5330,Z1356,Z1356⟩,⟨Z2224,(R Z5986 u28 28),Z2224,Z2224⟩,⟨(R u116 Z3096 116),(R Z6820 u88 88),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z554,Z4427,(R (R Z7697 u28 28) u104 104),Z554⟩,⟨(R u93 Z1498 93),Z5459,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u80 Z2468 80),(R Z6206 u44 44),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3434,(R Z6987 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z946,Z4567,Z946,Z946⟩,⟨(R Z1737 u42 42),Z5574,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u120 (R u116 Z2665 116) 120),Z6444,(R u120 (R u116 Z2665 116) 120),(R u120 (R u116 Z2665 116) 120)⟩,⟨Z3649,(R Z7169 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3927,(R Z7490 u28 28),(R u1 Z99 1)⟩,⟨Z1190,Z5122,Z1190,Z1190⟩,⟨Z2041,Z5740,Z2041,Z2041⟩,⟨Z3007,Z6678,Z3007,Z3007⟩⟩,⟨⟨(R u15 Z317 15),Z4328,(R Z7598 u44 44),(R u15 Z317 15)⟩,⟨Z1392,(R Z5365 u103 103),Z1392,Z1392⟩,⟨(R u106 Z2280 106),(R Z6028 u64 64),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3237 u61 61),Z6843,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z671,Z4468,(R Z7733 u104 104),Z671⟩,⟨(R u93 Z1531 93),(R Z5485 u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2511 113),(R Z6268 u44 44),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,(R Z7042 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z989,Z4603,Z989,Z989⟩,⟨Z1801,Z5607,Z1801,Z1801⟩,⟨Z2731,(R Z6480 u88 88),Z2731,Z2731⟩,⟨Z3703,(R Z7239 u28 28),Z3703,Z3703⟩⟩⟩,⟨⟨⟨Z139,Z4148,(R Z7510 u88 88),Z139⟩,⟨(R (R Z1226 u8 8) u56 56),Z5145,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u106 Z2164 106),Z5782,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3035,(R Z6723 u104 104),Z3035,Z3035⟩⟩,⟨⟨(R u1 Z421 1),Z4360,(R (R Z7638 u28 28) u88 88),(R u1 Z421 1)⟩,⟨Z1441,(R Z5396 u103 103),Z1441,Z1441⟩,⟨(R u109 Z2323 109),(R Z6070 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u120 Z3310 120),Z6874,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4510,(R Z7767 u64 64),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1581 93),Z5520,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2532 49),Z6366,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3547,(R Z7088 u44 44),Z3547,Z3547⟩⟩,⟨⟨(R u116 Z1035 116),(R Z4647 u103 103),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u116 Z1847 116),Z5640,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2801,(R Z6516 u28 28),Z2801,Z2801⟩,⟨Z3760,(R Z7308 u88 88),Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37348 ok37348)
