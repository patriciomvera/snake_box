import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s15392 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 107761266884616) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 614467) (lf 7986667575) (lf 92364077334544)) (node (node (lf 11543879812) (lf 129756331606096) (lf 11543879812) (lf 11543879812)) (lf 130855844003982) (lf 3309861) (lf 783720896249823260)) (node (lf 125906229469349) (lf 6510321693) (lf 3441021) (lf 1080956277062467624)) (node (lf 16174669997) (lf 1941613) (lf 94564442988588) (lf 1080959575597514798))) (node (node (node (lf 2483200005) (lf 7969930265536739541004) (lf 2483200005) (lf 2483200005)) (lf 57729259987013) (lf 2072701) (lf 819750793317302288)) (node (lf 12013707411) (lf 1761491) (lf 3408183) (lf 1135002771930857500)) (node (lf 8486322021408760414342) (lf 1925349) (lf 107214463729680) (lf 9297942734051098345516)) (node (lf 1482805) (lf 1135039063399415980) (lf 100060658950198) (lf 1080962874132398132))) (node (node (node (lf 11208302727) (lf 114360350015526) (lf 11208302727) (lf 11208302727)) (lf 128107668971721) (lf 17114775790) (lf 1135007169977434128)) (node (lf 12282159239) (lf 103367511432038939215151126) (lf 3457357) (lf 131948912148508)) (node (lf 7181033515) (lf 15638241477) (lf 107214061027356) (lf 9371846803936382615596)) (node (lf 65424633159703) (lf 1974385) (lf 131954482479180) (lf 9298239977124063477814))) (node (node (node (lf 109962438189188) (lf 1998964) (lf 109962438189188) (lf 109962438189188)) (lf 44535388872717) (lf 3457291) (lf 138546787385360)) (node (lf 1228942) (lf 794713) (lf 3162467) (lf 783718700582027304)) (node (lf 15906218149) (lf 7584161895) (lf 139646432993308) (lf 810743595539005486)) (node (lf 417835) (lf 16577880243) (lf 1144046259834699888) (lf 9298239994716249522262)))) (node (node (node (node (lf 1597573) (lf 7969930263337716285448) (lf 1597573) (lf 1597573)) (lf 1663171) (lf 135805995245751) (lf 1144006672784883728)) (node (lf 1171591) (lf 53331750395977) (lf 3457321) (lf 94563100622876)) (node (lf 8412526040113757855906) (lf 2072797) (lf 3359103) (lf 9298122875837170237480)) (node (lf 16174653609) (lf 62129722662989) (lf 1144021519279570988) (lf 9372080992216517935150))) (node (node (node (lf 10000343173) (lf 129751768203276) (lf 10000343173) (lf 10000343173)) (lf 48933166964745) (lf 1711436585126035516) (lf 1080959575597105168)) (node (lf 1946329093) (lf 14832836757) (lf 3473723) (lf 98962489376796)) (node (lf 57727112241189) (lf 1990891) (lf 117660831105040) (lf 810742497369554988)) (node (lf 11363716799950764785684) (lf 62129856929839) (lf 1144021519950659638) (lf 9372080995515052818484))) (node (node (node (lf 13356032135) (lf 1359910) (lf 13356032135) (lf 13356032135)) (lf 8560262142083443769540) (lf 3162371) (lf 1135017065582231568)) (node (lf 1543675913) (lf 118211661586583) (lf 3490135) (lf 1080981565829988380)) (node (lf 11745452171) (lf 16443547813) (lf 107214597963804) (lf 1135001672419475500)) (node (lf 11437512784544503480342) (lf 1657386792662171728) (lf 139651063988300) (lf 1135017065582428232))) (node (node (node (lf 1155085) (lf 108864805060676) (lf 1155085) (lf 1155085)) (lf 100344237589254090412032012) (lf 3490065) (lf 1144052852273938448)) (node (lf 1368227) (lf 761939) (lf 3408241) (lf 9371756729744811786280)) (node (lf 61026049810471) (lf 7047028777) (lf 107213658619944) (lf 9297969756748374245422)) (node (lf 4094074925) (lf 8389566517) (lf 94560953008144) (lf 1144046255204073568)))) (node (node (node (node (lf 1204363) (lf 90169349013516) (lf 1204363) (lf 1204363)) (lf 11953940561512599404548) (lf 135805189939383) (lf 900814488306286608)) (node (lf 44531361898505) (lf 53331750395921) (lf 3506477) (lf 1135001672419213340)) (node (lf 30239724199943) (lf 12986944728738600517712) (lf 3473791) (lf 1144006672785342504)) (node (lf 1466419) (lf 68726792233005) (lf 1135014320159031342) (lf 963869282075770932))) (node (node (node (lf 11074117765) (lf 1212436) (lf 11074117765) (lf 11074117765)) (lf 48933166948361) (lf 16980476124) (lf 963869282075574288)) (node (lf 98966046916740) (lf 990910679371776148) (lf 3547567) (lf 100060658843676)) (node (lf 1333122667058085896) (lf 7852630117) (lf 131948912074768) (lf 819749695282135084)) (node (lf 134702322573461) (lf 16175194347) (lf 109964249792584) (lf 1080963973643862070))) (node (node (node (lf 2751602697) (lf 127557308317776) (lf 2751602697) (lf 2751602697)) (lf 8560262142083443769480) (lf 3293443) (lf 131948912148496)) (node (lf 153937533648904) (lf 1108004270018969750) (lf 3318163) (lf 138546787385372)) (node (lf 11068316684945203691532) (lf 7449927719) (lf 117653516083228) (lf 9298122878036193493036)) (node (lf 135252212596886) (lf 16175194349) (lf 1144031966183538774) (lf 131948912312396))) (node (node (node (lf 42333143965709) (lf 8707836088069808390212) (lf 42333143965709) (lf 42333143965709)) (lf 14027415751) (lf 3424537) (lf 819747494782369820)) (node (lf 29140078370853) (lf 1558297154291384394) (lf 3375481) (lf 9297978760649094119464)) (node (lf 11142328850567594852366) (lf 1080992019110232232) (lf 1135014319756378152) (lf 900815589428756526)) (node (lf 8389107757) (lf 139104664461493) (lf 109955994845200) (lf 76974940848136)))) (node (node (node (node (lf 1089541) (lf 130851279847436) (lf 1089541) (lf 1089541)) (lf 14430052551) (lf 7986913385) (lf 1080958476085461008)) (node (lf 1225023080250851336) (lf 62127843385361) (lf 3375413) (lf 95662612267036)) (node (lf 100617059360903) (lf 1585320401457315920) (lf 4496523280) (lf 783720898263105580)) (node (lf 12282405043) (lf 139104396091565) (lf 98962489499700) (lf 1144013269854945332))) (node (node (node (lf 1543626759) (lf 114360215797796) (lf 1543626759) (lf 1543626759)) (lf 99135754527527676485861384) (lf 1720444884563640382) (lf 1144013269854748688)) (node (lf 5838659591) (lf 1098999269854576788) (lf 3162439) (lf 1144014369366392860)) (node (lf 1400875) (lf 7852564517) (lf 139646432993296) (lf 9297978762848117375020)) (node (lf 1098977826827436180) (lf 17114718443) (lf 117660831105100) (lf 9371909859828724056118))) (node (node (node (lf 92368171745412) (lf 1900648) (lf 92368171745412) (lf 92368171745412)) (lf 1925323) (lf 3449251) (lf 1080981565829988368)) (node (lf 1279072875734867988) (lf 6510288983) (lf 3473761) (lf 1144052852273938460)) (node (lf 11611234469) (lf 16577847527) (lf 131954482479132) (lf 1144008871808598060)) (node (lf 499763) (lf 16175145169) (lf 138551552344160) (lf 1144046255204073548))) (node (node (node (lf 9463480452) (lf 114362497499206) (lf 9463480452) (lf 9463480452)) (lf 13624729743) (lf 3473693) (lf 92365419511836)) (node (lf 88255274378863047984037892) (lf 14765670602) (lf 3187075) (lf 9298059825442386935848)) (node (lf 131403384938639) (lf 15906726059) (lf 94563100811308) (lf 1135002771931103278)) (node (lf 8523341871) (lf 2023543) (lf 131948911755280) (lf 1114120))))) (node (node (node (node (node (lf 1106053) (lf 7674737322161552801800) (lf 1106053) (lf 1106053)) (lf 680003) (lf 69826975031351) (lf 92365419511824)) (node (node (lf 1171471) (lf 129756868477016) (lf 1171471) (lf 1171471)) (lf 130855843971214) (lf 3326245) (lf 810742494416699420)) (node (lf 99517413499013) (lf 8389369933) (lf 3473789) (lf 1134999473396219944)) (node (lf 1433769) (lf 68727060930667) (lf 107213927219244) (lf 1135002771931267118))) (node (node (node (lf 4630683653) (lf 114358605185036) (lf 4630683653) (lf 4630683653)) (lf 40136939708425) (lf 1711436585663037532) (lf 95662612267024)) (node (lf 1220629) (lf 16443449555) (lf 3424567) (lf 1144009971319816220)) (node (lf 8486322024707295297670) (lf 1876163) (lf 109964249595920) (lf 9371729710346070769708)) (node (lf 64324987297813) (lf 1135037413930598572) (lf 963877534855512118) (lf 1135006070466150452))) (node (node (node (lf 13355786375) (lf 127554489745446) (lf 13355786375) (lf 13355786375)) (lf 119311039013001) (lf 2089206) (lf 109956263641104)) (node (lf 14429642887) (lf 103367511432038939215052822) (lf 3490125) (lf 138546787221532)) (node (lf 11745468587) (lf 15638241445) (lf 98960543219740) (lf 963864884029259820)) (node (lf 11437512784544503578662) (lf 62129856946281) (lf 138546787221571) (lf 9372080996614564446262))) (node (node (node (lf 9814001136676590682123) (lf 2015350) (lf 9814001136676590682123) (lf 9814001136676590682123)) (lf 59928820162573) (lf 3211535) (lf 139646433230864)) (node (lf 303139) (lf 729161) (lf 3309923) (lf 810740297004122152)) (node (lf 15906218125) (lf 7584161893) (lf 139651063988252) (lf 7896017207143898185774)) (node (lf 1414164371881738282) (lf 2007157) (lf 1144052852273938499) (lf 9372026971011221946454)))) (node (node (node (node (lf 1138823) (lf 8560226073697495678984) (lf 1138823) (lf 1138823)) (lf 1728707) (lf 140204310323415) (lf 783720896249823248)) (node (lf 1433743) (lf 62127843418185) (lf 3375405) (lf 963864884028997660)) (node (lf 1368103) (lf 6510338135) (lf 3383707) (lf 9371909852132142661672)) (node (lf 1974445) (lf 68727060930637) (lf 878300895061114926) (lf 819754093328646196))) (node (node (node (lf 11074084997) (lf 1163278) (lf 11074084997) (lf 11074084997)) (lf 57729259986953) (lf 14020088509751603462204) (lf 1135002771930857488)) (node (lf 3557007381) (lf 16443449493) (lf 3506491) (lf 1080962874132037660)) (node (lf 57727112241161) (lf 1925315) (lf 10939531280) (lf 8855247897879028072492)) (node (lf 93091568025196665124454420) (lf 69826572574823) (lf 109956263641155) (lf 900819987475267638))) (node (node (node (lf 1122313) (lf 7969885243834116915238) (lf 1122313) (lf 1122313)) (lf 7969930299079227113608) (lf 3187075) (lf 1144024264971190288)) (node (lf 5972877321) (lf 135804116066455) (lf 3359067) (lf 1135024762163740700)) (node (lf 8633859947400709554314) (lf 15369543845) (lf 109955995164700) (lf 1144008871808434220)) (node (lf 135801968320663) (lf 1657386792662138960) (lf 117654187327555) (lf 1080981565829988428))) (node (node (node (lf 15944059559947) (lf 7969930296323065118788) (lf 15944059559947) (lf 15944059559947)) (lf 100344827885064449117683724) (lf 3522833) (lf 774711497837576220)) (node (lf 1400995) (lf 761931) (lf 3457393) (lf 819747496258879528)) (node (lf 61026049777679) (lf 132506789159081) (lf 92365419511843) (lf 819750794793762862)) (node (lf 4094074909) (lf 16980549875) (lf 95660598853648) (lf 1144052852273938528)))) (node (node (node (node (lf 1597579) (lf 91268860657676) (lf 1597579) (lf 1597579)) (lf 15369576645) (lf 1144050111280365750) (lf 94563100622864)) (node (lf 1224988445433233416) (lf 62127843418129) (lf 3359023) (lf 1144008871808172060)) (node (lf 56628540203047) (lf 12986944728738600517712) (lf 3506559) (lf 9298239969427482083368)) (node (lf 3691421747) (lf 139104396091627) (lf 98961147322420) (lf 98962489573428))) (node (node (node (lf 11074183301) (lf 135249997512726) (lf 11074183301) (lf 11074183301)) (lf 48933703852041) (lf 139104597410012) (lf 98962489376784)) (node (lf 1237015) (lf 1098999269854691476) (lf 3178821) (lf 100062001020956)) (node (lf 1333122667058069512) (lf 7315693637) (lf 131954482479120) (lf 7896026213243641315372)) (node (lf 99517749035156) (lf 16175194343) (lf 1080973874818842696) (lf 1135007169977614390))) (node (node (node (lf 4899086345) (lf 1704016) (lf 4899086345) (lf 4899086345)) (lf 1663051) (lf 3326211) (lf 138546787221520)) (node (lf 153937533632520) (lf 1108003719927611542) (lf 3375457) (lf 139646433230876)) (node (lf 11068532857727317475340) (lf 6912794663) (lf 6442999836) (lf 9371909854331165917228)) (node (lf 135252212498582) (lf 16175194345) (lf 138546787385379) (lf 138546787385420))) (node (node (node (lf 42334217707533) (lf 127556503011396) (lf 42334217707533) (lf 42334217707533)) (lf 16040730823) (lf 3375389) (lf 900812289282998300)) (node (lf 29140078338053) (lf 1810643) (lf 3408249) (lf 9371765736944066543656)) (node (lf 11142328850567594819598) (lf 1080992018976014504) (lf 878297596391964716) (lf 963865983540887598)) (node (lf 8389107741) (lf 16980549813) (lf 5100503056) (lf 90169080578056)))) (node (node (node (node (lf 1409392645) (lf 1146892) (lf 1409392645) (lf 1409392645)) (lf 15503909063) (lf 206716105818200) (lf 1135001672419213328)) (node (lf 1225023080250834952) (lf 62128917192721) (lf 3391797) (lf 963865983540641820)) (node (lf 6715398561535624495238) (lf 1585320401323098192) (lf 13086457872) (lf 7895990184446622285868)) (node (lf 12148170899) (lf 139104127590573) (lf 107214464090164) (lf 963869282746941492))) (node (node (node (lf 4765048839) (lf 127554355527716) (lf 4765048839) (lf 4765048839)) (lf 128107132035269) (lf 1720444884563509310) (lf 100060658843664)) (node (lf 5838921751) (lf 1761367) (lf 3293511) (lf 109957605818396)) (node (lf 3154485291) (lf 6778560549) (lf 139651063988240) (lf 9371765739143089799212)) (node (lf 134152566636692) (lf 17114718439) (lf 6443073603) (lf 1080963973644025910))) (node (node (node (lf 109960357789828) (lf 1933420) (lf 109960357789828) (lf 109960357789828)) (lf 1663115) (lf 3482023) (lf 1135024762163740688)) (node (lf 1279072875734867980) (lf 729175) (lf 3490145) (lf 7895981175048344272936)) (node (lf 15906218155) (lf 16040911015) (lf 138546787147804) (lf 9298239971626505338924)) (node (lf 499755) (lf 7986913395) (lf 139646433230915) (lf 1144052852273938508))) (node (node (node (lf 94567463469188) (lf 118760544075846) (lf 94567463469188) (lf 94567463469188)) (lf 16040648847) (lf 3490077) (lf 1080956277062172700)) (node (lf 88255274414891845003001860) (lf 1810525) (lf 3375485) (lf 9371846801737359360040)) (node (lf 1071952929991475342) (lf 16040943819) (lf 107213927055404) (lf 1144009971320061998)) (node (lf 1597507) (lf 7986896983) (lf 138546786828304) (lf 7305793433487435923464))))) (node (node (node (node (node (lf 1138821) (lf 8560181037701221892104) (lf 1138821) (lf 1138821)) (lf 1614019) (lf 140204310421719) (lf 1080956277062172688)) (node (lf 1215997189164187654) (lf 130855441318030) (lf 3309863) (lf 819749693805658140)) (node (lf 125906229502117) (lf 6241755165) (lf 3506557) (lf 1144006672785178664)) (node (lf 1974447) (lf 59930564993069) (lf 1080971124496269356) (lf 1144009971320225838))) (node (node (node (lf 4630814725) (lf 8707836057283482812428) (lf 4630814725) (lf 4630814725)) (lf 57729796874311) (lf 1711436585663037500) (lf 963865983540641808)) (node (lf 1946329107) (lf 14564352149) (lf 3359035) (lf 98961147199516)) (node (lf 1384489) (lf 1990887) (lf 5100822544) (lf 810742496027377708)) (node (lf 11363464594523139899412) (lf 1135039063399366828) (lf 100062001127478) (lf 1144013269855109172))) (node (node (node (lf 11208351879) (lf 129753513033766) (lf 11208351879) (lf 11208351879)) (lf 128107132035209) (lf 2089198) (lf 109957605818384)) (node (lf 14429905047) (lf 119311441649815) (lf 3359063) (lf 139646433067036)) (node (lf 11611234443) (lf 16443613413) (lf 107214463729692) (lf 94564443062316)) (node (lf 11437512784544503578646) (lf 62129722695761) (lf 138551552344140) (lf 1080973869248512072))) (node (node (node (lf 9597722763) (lf 7674737355146901635140) (lf 9597722763) (lf 9597722763)) (lf 59928551661581) (lf 3408145) (lf 1135039055815114768)) (node (lf 319523) (lf 14564384969) (lf 3342691) (lf 810740298346299432)) (node (lf 1062944631225090188) (lf 7584161865) (lf 92364077334563) (lf 810743596881182766)) (node (lf 1466539) (lf 8389566579) (lf 1144052856904466556) (lf 9372081014206750490710)))) (node (node (node (node (lf 1204359) (lf 114358336749576) (lf 1204359) (lf 1204359)) (lf 97926681079912863791333380) (lf 140204310323383) (lf 810742494416699408)) (node (lf 9346855575561) (lf 44535388905489) (lf 3391789) (lf 94564442800156)) (node (lf 30239724216359) (lf 8523620447) (lf 3408255) (lf 1080956277062631464)) (node (lf 1974441) (lf 68727060930605) (lf 95662612439086) (lf 819754094670823476))) (node (node (node (lf 13221568645) (lf 114358739402766) (lf 13221568645) (lf 13221568645)) (lf 57729796874309) (lf 16980541676) (lf 1144009971319816208)) (node (lf 12147925139) (lf 16443285653) (lf 3522875) (lf 1135006070465789980)) (node (lf 57727112224777) (lf 1990851) (lf 6442999824) (lf 9297969755648862617644)) (node (lf 11363716799950764670996) (lf 62129856897071) (lf 109964249628744) (lf 963870381587398710))) (node (node (node (lf 1140924423) (lf 114360350015526) (lf 1140924423) (lf 1140924423)) (lf 8560226109437932765320) (lf 3195139) (lf 117653516156944)) (node (lf 153933104447496) (lf 1108004270019068102) (lf 3391835) (lf 1144031961552699420)) (node (lf 1417261) (lf 7449944167) (lf 5100822556) (lf 963864884700430380)) (node (lf 100617260679318) (lf 1657386792527921232) (lf 1080981571400237142) (lf 1135024762163740748))) (node (node (node (lf 15944059559941) (lf 8560226106682844512324) (lf 15944059559941) (lf 15944059559941)) (lf 100344827939109294114947084) (lf 3358995) (lf 783718697226534940)) (node (lf 1466531) (lf 778315) (lf 3482023) (lf 819747497601056808)) (node (lf 11142112669538808283150) (lf 1080992019110461608) (lf 92365419733032) (lf 819750796135940142)) (node (lf 8389107765) (lf 16443662517) (lf 98959536390160) (lf 9372081028500401651824)))) (node (node (node (node (lf 1597587) (lf 8707610877302113878028) (lf 1597587) (lf 1597587)) (lf 13490495621) (lf 1144050111280234678) (lf 963864884028997648)) (node (lf 10035389073414974177288) (lf 62128917192777) (lf 3408175) (lf 810743593928343580)) (node (lf 88859811120682653817520134) (lf 1585320401457348696) (lf 3539327) (lf 9372026945722454507560)) (node (lf 3557187603) (lf 139104127639725) (lf 107214463926324) (lf 1080962874132234292))) (node (node (node (lf 1006706695) (lf 1228822) (lf 1006706695) (lf 1006706695)) (lf 57729796874249) (lf 2089087) (lf 1080962874132037648)) (node (lf 3691175955) (lf 1098997070428668052) (lf 3293509) (lf 1080963973643681820)) (node (lf 11342766217) (lf 7315693605) (lf 138546787147792) (lf 819749696624312364)) (node (lf 134152566751396) (lf 17114734831) (lf 1144024269602144328) (lf 1144014369366573110))) (node (node (node (lf 40134926016521) (lf 129756868477016) (lf 40134926016521) (lf 40134926016521)) (lf 7181279307) (lf 3350935) (lf 139646433067024)) (node (lf 1279055281468375052) (lf 1777753) (lf 3408225) (lf 1135039055815114780)) (node (lf 11068532865973856059404) (lf 16040927463) (lf 13087014940) (lf 1080958476085887020)) (node (lf 1107986125593821334) (lf 16175194321) (lf 138549404860512) (lf 139646433230924))) (node (node (node (lf 42334217805837) (lf 129755526299716) (lf 42334217805837) (lf 42334217805837)) (lf 16040730767) (lf 3391773) (lf 92364077334556)) (node (lf 55528894341157) (lf 1810635) (lf 3424633) (lf 900812289551695912)) (node (lf 16040452263) (lf 7449976939) (lf 878300894926897196) (lf 95663954690094)) (node (lf 4228309039) (lf 16443547829) (lf 117653515763728) (lf 91268592222216)))) (node (node (node (node (lf 2483134469) (lf 7969876222341210996748) (lf 2483134469) (lf 2483134469)) (lf 1646665) (lf 206716105719896) (lf 1144008871808172048)) (node (lf 10109185075051545919507) (lf 16174948553) (lf 3424565) (lf 95663954444316)) (node (lf 8486322024707362447522) (lf 106994141370981130044981282) (lf 107213926793232) (lf 783720899605282860)) (node (lf 16308936883) (lf 1135039063399416036) (lf 1080971125033140276) (lf 8855401024664405458996))) (node (node (node (lf 9597689991) (lf 1343524) (lf 9597689991) (lf 9597689991)) (lf 114912455598217) (lf 1720444884026638398) (lf 100062001020944)) (node (lf 12282159251) (lf 103367511432038939215151174) (lf 3457353) (lf 117653516156956)) (node (lf 3020251147) (lf 15906709733) (lf 107213658325020) (lf 900814489917128748)) (node (lf 1499191) (lf 17114718383) (lf 13087014988) (lf 1135007169977778230))) (node (node (node (lf 900812293645844612) (lf 135255903092846) (lf 900812293645844612) (lf 900812293645844612)) (lf 59928820162635) (lf 3514795) (lf 1144031961552699408)) (node (lf 10478164998020038557708) (lf 6510288969) (lf 3514795) (lf 774711501327269928)) (node (lf 130303739125925) (lf 16577781927) (lf 138551552344092) (lf 9372026947921477763116)) (node (lf 516147) (lf 16577896691) (lf 1135039055815114819) (lf 1080981565830070358))) (node (node (node (lf 11543879818) (lf 8707836094666878156880) (lf 11543879818) (lf 11543879818)) (lf 130855844004038) (lf 3522845) (lf 1134999473395925020)) (node (lf 88255274414894044026257412) (lf 6510321741) (lf 3391869) (lf 963862685006004264)) (node (lf 11745468585) (lf 16040943787) (lf 94564442800163) (lf 9298122879135705120814)) (node (lf 565315) (lf 8523800663) (lf 139646432673808) (lf 7674728314962298044424))))) (node (node (node (node (node (lf 1204357) (lf 108860778528776) (lf 1204357) (lf 1204357)) (lf 1630403) (lf 140204310421687) (lf 1134999473395925008)) (node (lf 1171595) (lf 1712209) (lf 3326247) (lf 900814488306286620)) (node (lf 6641602578041397330052) (lf 8389369885) (lf 3539325) (lf 963862685677174824)) (node (lf 1417385) (lf 68727060930661) (lf 1135014320024813612) (lf 9298239972726016966702))) (node (node (node (lf 9463472261) (lf 118756651761676) (lf 9463472261) (lf 9463472261)) (lf 44535120453641) (lf 1711436585662906428) (lf 95663954444304)) (node (lf 29139004465171) (lf 16443482329) (lf 3391803) (lf 963869282075574300)) (node (lf 22542605918217) (lf 1892547) (lf 13086851088) (lf 7896017206044386557996)) (node (lf 11363716799950764785700) (lf 1957999) (lf 1135014320695902262) (lf 9298239976024551850036))) (node (node (node (lf 11208417415) (lf 134151559610406) (lf 11208417415) (lf 11208417415)) (lf 128107668906121) (lf 17114775790) (lf 1080973869248479248)) (node (lf 963870385950048390) (lf 135804250415255) (lf 3424599) (lf 117654187327516)) (node (lf 15772000427) (lf 15906676901) (lf 100060054863900) (lf 1080958476085723180)) (node (lf 11437512780695877238806) (lf 1657386792662171752) (lf 139646433067075) (lf 1144024264971223112))) (node (node (node (lf 909820592747806859) (lf 8560181070686570725444) (lf 909820592747806859) (lf 909820592747806859)) (lf 100344827939109294114947140) (lf 3457297) (lf 1144046255204073488)) (node (lf 1351843) (lf 778333) (lf 3375473) (lf 9297969753449839362088)) (node (lf 1433647) (lf 7584161833) (lf 92364077555752) (lf 8855247898978539700270)) (node (lf 1458346) (lf 8389566565) (lf 92361661317136) (lf 1135039055815114848)))) (node (node (node (node (lf 1597575) (lf 127552476479496) (lf 1597575) (lf 1597575)) (lf 11953940559313576148996) (lf 140204310192311) (lf 819749693805658128)) (node (lf 44531361898509) (lf 62128917192781) (lf 3457325) (lf 1080958476085461020)) (node (lf 25841275035655) (lf 8523604055) (lf 3441023) (lf 1134999473396383784)) (node (lf 131953073684648) (lf 62129722466349) (lf 107214061273134) (lf 900818887963639860))) (node (node (node (lf 10000375941) (lf 91269397528596) (lf 10000375941) (lf 10000375941)) (lf 44535120437257) (lf 16980541660) (lf 98961147199504)) (node (lf 12147925125) (lf 1098999269854691524) (lf 3350935) (lf 1144013269854748700)) (node (lf 1333088032240467976) (lf 8929278100447367282850) (lf 13087014928) (lf 9371756731943835041836)) (node (lf 99517816152213) (lf 69826572574767) (lf 109957605818435) (lf 100062001201206))) (node (node (node (lf 1140924421) (lf 1605700) (lf 1140924421) (lf 1140924421)) (lf 8560262138234951729288) (lf 3219847) (lf 6443073552)) (node (lf 153937533648916) (lf 972895731106496662) (lf 3440987) (lf 131948912312348)) (node (lf 59926403915789) (lf 7047274535) (lf 13086851100) (lf 8855401020266358947884)) (node (lf 135252212596902) (lf 132507192107241) (lf 1144031961552699427) (lf 1144031961552699468))) (node (node (node (lf 24740957921293) (lf 114362363281476) (lf 24740957921293) (lf 24740957921293)) (lf 100344827939109294114897932) (lf 3408153) (lf 810740295393411100)) (node (lf 1351717) (lf 680011) (lf 3539313) (lf 8855256902879259574312)) (node (lf 11142328850567594852390) (lf 1049465172316979368) (lf 107213658783784) (lf 9297978763947629002798)) (node (lf 4094009373) (lf 16980549861) (lf 100059182235664) (lf 76974940848136)))) (node (node (node (node (lf 7158066364012550996100) (lf 108861046964236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12027736542807803314182) (lf 1144050110474928310) (lf 94564442800144)) (node (lf 1225023080250851340) (lf 53331750363153) (lf 3457327) (lf 819750793317302300)) (node (lf 88859811120685952352403462) (lf 1585320401457348688) (lf 13086851107) (lf 9372080988917983051816)) (node (lf 7717953587) (lf 139104396091621) (lf 98962489376803) (lf 1135006070465986612))) (node (node (node (lf 4764803079) (lf 91270471270436) (lf 4764803079) (lf 4764803079)) (lf 99135164195684672269221896) (lf 1720444884563640414) (lf 1135006070465789968)) (node (lf 5838659603) (lf 1098999269451923604) (lf 3342661) (lf 1135007169977434140)) (node (lf 11342749833) (lf 7852564549) (lf 138551552344080) (lf 8855256905078282829868)) (node (lf 134152566751380) (lf 16175194287) (lf 117653516156995) (lf 8855401025763917086774))) (node (node (node (lf 4899282953) (lf 1769560) (lf 4899282953) (lf 4899282953)) (lf 5167996939) (lf 3416479) (lf 117654187327504)) (node (lf 1279072873654419468) (lf 6510288983) (lf 3440993) (lf 1144046255204073500)) (node (lf 11068532865973856010252) (lf 16577798375) (lf 131948912074780) (lf 1135001672419639340)) (node (lf 516157) (lf 16175177937) (lf 138546787385411) (lf 1135039055815114828))) (node (node (node (lf 94567463469188) (lf 8560226107782356140102) (lf 94567463469188) (lf 94567463469188)) (lf 16040681671) (lf 3440925) (lf 963862685005709340)) (node (lf 88255274414894044227608610) (lf 1728715) (lf 3449251) (lf 900812290893873192)) (node (lf 96218744414351) (lf 16040960235) (lf 94563100622883) (lf 1080959575597350958)) (node (lf 8523341879) (lf 1135041812513980596) (lf 6442680336) (lf 127552476479496)))) (node (node (node (node (lf 4630618117) (lf 107761535320076) (lf 4630618117) (lf 4630618117)) (lf 44535120453701) (lf 206715971502168) (lf 810743593928343568)) (node (lf 10134659219) (lf 16107839688) (lf 3359031) (lf 1080959575597105180)) (node (lf 8486285992611741450374) (lf 1892581) (lf 107214061027344) (lf 8855220876281263800364)) (node (lf 8929043885775664726162) (lf 1080994218402152620) (lf 1144021519816441908) (lf 9371909858729212428340))) (node (node (node (lf 10134560903) (lf 107763280150566) (lf 10134560903) (lf 10134560903)) (lf 128106595131529) (lf 14093884494345342271550) (lf 1080963973643681808)) (node (lf 14429642899) (lf 103366625961301253300994070) (lf 3391821) (lf 6443073564)) (node (lf 3154468875) (lf 16443580645) (lf 107213926793244) (lf 9298059827641410191404)) (node (lf 65424633258023) (lf 9372026984762366017710) (lf 131948912148547) (lf 1144014369366736950))) (node (node (node (lf 109962438189190) (lf 1949806) (lf 109962438189190) (lf 109962438189190)) (lf 59928820162629) (lf 3383707) (lf 131948912312336)) (node (lf 1237135) (lf 6510288969) (lf 3539297) (lf 7895990182247599030312)) (node (lf 11611185293) (lf 15503777959) (lf 139646432731164) (lf 9372080991117006307372)) (node (lf 516139) (lf 16443662515) (lf 1135039060579942512) (lf 1135024762163822678))) (node (node (node (lf 94567463469188) (lf 127557308317776) (lf 94567463469188) (lf 94567463469188)) (lf 114362766901390) (lf 3178789) (lf 1144006672784883740)) (node (lf 99517413531813) (lf 8389402717) (lf 3416479) (lf 92365419806760)) (node (lf 1433773) (lf 1071986469458493610) (lf 94568939520044) (lf 9371909855430677545006)) (node (lf 581699) (lf 8523800631) (lf 783718697226534928) (lf 8560172030501967134728))))))
set_option maxRecDepth 524288 in
private def p15392 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x7cc214404980920d7a48bc0750c15120e22a831c890303f42408483042124561038284922704ec0aa84ed09161424249843f037e05ba03ec30900f9244603a80da921f082c10382ce86a70a7410c808b06a50dee1bd82f8921b0c0446a490b817e030c00b490985420b941584907861a227445f8314920b014404d49038602202a44ec1f711392406180880b115e0c5246cc301101621de457831689bf0c6404b815788d6137a0a9c15703b6054a436c0830509131e2638284901707bc03780da844721b4405822310ed09be17e88d904dd04261ae810891ff0bfc45348fd827612f246ec045023506b60f480f103590ca605188dc864b0c9419448fb860610a2256c3ff032612b421d434789721382073c34701cd23e6086816c91ef09b41768310834f07840d3480f86ce203a47ac3af087123ce248888901b9203e028880e913b0c3444e48f182760552477c391060610aa476c30304dd23ae0ee81a6823304640e648e9866a114a472c30f11c9239e18388ce8993132416044ff875e10f2133c4ff04cd0dce0f68373084d0d6e1ad810891cb0ff421d48e386ce0f32470c0ff0369237e15082ce91bb0f8c0db48db821a070a46cc505095e0c4246bc193021a078c24b816e88bf02cc22f48d581560362467c19303da0fa445380ab06e70dcc0d448c387221b52151c2a305f122e6201843a916f02ec0e2489d87fe10ea446c1930571142e2858268910f11bc066450b894e11e2264c4c90a2513fe254850486930d2407344f98a06129c136446f88d211ba1b4c369101d05e6022817889ef0d0c1b642a9808a0aa224cc2b9093206a2276c2b9091605521efc3df033d139607581e686fb0df4075427984f20be210bc223042d138e0cc81d086bf0d7c08e420f86760204454820e89bb090c02f41078056041a261c02b00b105e60bc835b116d0aa60bc84c2817b02f400b42a585520a92228c31508a2135226dc199036513461ae811c879f0d5419e83cf06d90f4e1e984fc899b00fc02c4353876e0a0a09ac1990369047e09a804102e900ee08f83530075132e17b827e82eb05d4261c35b0239130617a827e897f07bc44344ab805e12aa25ec1f1119d12c607488b885d707c444e40f7861e0baa071c0e301ed03f607180fc81f7038c07d421183fa084208bc0e5022d11f6258847c88d712c423544af89ba136a254c4dd0985052e257814a866b134419a406389da018a253c4ed0981127e27684bc891313b4244446789da119a24ec4f70939114627f8450889313fc224446d89fe12fa178c50b05e10276285809c88c3142c24f400189f2000218ec4e50639114e271831c85e3132c1784451899a0bc20f1c4a903c5112625381e2813b11b404e406388c2018a000c44900010cd622880008297114c0004115807e121201dc03b0229007619a801c823f00ec44640eb81d6052a08ec0e9023d0426074811c81cf039c084411b81d2046a0cfc0ed033d041e073810689c307cc2704121808e0482458c0491161133e00b8327023d12ae058801100ed072e02081ca88f711ec0f184dd0955121e2578486839704d402c412181d2072c09044c785ee0b4a091c04701d2072c09144a5857a0bc426384f7099d0a9615282f885e70c3446142b98a1612940f142b5856a0bcc15c48d38052016225dc33f06ae0db2242c02700b10d4e24284ba841f07f4107411581ca0d4c08a48d185420b4a242c4d109090ca619483be80cb00bc0324247848e017a1d2c21905990e860738031020d027e04f80b086430e9419083a0919f0c0c039826f07220554466c503091f13b424748cb827605c2464c31f0a2b0c841df40f980e61afa00ec0e3003a053c07c44179146079c1f0819e882b1054192841682470d7409144ad8a2a078c25884ac918f071428784a389ee128a032c06500f123160758145002d22361a9821783fe085a280c19903cd13f61aa836c89eb0294000847f09f2112222bc4fd08ae135418a44b98a02106c22cc45909e908360fe820c889f13e425c408181c603e203ec3f3085d001603e8005010110de207844287df0fbc1f5832e85d70ff421b426f83e20e44214426b84d60bac137434586060e2c4464061885e10c41ee8345065d017e030800300bd1136000844f0899230e18b88c1887a22fe28484d288e313dc23844b58332073a164c2a105f109c613882c905f1120e26884b488ab115424148bd80e201cc34748bb860e0c043ab439f868e0e7a45cc12306b60d74223412186ba048245bc0e9024522d6456831691670ef422248b181d20d7c09144c58a161312457c46909a9123627f848c915b222c26a44c989ba1322455c459098d22a625a84d10901229e1f481ed084d0dce24e84f70a010dc61b8831f06e52296444850489d70d64209445b88b613aa44dc1ef113511d60f58474914703ac07681e691430d9c1e5445f88be127c0e24475860e0fa4213446989fe11d222ec45d08d1126e27f849a913f082410582f889d313a41e6489d871a055244dc307071a10a244cc1991129225e27e84ff08dd22560a181e691270c1c06c489183260712270c307084d112e22584e10639125e2768496911f05c427384938a16124a446c3c9085213a6274888b89fe13f2284c50b0a11222622e847a910f01bc06d8885812e0c6e23a84ff08c90c6618d82e70631) (q (ReplayFast.packedGroup 6 0x6dc01980a3112611dc23880870eb210dc0c6874d0dba0b6c2bfc05101a5021e0f980a3112611cc28480810afe160c0fc88e50e9a021c48d48ef8baa063444a416983ea1424230816905710bae037813b02a1070e09d806f03de24b42398479091e054417580ef0f7606d40fa81c2919b261c06a48bb83e62254037813b125a11cc23c848f02a203bc0da819105720f7c3df489581021b7439a804180a2043402048878146252a2eac0810f06225423e850701021c74476877483c70fcc0f141d1833207421d8c0510dc1078e1f18081130a0ec44c281e3117617543f3806f03de04ec44384911112255a14cc2990135221e4a981548fdf06643de450386ca0f320f1c3df130a0f8c04081e30fde1b4434686d312ca1b3c0f8813b03f20e3421284fb0a06124c247845b02e22066175808f07911fbe2ea81e3117601bc04087e7000a0c843e9838f105117562ea88ba83c726141f1808103c60ec6368868d02760ec435f446585ce10f21d8c1f111de23341d941e3930a22ec09d81ef00de06341d885d50fd61c3c0fc80510126119c232847903c6123406a8191110e05422eac3e313110ec60c68985117601bc1f1808101060fd41f689890baa176438783b100a200143f7881900be05ac14e881300920a0a4abc9250fa522ee0408757117607cc04083e309c2141444489568f7f07d40fc87be931722242894989928a24b24c3c94302a126161f180811305253e4a7873482e711f40b949838f061a744a2889493031d5c03786d092ff01bc4bec479091e054a4bdc47900de04ec247815088830d54220446f88de034a09fc485004e04fa4bcc219059d221e077888692ef110c222835900c104be028812e91eb07d447a4961899a258402c49758166247a040c07d010125ce2228443077210321cdc3f1073610b24b8c00b0235259636783af0d3924fe03880d68e0f07cc0e4442b83e6224a0e6c199039902060bf808086bb014c17180d08397103c22341738a0e10aa043c0ad010d047610c827c810325c40cc8081030e24fc0b981cb12c901161ae8045023905ce370818b0e1a042c33c81730e22110c2228121055203820b9c19903f20ebc194850d092a085c0b9830f0106246c38349718102061c4a0495b874e0a0a44fc36d09fa11061ab8440910f028c0d940cb874e227a040c18b030e24fc0408199039a256c4b280cb0cf11ebe0fc88e48103061c49f80810dc2062c3c0869d03e60d9c2748774877b07cc4438892819707cc49d88a507790206040818701961eba4b7c1af03cd1ebe4b286ec819702040c3893f0f5e032a41ac46108e51ebe028896e8197062c386867903e6032a107c25304d9032e3fc884900a61bdc065883501be20ac048816b068a1bfa065c0bb01961c1c1728856810302040c5893f022a1acc3dd81f306ce13a43d74115821a2122040c18700be08740a68679041e03842668115020600b440d883d109e01c4040420f80be08740a6803d00b2040c016883d041e213a4adc03f12b601620e5c1cb12b7040c4ad4941823623744a0496f821a1fd24b6c359064a104a4b5c3cb08d613ba4b4c1cf07f210fa4b3c35b0212110249fc1870e1e05fc0c587830fce01444aa8199129224fc3f583af06ce216442f8355077d24fe0cc89490bb2175422181e7081a056449f833f07530d9c42c404180821fe209fc00b00f102d605980b501c2020c1d48171063a04fc0a5496580a21fe24b1c30f042d074606281d092ab25543fc4961807a0382497c40f125d257e18182630851131e02384c692bb000c08d42d1821222c408d804705a1256e01481b292a325443de4959853a017a4abc1c910161d1247ac3ff11e905a60b4843892ab1ef44a88041808221224a9c38f0fa5227e1fc844682f305541c787d480c3227c0304123824605e422343a982820ea40b849518e1e04343c1494f8f7624ac359494d84320a0a4a5c0ef03750ef638688fb0dfd05f61de817c9293051c0f341bf837e05ba22ec09708ba124244ac71d125a1a72258c4b10e69021e04480868387064415c416983c205a40e1419b833622524a3c30703e603644a2c8a509c1250e2478478896324b43594087810e005a091c12309620114070417982f212c44a0c04701c1033e05d80ce927f07940da49158412245249ac303060e1afa0bec4470286022c48f817d024205ea1bfc25906fd1036206893492530bdc13e41b9925206e249ec047096124ee37f81c90cf1004600880c69273020c05980e08083010408d493783c205ba49ac407065d0ece1c883b2926701cc04b493189c2028c1f182b4925f0ed422344e987160a4c27488fb871623ea496c307101524ae44d8307114a202a494c1e502c9249e02880d0876701cc0aa43b187620ecc19744ff80e6241210bc1f909fd00de01b821691ab07ac46a420f804a083a492c1ef122122e60fb88b883bb07cc0ee48ef83e223ba050c1b10141248e17e828f062d069e0d3815092230c144884921860207ac1708315115e2432194c1f3060e11a444580d90652138245cc30f1171072618281c8923f022c070491d86160c0418a491b818a03820dfc509087206fc15c48a9862a22fc21d43df876a11120eec30701b5072603880da838f07240ee81c6814302841ef40818676009410688a90101246605580d4916b22d4214435f860e) (ReplayFast.packedGroup 6 0x141c47681a70f250106346807709321ca200cc0270032060c03b81f101c601040d386b28083060c0c9818d022a1264020869c822b12c43df813b016a07c423d892c820f07dc20188c71171038e3b284e70d5101060fa819302761114221804107be0e9c1fc80830d9e038422f80e2808307d40c9813b03e211141d381710892125200cc0770d1a1cd44738728801b003400c870e804f06bc36e40198cf20c1c03b83a10dc9003603b8019004e061400687a30da205043ab89810fce07ac05580f101aa11e42338489091e241409983c502a5003600c8185004e01dc0b9800d0d1a1b3c1c684bd0057039c42d400d80ee041c006402782fe006627d80190da201dc3d180ab02821fe4418802912c100660208077022a006435486cf004e110c2038138804f07b40e286cf0da613d43fc811f12c22124015883d025213a435f4019808201dc1838019086e110c2038027027204643ee80ab11aa0b6c23740278f421e6c028836705b61fe442c824710ad006608a807700320144055802701660ef227ac3af10bd0ef6070810f81121fe44698830804f014405583bc8033063c0a685970b321e843d28051075e1fe442f811f109225840878019004e00ac014802d103620f4418884f00d60cec27a80fc822b01dc08a876482730fa41b388610272216227dc077031613ec3d187830da21d5c4c081eb05d70bac2488889123113ee0c584fb00ee1aa434680f107d221841a4883c89f707cc03b84fb057211e4247857d05d600322bec0770e3a041e078806f020d13ee0f980770eca1ca4273c92d027611e424783b30f2512c61f4898285d703c41754499860e0e862c0847486e701c43c942b9860e23520d7c70f00ee1b941f481ae83871c1c45288fa834f0fa44c440a189f6229a020c0410dda1c3c33c830700ee233c3724041808201dc0bf80a10f461d5c4c080f1020f206c1d0883c814301040bf8185034e05cc0c980770142071425e81070ff1028603b800d01e20282006c1c3001902860f680a1125905ce03b8172834f01dc3c686b30f761cd4258838d01e225fa0b9c6a90e5224ac3d04041808205044aa40a1815611dc24e81a4808301dc020878d07d2160a020c0a107d2010208ac69d0762003605587f91062234c014800d0161010603b80410ec9028643083e301420ae405083e300ee04543c687350f7a12c435981ed01e201bc23c8477091e12740d3411580ee02841a4811507c606140b9837309321d5a1b9c3e3030a05cc0c98373097b1a3424cc0f1107905ce03b87a30d521e84394806f071a05ca08ac0a1022a01dc37286dd0dc21c3c3768679032604ec0f8892d03ea11ea08ac0a107c601dc24c8941097a07b408a87350eda12c435980f112f512f63ab898112a203c440983a1106d04561f18077022a139a24cc0770f461aa44c4872882730cfc1fb40a182fe0f8c03b818b014204e425e86e50dc21c3c376867903da064c0fa80ab093112f625e8967088a0e9c2be8951109115f603b858300ee139c0fa810d02de1254445857d03da235a2bec4e10d51139e3b284e70d3912f603b857d0f461e0c36887bd0fd61f9c0f587bf097915f603b857d0b06250408a40a192820f8c03b80a10dca1c3c37684e70cf10dce18380ab06e5028603b85d50f461b444a880ab105e02840f345d587c601dc2be81150b071e3435984e1060e1606282888911a9001e003800d00b115f63b2869d0eda139e0558193060e0dca25ec3af11ad05ce18381f302e60772018c031005e06ca241c28504320a7a019c1b7006606d203bc07d00ed10ce0028482810f0fcc184843281030a4c039809a80ef021c0408183097a050403b44bd810e060c0c2808109ce15f425e81c28afb020403b44e78102046403b44bd9256071203bc7f900ee120e0f1881a8233014438640c18182046212cc259059111964c5843c817b030405e42b98dba06be0d7870e83c703e434680710e890716028867880ef1214013800b00ed070e02886dc81f301bc07c41bf88d2202a0d7c9890cf1067620088b6828301443874113871e1dd2043c07d010d02d634686d10d9e0e340f8813b0da607e41d780b502e2125424b888b0a22119421440b5875e07c409d808301c6142405a89630d66246c36340e3871a122c2738818816b07e424981be815303140e64087810e1a74040868d02761b4425e86be810f078c04085d50e9a175404381e3015201bc09d81c30332160a054c1f3010e078c0408755015206643f740a98102021c3aa857d0b020c1c0f985d503c6253c4438191033a1d6409180b51126077405480a500d6044c27d84290706038a089c1f505720504071c86110920f9c1f28110816b048c0c8808103ea1d542be858103e611cc23e849308c20ae4283814109c20f9c1f280b5035e02042be858103422254424883d024a044c24180e28223044c08888e8816b07d42228443109220c41d383f90226044405480b503891d663aa8759075e0ffc42f84eb10c5221e0f981e301021fbe0db80a3112611f428388fb0e89021e2ea81e30102021c3a6c757130207bc09d858303221d343f78757027607d415c474d83de11cc24580d5110e05422c1c1ef036a06dc07780a31199021e2ea81e303e6021c037813b125a11e4247815101de06d40cc818d1175021e0f985d503c602044778199036a))) (q (q (ReplayFast.packedGroup 6 0x10e4102842106460054004832d0a5e01dc1fb8406889b14bc03b859a88730814231843908990c7e4878207018a0c7a231c45f050e081c487820901be09fa22fc30d06160a1c10382090ba209f41da85cd053614a2226c30705c20c52224c1f3087f11a4445895f03b90dae1b58058846716c42918233052216b2119c5b1037208cc102843989aa10ce234888b126210aa1edc8a506bd0cce102820b08d2222c21584e101460f8c15b423385aa16b419981f3060e16c41198314866716b41038209066616c418685b504fa0ed42d981150a450cce2d685b1050e07cc18c823389aa11a40e485228453081c102823304522192106c1f1071a0bfc214401f8666007a04ec377013a0e7200fc01f0419045e07283db03820c742438116841b099410644278b520ff42d143ad851e0e2c1d64425884a19941c88650884b0e3c1c6865288270ebc179433b83e20e341d640fd86761202010c021067203f2203c0b105690fbe1f78647051219421f7c29705221f1214ac2950536190a0dcc2e10631064e07f81b8810b064c04243dd8792116c26c43cf85ba0c6216bc30b05ae0c52090c04502410f1e0fc8244878b0c1449f43bd85fe24d21ddc1eb12190ec60fb84ac875b0bfc45a43a9815e06ca1ccc30d11820c521cac2ff06021572074c0e9099d0dce45288ec86c31d7c383869282430484070435586020bf42f943498a4e0a24291431f84160cb4193841305990bbe19484d4857b1954144864a854724a4169428b920e18ea140c8ad084d091618688a8846f1c1448386ea806300c403c41ed87ea06d20f1c2ff06020bf436141df854e0a8a096c1df03c604a409687f483c71fcc095883683bf20ec42181270fed073e17a827c838b12bc18c41c385c210720d7c2df00a60a5c11b418f86160af2008c00b002104661458502821f01d41c7897d124903e603a838f01f1009e0878027116611141dc83bb001a180c313863308860fe42fb81190c7a064c0fa88db0942222c297852b023e11d4330411988860fe421b800d0c66195c2fb852f0a560b6c08c811f0cc104fe09d816e823f0c241f7842e81c713f41aa8514804f00340878663023e009c006863d0c06197c313810d01c5047e006811f004f05fc013411f801a17dc087865f0c66198c313811f0cc2193c18288d50c060d9c0fc83af08e611e4284845b0f5e10e41e383cb0cae0fe41c082870516031448d84310c8a074c04482f502ea047208fc00d0c6612642fb411987d20d1a087c00d030e009e31985f70156185c01380750c9d02360468822811f08ac01d40198686227a006c08f0032049408781690019043e00c808f024a22cc0c7410787c2067a050c10d126e236a040c0810141038e27a835b1091023e04787e9035e1c4403b87a50da607ac3ea8293039201c423c84671209023e03b808f0f4206bc372810f00ee1e4c083829300a2026c23584ef01c6238a087c077011e1e8403b87a3023e1aa2047c433038604640d7817f00320ea404783b1075e217c1e784fd067e10b2047c7f900be04fc40d824510a60a4c04786bf105602ac08741c3835e003208cc1af0d9e1f440f581c908ee11c423c846700e202ac08c80cd1272024a073c34901ce10b20d7c125003106ae062891e810307b404041a987f2106a0d3c28d0135034e17180d282f3120c1404173875a0d841e541698612228c218839512ed05060fa888c819f0b6c067413d865e10341dd8446823f1e4c08ac1f30385041e1b986a8814f0e6405a409f87c606aa040c193010101960f688fa805f09d4070401980ee00643728679015620c437f807110360194017809f01c100660c38018813b0c7c1df40858176041a040c3ff02d100d628488e4803300d400c81830db900d600c8035030619e2020c3dd082500d600c8185003201dc01a81830dc900d600c818300de07bc0b3856d0ad61c3437f893b060a0e3c149847308f212fc233848f094e02040a9815504da00d407981e1027a0bbc042891f08c602cc22680a70139006600c80410227228c222844306b20ee4184806081f323c44a18910808303e40f180770e52010434640f9822603e40c6867881f307bc00c811301f20634370893b02760452089c11300ee1aa40f481410d66064c07c86d30d3a07e4367811f027613b20a0c0f902261b4c4b286cf0d3a01dc08f81f902761aa40f4815509161424249817102de020c085891b0d8e0c3c21f83f9039e0644276411f871e1afa089c0190226047c3df876d03ee1e1208fc11f00ee1e843d287650f1a0ebc0d3813b00de07bc0aa891309220b9c444880a823f01bc0f7811f0eda064c05580d508ee12740a0413987c604e2089c01900de01dc0b981130f4a07e43b2411383be07bc0bc81f90f0202ac06a8479091e044c0aa417983de05e43f4417380de07bc03b81730f421e943b283af0276069c0aa84ed091612440c88509092622240b7880b02160b9c4b441a7871e1e4a0bcc0ab01aa11e4247817882e701bc0f780ab01aa11dc08a849d03c2050609c83e3035104e6184842e823f01bc0f7813b1232045623c848f02aa038e1c080b5861210c200cc0190da2260403b87a3008302ac013c81b095620c200cc0270032038c02081830d3a063403b86a907d207c405a86cf086e110c1c686c707f2109416d84b881c7010403b892d08fa) (ReplayFast.packedGroup 6 0x563cb872d071e1e9a009c0f102a5003e00780131042097c40e401384c60994435400f90fa20941308870801301ec004800f088a14ea007c2270012149c17e800f019214cc011830d062e134c284821702fe147a007c0c905b9002611382b7001201ec1038209050a022c112839500ae0ac417083c68013089c119800900f60fe42238207041608a425a81fb003a077c16640098046005400780090026061c0744229844e08a414d81b909a61354284846904fa08bc11682310ac509f62c5859f04630c3410b422d85c20492114c227019215642f0859d04470c34490421f83f2104a064c18b0045016e18680c880ab016c44e401d872a015c17089070a9200742d34023844e09f4143821f07be08a4011851b0a7e158c2a7830d00e60c5c26c8467120a063429e4023844e0b84113827d050e015410f822900460c4c26a8469045a01f41184023844e0f7c186830b03be008a10fc333044e087c26a846909a614241118559056e158c1868217065a088c0c185590a360c9c191800f0012016429e836d101d088e11380550602087c26a846907760a94290851d03de03640518222854b089c180827d050e087c26a8469101601ec2228589054a08ce03d831e843f089c13e828700f60c5c18c82d5088a087a02ac27d050e089c1198055003a14fc2ac820d040b0814282405580aa01ec10382090aba161c180886d097d08ce11383df04fa0a1c02b830d046614fc2ae82ff062e135444588ed0a9d0cce1148226837f06fc26a432d8a3e15cc4058540856f01ec22242338602007443b8232854b0c3418b84d309aa142423489030b0a085c2b9427d840e01ec104827c80ff115c214407b844e0a9403f807b074e08a4179822503f20ac2125c513040b12bc0dc407f874e01ec199807f0a4e0edc28f81f905fa0adc1cc832d040e003c004820505aa092a199c3a700f60c34148807f076e163c0fc843d0a1a11a42a78903031615ea196c34905220a5c2d6407b80fe0f7c2e482b70012004c0c5853b0b1201ec148807310450ade1ea807e854f03141694125824a0eea152c3b700ff089c15b807e8163218442c841910c501fe15282a701620b5403f8226854f0e9c058832d054e089c16a81df003a0c6426c845b07960d9c0c38570854f089c16a82a70aba08841c5854e854f089c16a8221070210b41538430865b156400e85df054b077c058422187ba0c620fdc42707fe10042e8407f83f601fa0efc209040a082c15281df04410cae1c583c8843f089c186830b004502c619580150012087c03e80b081f307bc07c432b844e0cac191839d065a15642ae854f07160b84441432d803a17141138009002601e429b807105f30b84413405780ae179216ec227056f0adc147846285730c0411642b78b820a4429942b18a8200742c8429587de0a3c14a4235894e1362119c5371206161a118c5950aea24942a2422f8a820eec2c5422d862608ae45783ba84530c0417e854e844f155411985d9044b0824105830905f1088e102820b07e6088618482b6843f0814105821186120ac20dbc199036d01fe2a7855d06560c8c0048205002601fc1d1853f11da0e442828875105212bc130831883f700742e2832b06460024102801300fe0e8c2c38075124a207c414846904be0cca0e2c925024b22bc18c40fd86ce070a064c291062d017605980c901c2020c04a405b917e0c4202bc01d0ac5015628d801d0a6d00960e28504803f009407e401d803a007c16a82dd0659007600f820700b60074117821f06d2201a00ec05b00aa015c119812506321354234888b03f610ac0ee84e106be006c19b8211096e115400e88390572165407f857b125a149a02dc055040a21bc103820510d2007c10e8205044e016c4004057803e0874007800900ba015400f8057043a0c9c1918207040a08943fe88030442088a112c21d064e0c8c1038225043e08b41b78804844b08741938323040e08143fd822506de1ffa02bc055003e08741938323040e08141b9805709aa08a418c822f044e08d41b78866845308c41144057803e08ac02b856886e7007c02b856e8457007c10e83270646081c102844903f62194115822386de088a02ac05504650dae1ed842a86d3087402d418986e6249202ac01f043a0a7c143832706460dac1ec83cf0a4e24b42bd805b03120dbc2b4805506d10f3e00f81fb079d0f66143801f08d20f3e26a83ce876b10e4383436b803e08741b5805b801e002402d436b803e081c1028869100208ac1ec88728667135418c431f81162452133c30704ce0d7a125c24b06d6092200fc01f0467126422640b983320ca200fc01f076a02e426a81fb88d2222c0ee826506bd02e619981b880470c7c2e8401f866606e41da8233040a135426b8469111611c421581dd06be008c00f843309660b5417285b90a4e10ac05281dd0a2e07ec0358001009a02e4068443980e2142a203c46909aa06e21dac205109d0cb6183842106460cb4102852f089a01dc45383f70a0a0ad444480a308550cce11983330b7a0ccc0f983b50a0a22240e4852e876b0c1c453844c8667101c16a83070666112426a84388667101c183833309aa117a199c407050e0c1c103845f09a60b9419985090b7211ac0e783a7076911ae2e084638536149a1dac0f7076a172222fc2d508730b9422f8314880f)) (q (ReplayFast.packedGroup 6 0xb2c11583a7088e0fe4170831909aa135c445845906be0a14177422b83fa08ac170831909aa1364234888b08b60774215870709c20d7c03480a307c60e040c982ef11421bf2177c46903fa1c1c3e5422b85c20b2c11542858786070a115c31909aa11a40b9c92d05e104be36482e1053606e426a84d711161164106868b025e0fe40c380fd0ced04be22383a704420e2c35e402184ce07f4177818f05fe09a4142832f0b9e1dfc36687e3053606e411584d309aa136428484691116122422d81dd085613841af817300d2028c1f183e707ca0e041c18193036e0c74097845500410cbe165818f061a0bfc134828504560c5c26a84d909ae119c244845b08e211641708907065e087c01c81870dbd0cbe36480b90f6d0bbe17786cd05c20cbc18c82910f9d0cbe26a84690e0e1f3a177c2ef0522062c197433389321e42197c30d0d7a1d0c191c2e112010bbe0c5830d05de1a6c46c871a85df0bfc186831709aa11a417788d905e31c1c3a142ef8d1623f435e42cb85360a443e5422b85fe0b44366879f04560b2a168c30d062e135423482ef043e0b42177c79d07761b22168c69b07761d8a142c28505361d3a134c269061a1b3449587e2825f08c438587b9021a04ba165c2ff062e0c343f181150f9d0a163a9871b043e1d3a133c1fd04ce0f7c3f0829b0372136422d84d508d21b2c4818751088a0e9c1e58367030e1c22133c1fd0fca0a143f082cb0efa1f94186817f04cd0b2e14d81f908260c0436542858fca07f4365830d05c224040c5875084d3091436481890f95099e36587e1050a1d4211ac8a70d4d080e42b87f909ba214a00fc84308820db419e833f06820d0c4228847107e20dc1c583e9003d0806475843a83fb07f41008657061a044c32e42018bea196c32b81f303fa0c3432e83df0cb20b8432688fb051e00920fec65703fa080432d820302d21972101c1fd0c9a080c32c892309a6142410b817f0c49080e100865b014e07f2100c1fd0bea07cc32683ad031619620ffc2e1073107f630a81fd0cb617d403e89210c6107f62fa81890c9906be0cc82ee831f0c8c11a833305e2063c29c832f0b8d063e11a83330596063c18082030402114418582670b6e0f7c19c82cb031e0c0413381f303fa07fc13485bf09320c64495859309aa13642bc84691116127c0be81dd0856138421481af0b1a01a405183e3070216ac0c981b705ca08642b382d10b42043442543398a4a099e165818f065e0f7c298828f04cd0cbe0c782cb06020a441974235822608d2134c2cb07be149414d85be846b0c8c17882cb031e14e42e38291063208d4134433385960b8417885e30596063c29a83df0bba0a6c18c84d508da09a42e1432385c20b2a178c2cb061a063c180820304020b8422842638772098a165c52d0596063c18285ba8597080410182cb05e211cc0c7807706450b2e16585db031e0c3c2e582a100ee166446a80ab08ee11c406985af05ca08641d288df07f202cc06285a503ee0262165c2cb0226175a191c8d50b310b2e16583e906710b2e0c78945031e0c1c46a8338831f063c2a9427980fe03820c7c2e1031d09de13c82d28397103c0e5827705a50afe20781d0831f154c19d8553031e0c34101820108a1063e2b0818f07be155a0c7c519031e154c0fe81ff05360c6426c849f035e152c15f80e10646111413a8878857f063c2a881ff08860b1c165887a831f154c15f80b30176151c199855b05fe0c2c10181ff062a08cc2698543098a063c271433386120ccc030856086670cec199423385fe08cc45342bf8aa607fc101830b057e22ac26b831506770bf42a6418f87f2063a19cc59900ee14b219bc10d038d0cce10181ff04020c3c1fe84a484d307f41008071060a09a2197c1fd04020ed2196c0531011099e0fe820104cd0c9e10a8908864708642a8431f87160d7a133c38b04cd0c0e49c80d085bb01dc33042b78632055c4824117856222bc12f405b8606016a04cc8d5106a224201cc36700a2238c1e580d1013204cc098841f083a0dd41d580390672045a0a7c45b0912119c1b38051120a238c0a7813285630bf402d42a580e604ec22e827c8017002c3c742858536236209bc13709850186451806084c7228c131420991460822004c8a3001102f645180bc827b228c09e40e9914603a2064c8a3019101fe451807e80af228c02b40179146005a093c849107a049c3fc428190b22124094883c848b0a6c19d411f8392240c3a441118dd219fc388870b048a0eea076c0ed023d00a601484cc8043068c01040e581ca0442050c1f5014109f60f883b284c70824221426185420b944bc406180c2111200ec2e10039097e0f581c8848b11a426a8206846722b416b422f85c2241a114c2db0802106a069c05301a5089e03980710d25089633183ff0c79083e21286130c320e2c30d40798132055c18b400b80ee1912001c00b000601e2105c1570131018603084428413102c2028056840f0b6448e41fb8702083a0efc381010d05760ae81e6823f0d5c1f0805680c30d64218837700c1024e049831b01b50026004811e817b002405e413d801204f2074c00912e50326004840c80ff0024485407b8012231202bc009065d005e004801680470bfc1868245062a075c140401d85fe0c3403f4015802a0074392838b0e5500761c8838d0f29) (ReplayFast.packedGroup 6 0x10c405f80e30496208a05fc107061210bc1f58431072e0e4c02b807d01da000c17e83c707f2086c46880bf018a0b240cf825b09c903b618c84d508da0bf400180ed06120d040fd8430820f0b84083807f052a0a7c001811301c60014411410780fe0a5418c84d508d20a7c0018107000a037c45e8822820f01fc14a829f00060bf410f800501da208a075c6b9124a1cea03fc00305ca01fa06fc5f9124a186203fc2a1074a098418480bf018a0d0412c825b01d601fc0f3821501be041c0d882ae823717f430e810985c20712076c0ed00e201cc34040ed922e17aa071c2270bfa01d430e40df86120c9a05ac223057902c60018168813b02cc130408f8006184a00ec1f10722007202fc1f3087e135202ac30105fa1a62025c39b041101163058623008a18b2024c28511da0e4417684f8808b0c34142404387e210b201fc38f079100f6170802d861a0152014c6510caa0ebc311400382fe062c00140198c5623fc30f400785ee09da001c18700060a840478109009201141534003830e001c02580030252049c1238281047e098401482108007061c00181130161001e0c3805f013a001c00c82d5054209841d2803d008600a426684c3005a0c74140403d865a02d409340198432006442b84dd048e04dc01e803f129a132c0e5896d05a5006610c832d024e038c0b0815906860dfc0f380ed10ae090408e8283039e0bdc06f8276800f017c0c384370886111400c8263000e046c1238281047e12ec13080290569046e0ac8105082d02760c3809c80bf061c1b8805f065a027205ac35709ed02c630285ff0c02182417e8296813b000c30286070c020b84147838b06321354445835f0bcd023e48d89710669023630285ff043e182203dc667051e1952001c17f0005006621b8967065a0064093406783c619fc38b808f03b90166180822e8097058405a4003830e01ec025800300f6061c0c58058800701ec06f80030316061c033808c811f08dc038824f0cfd023608d832d02420124151407b8006062c0c3817905ee0bd403d837104320a0c120823b067e0b3203dc07b0316000c0bc82f505ee061c02f8219050608f412182cf0052242203dc18b000605e412d82f501c209e403d8271053e023416381d4811b0bdc04e407b8316000c0bc825b030e0cd407082f5088a0a0c10c82c5052a02340af8163025210c416f404b867a017a001c003030e062c0258059867a0dc2025c003030e0aa40c5827b04ea020c047804b00be00f402c84c3005a092416a824705a201ea047c00304f609d4128800304ea09ec0c382a90162062c1928295025a06f4406887f109a21e4196808e825b09ec27580df11a102c600181870552062c13d827504c602c4126834b025a046e16888528163062c14a8852813b0b94166406784c20a7a001c18b030e0d14033806902be058c001848502ea23241e983a7025a02d4168811b05c205cc42b82e505e1019e0c58345064a02c404e891b01c2019c0f380bf0206067a04ec18b068a0c940588165013a246c07081e7017e01f40cf4129853e0a5409440b182b205140f280b1075209e2058c15b028e062c0c3834511920c941df83d306b202d41fb80b082530dc40944247824e091c14043458886038416382e110ad0d0618482c8867f12ec157421185420842033c0e1017e09e412d8066867b037c130425185ca094219dc717065219fa19cc7130cf61c1c38043359236257413c433391fe049433e42ef8fb6097c3d44043807e010c46f427f8d42229c34a41cb865e0a0c13f84cb05a6072c20882ee865f0864260432d90b21fe40958848825320e4428812910810c7625d82b4860f138421186c507161b5a16fc2f105be0cb2178c6730dea1bec02d86f8823719ec380871500b61c4a018c1e5028a00c2084c8b111ba0d6c08d8109098d0bbe1bd83be85c70a6c148877685a30a6c14887008597098c2224297851e087a149c38b0bf101061ab8040849f241c338420b85360a4436041d5842a093a061c2a90332075203dc20b0631019e061807f00f6019a125c3d7053d088e14b82910f8d055e18c815701350236406808d105902861ff80a082d30084053817f03fa05a4010807d044505a60b480208447092c149829b0fc6088c3ce424b8d9a1b2434d82310536092a149c30105a208b43cf4265837222fc118423980a21b6a0b9c36512d605ca07ac29306ca0b8c08c805302e6099411c40f381e603d411a41a386020bf435e413380a20d9c2bf81330346107a14cc36307120f3202dc707115e016a13ec1eb01b508d611a827c850b0bfc18b88ad11d9063e0c7807300e21a2a0c7c74300de1af201cc18f007103960c780e48297063c0a54001831e000213ec18f08a509a60c7831c84cf063c2254235831e0cd2115c3af07160a4c1a283c903b6075c4474095863602520d3c13b04f9066e02981a682e7014c14c40c783362264063402180421f7c0fe86c7060e01dc1d0879a80430084459802104ce07f40b9817f04d20bfc3a7868b0ea60b8414d81b90932241c26a872701721cca0b9c02104ce07f417f818104560b840b9846909aa0c6418a8291061a1f3a115c6cd0d7a1a2c18682e1052209ba097c30d06450086133802103fa0f7c097822b046a0454199423589321e72115c2ff0d9208d414d8204825f0f7c0fe812f03fa)))) (q (q (ReplayFast.packedGroup 6 0x6ac01e4049805a001c170830d0be60d54490828b009218ba083c30d0006035e360865106461d1a05ac0a307e606da04bc5f311aa18ba014c003005a1d2c32a82e100521b140df831880ff02d4344403d80fe236401e86b080ff00f4398406d91161d2434488ff01721c92016c007116600b202ec31f0e0e1862016c003000e03940168287051e0a4403d8295061a022c0d5894d0c7e037c1d381f708c900b6072807f005a001c039805d02120b8415b81830cfd017603982fd061a0ac446c84d509b211b4233845b09fe01b40c1867a805b01fc01680e500060bf404b80e30d2608b40dc872f09aa136426b846908ce11c406b80a300ba0a8418483f305660d741728740812f000c00382fd0562135426c84d708d211b4233848908b611c422c810b023201c40e4809704da075c12982f3074e041a08cc16705c200e40c1866a812f0e0415884d908ce135423482fd00e207240eb82f3074e025c041817905ea10c2085c68f045a00f439580490e6d01fe07282fd000e01fc003800305fa046c186831709aa1364234845b01be24941c788e30306179a03fc0030c3a0c3418b84d508d2023c024807e820f022c0bc40499236031428081770399010e0398043105100b6072800306420bf40038005005a041c039804910520e3c0d587c1007a1fb2083c11b061a0b84093402d8006001c0d58407005903d64408823117a01c41c5869081cb0614003408f8bd22354306402d805a0d8408d402d811e0b84016408f85fa01fe01e860e80db0e3c13680970792094c04183a702f1018646a89250e5d01161478045092223c202ac1f5021a04fa022c2fd095e12a447b4043871e230a012c1dd124a1d7a004c47b1015001e0048055000e000c00487190c46009417181b909aa11a44058698804b001c004802507be1dea012c30d000e000c00487190c460b844808698801300940038009005200fe1808355041609943604009800e0094004802986020bec0f180610d890026003802506020b9c17d800303c61a2403e8431054204ec352839303d20ec400486b10822086c153402585c2001c001807f005200fc0228043004a0a6c18c84d508d2202c36281130d85010e3a387490e961a2414d8445024a0e9c165872504420e040214045800600a4002804500da135418c820b052a01bc0af406d88d2222c405820d0d8101163a3874b0d120a6c21b81b90e62048c26a846911160774215835f09c201ac03680a5070e0e0c1f280e5109100fe32a85f3008a1944047889b0a0a222425782a1085606e40518295007e0b941d283e307f20d1a014c2e103f20c3421a83150732135401483af08d21d1c40586c080ff001c03f40b591aa1c9203fc003000a0f7c03f80b501ea1d2c362806f103503d61ef807f016a0c340fc80f5027604bc1708907078e0c5435883f909a6124c062891b010605b408581d281eb0c34001868905c2241c49080f4816b194c32a85f3061a248403e862e80ff000c00283df00fe041c3a586c505c2202c037846909aa0c640af80b4820f0c34083812f05c2241c1e383150d620fe426a80c51116138c47f86a4820f1a241708907093203d61e387310e4a0fe40e8407f85c219542f9830d0516126418a81af0c5d011632981130ca900fe17282b504260b2a012c7d702261f6200ec76111aa1a62003c07f004a0a3c148803f000e19940c485f8800f00fc012829100fe001c31581890bd5001e01f8025052201fc00383df0cd206242fe4007807e00941488289050e01fc17e801d0c9208640fc82e103fe0f1c48383a707f2001c320403f804a0a441478289050e0bf4001860b0c2218641ef861d03f2086400182e103fe0f1c48383a707f2183c003c94d023a073c0628006804b01fc012803f008a03d403980490f0e0e3c3c382fd05c206e426f84d50442020c23683a704da094c0bc404985fa012207ac045007e01fc09b862a808b00fc012800300fe182c38f8721022a1a0201fc07f004a041c07a804500060c8400282e100e623f417e831909be135426c808308d2116c40586d90daa038448d803f071e24f40b5881481eb041c001832102321d6c0dc82e109b2119c24f845b01ea1cfc002869100e2057e172882682330b8418c84d509b211a422d87070d1e0e2c08c868705ca2152083c107026e199407c85fa826f081447641078006186c30c81b909aa222c18f85e8808b000c17e830d043e0c5c26a888b008a041c08bc8fd11b21b52083c75b00b61a3a022c66511da1862012c117000601fc02283df05c20094083404585c201fc0018117086a0114186812911b204b613786a082531a0402d8720808b011431541278632135423481288243183c1378640822f0b841ef807f06321354234800305fa048408b8361101623f436c41178632136423384d508d20bf41e383f9022e00b440588fd120e1ada08bc0c51236138c0418933024e1a4408b872c824f222c234870711fe1a0a016c2fd005a016c4838738805b00b4342412186321354234800305fa046c18683c707f200b409080c509c6049c094c92504de17ea093c5e9024a1832090c60f0c8206242f741078f1223b439140ed8ece0eec34f40bf85fa09fc0928769063e1d9a03fc2e100fe044c17e80bf05120a4400180b50c220c3418a84d508d224942f840bf80fe044c00180050612) (q (ReplayFast.packedGroup 6 0x76c0eb81d900b6067407a802f04e60a7c059821d124e00ec40b405f8656017a02dc4d508d2134c24981c90e0e075c0b7872080870a4446c8042809f11140004029852200a408b868f0e0e1d6a024c00302260082023c001022600040be800107be0bf400780b105b20a44185831309aa222c23484d308c2011c024805b009e01740eb81d9033a1a5a02dc1c9078a1c1c0eb81d901460674018876e808f00041ef82fd001e02c416c829106160c4c26b845908e2135423484d308c2011c02d805d00c2019435b8045045207d40ce867d07c60644470406585fa02c416c829106160c4c2698461075a075c0ec8045033a061c33840618d6a00940c3833880bb140401e814707ea0fb409e405b87be0bf405882d905220c2c18984d500ce0bf405882d905220c2c18984d908b61354445805b0d5a01140c3833280b70e2c03283cd06ce061c337404780020f7c17e800f01620b64148830b06261354445846909a6118403881c9078a075c0ec80a3008e00c40ab8051030e0674030404785fa02c416c829106160c4c26a846904be1c1c02d8045030e1b9a018c03109b500f60188134801f011c007807d000200f416c830b07be0bf418a84d5111611a406f828f024e17a402e861a80cf222c234805b11fe1aaa007c00f008e01f4001800107be0bf40fe82d906160c5426b845908e2135444584d308c201ec05d81870886022c1fc81c700ce0342045c6070c0a0c7c2f3407b8bde190418f863e80cf04ac0e140618ce21bc418f86ee80b71e9c1dd86d4806303fc2808145033225240828103019202f422380c301c1003e0008047007a003c1cd80e8801f00040c582fd05b20c2c18a84d5111606642808031030e056c0ac81b503660f8c15582ad001e0a1c02d83290526108a02dc665008a181a027c6a1075a1a7a024c0ed051e02fa023c001000607f408982fd06160b6418a84d5111611a402385ed0c6e0c7c1ef8634808f0eec11985fa808b135c22c84d908b60d9c45080cb0385001e0458007123d00f600181fc806f07840d24007828605ec02380c68003001c00040258176249a000c003007a0124071829105fa009402281a100b61b5c366855f0d260c2c16c82d7071e0adc0ab822109a6135426c804f009a1314246846d08b6054c136826b05320f3407d825504ae0d3423f844f04ce000401b83fb016e0b0a02dc29102121d4c3ae8207022a134c26a875f08c211a41f981c9078a075c0ec80a3033a06dc07540458522016c36b86cd0d5e1a4c16c81e9071e0adc022811103061a8a012c0e30522018401286cd05b20adc0c6867e804b101c03e802480c30a4402d86cd05b20adc0c6811080b70bf4203806080930bf401e80b105b20a44185831309ae11c426c846709aa11a426984610092016c03381870cfd019e0e481d703b206740c386f280b7014406880bb00b61ae2024c04903160bf401e80b105b20a44185831309ae116423884d508d2000c033807b030e19fc05a83c480f701442bf80a301a206dc05983e30352138a033c2fd01620b64148830b0626135c22c847109b212242338067030e0442033c05100b61b5c09986ae80b701c404d404983160bf401e80b105b20a44185831309ae116423884d90912135423484d308c201240c3807b00b6019c36b81070d7101ee0cc833b00a2080a02dc1c90e0e075c0ec819d0f85012602486d904661aba024c70705dd00f617e80030bfa07f410384d508d2222c492861d0316199c18f8669000607f42fe820709aa11a446a86390316199c03d84d908b605fc0c3808d03be238a016c4030991001e003803d05fa006618682d9062a135c22c83fd0272106a003c007007a0b6418682fd062a13544458019052200b42f488ed0bf500b62348449124a186a00cc03d05fa0c3416c831509a6142445c84d51116001c00280190092016c190802d00bf010c348402d861a0a14347802d11f5016e01e8007030a0c3416c82fd062a134c28488b900321ebc186812d0251012617e830d05b2017c18a401985fa0c5426a84690242049c04785e90172186a003c03d0316001c14782910bf2081c269850902fe0062003c17f007a062c003804905fa05fc18682d90622134c28488b909aa11a408c80e50572006410f861f005a02d406c40198f5e18a2003c18b007a006414782910cca001c2fc4019807a0c3416c82fd0622134c28488b9031600640bf82fd0232046c02d87c1043e1dba08dc6b5043e1a5a08cc63f043e188200cc17f007a062c00c8049861a0b6417e831109ae116423884d908b6122423384d30a12017c3d7869f030e00e4336401982fe0c3416c82fd0622134c28484d501ca222c02480b9003103962fc821f0bd5017e26a846909a6142401681c880931ebc31540198f5e006201ec30d05fa000c0fe8291056202c426a8005031e11a44118049053e017c10f80e5007a090c17c403d8fe2060c01e40e58e36249434d405f8d9223643a7404983fa0ac426a846903fa0a4441180b1031a00f44ac87f0807b08e402889250ced00b60eb88e480531c7c4768786800f017c1034003800e00b40728003007a012414d88b30051041e170836700a2070c09881c101a101264598654807b22cc3ec4003800e03940168049020e0a6c001803d06021a240dc84d9029e042e0c18674807b041c14d830d0006) (ReplayFast.packedGroup 6 0x1240c280b5086a030c1b3886300822162064c8b300650216051808500fa002a042c17f030a021205cc1ef11e60552015c185001a05fc0c28085017205fc01540b9804203bc0c280b502fe01fc056810f00b900660648019017103260c580c88033032c03680bd0042006c0f480f1008601bc05580d508f211dc247849d0031032e0c1818d0193003405e40c78636066a042c0ad00fe0e3c05a4023817e023c042803280170084011836b00b90006000800a8187000411240278002009a006c0010019030600085d2817f000431e40bd8002189a05cc0010e3902de0008782816b000432f40b180021f4a057c0010da102b6000864e814b000435940a180021e3204fc0010f55026e00087bc812f0004394409380021e4a047c0010c650236000879a811700043d0408780021e8a040c0010f4901fe000861680f700043ab407980021d1203bc0010dc901b600086e080d7000436e406980021a32033c0010da5019600086ba80c3000435f405f80021aa202ec0010bed016e000871080b3000433c404f80021bfa024c0010c05011e00086f6808b0004330404380021a7201fc0010fa100ee00086ce807300043e4403780021faa019c0010cc500be0008770805b000439e4029860a01c4049402580021a7435986d30da20204354402380020b72010c00100ed004e078801302a20e040f0809f08590076442827c800f07bc003401783ea005a00dc0010ec9006601b8150802f04ec47c4015820207b2007c3af11ea144424b850f09460282003c075130e2492001c08312b5000600c800300420b640078015000e00040f182d709aa135c2348471003a006c32986c3004a005c0c387028037000c0108001000e0054007801d03c60b5c26b847105b20c2c00d85f3004a19d40c38689031a0914360401b8002001c00a800f0006008400e802303c60b5c26a888b09c20f8c1af8331070211a421580a50146077400d80690176135c22c847109a6118416c830b01a200a40c9820f01ae10041f281c3120201ac0268383038e0d3c2bb823480530b640f182d709ae11c405d80d109aa222c270835f066211a421580a503ba006c22c84d308c200a4012806b009a0ce42b2814b070610041f281c304d20d3c0e340298ca2180420080fc80470f7c003401d83c60b5c26b847109aa222c23482d906161ecc358863b12020774215835f09c21cc403480a307020f8c0c986eb00a2007403c808301c202cc493401d85360f7c3d8400f8032003a00ac0150033044c003401583c6001c000800300420b5c26a888b001e0664280801500321b0c1068689007a00c44a48145015e0fd405e80c909c500660cc84690652017400b40158332078c00a83df0d81005623483290fae062c00b400f800e078c001800100420b5c26a888b08d200ec46a879706be003c3ca80150c5e0a6c02281870dc5003e234818b0e4a24b431740078002001c36280030002001c3e7800f0f6a02ec16c830b040e135c2388655124e240438281870e95003e00080070d8a001c0008003001e00643e78301040e135423488d500661e6200cc0030002001c3e7800f0fb60bfc16b84d508d2222c3628307085623541f180a3036e1e62003c0030002003c00e802905b20c34016800705d20c0401186b0800f000400182d709a613542848469117208c4358876b11aa239407b878b03ae0e9c06d8007003100b63d880590d8100a63d681a3045d00760168029001e000401782d9061a0074174830106aa00fc34c829b07fa0c6426984c512ea0b0200ec001005e0074019c1990a02021c1f98379036a05741cf401d85ae134c284823109ae116423884d908b6122423384d508d20b64186801d012e0a6c01c817f00fe2404085402f8d82081c2698509061a035c0bf87af0eed00b6001800f00021f2c35e81a3061a0b8418a84d30a1208c43b9817f03fa24043a1402983c6000c000800f00420b5c26985091172135444580290d621ecc3d8889b04621cc40bf876a80530004007800300420b5c26a846909a6142401486c30fae005c118817f0ef100a600082d709aa222c2698509005208c410682d709aa00b40cc806d02fe0ca434c402d85ae1354234830d00fe00ec490817f0ec100a623486c111aa02e43ca4023917202ec016400f8002000c00782fb05ce0c040d181e30d8a0b6403e80a7085e1a9434483e307fa07a420d818d09e213cc33a8509093603c410040198c7601bc39840178e92202c329400f800200a4007807d001e0b5c269850905b2006436286c311720ff43d780230d621a641f18199036e06d40608033015a25bc0a4801680330b5c26b845908e21354445846909a6118428482d900321f6c21584e101460f8c0db87b50176100406881c7083a04ac0c682368033222c23488b911ca1ebc0eb80d9014600643bc817f023e194a00cc4e107c606dc3b581810e6224b431d400f805e0b5c26a84690032003a017c2d709a613542848469007623543cc87af005d00ee36182330d4900be46a87970ec205fc03f892d012d00a600080030f9e000c00086bd061a0b844838921062a1eb43c884d503320ca403e87cc801f1b1446a87988003000408980011166003c00083df008e012418582fd05b20a4418984d511160014190804309ae11c426c845b08d2134c2308029009e0e9c02f80710392))) (q (q (ReplayFast.packedGroup 5 0x40498053039201c414680948013018400380c5001209840324009800e002421b80668013000c01580071236020c0d58043051a0a94034822b031600ea003c00700c2000c01580090026010c48f818106a602cc034806511da225c1ae401380120f7c0038003077a108400a81670049001e003801311ce000a009c003000e12640524007802a017c015800303e6001c00d80930392004c23e80010a0e0d4c18f808a8027072403880c6800f005401580030142017c0f982a101260724038847308f21184233848f0336069c00080970432098417282cd01660fe419b80068007004c00180608027000c01580130162029c0064013800600ac009806f00f1004e00180790056004c1e0800c802707bc0018015007e02c404980ab01aa11e423b848f093a004c0c6804e802f01c403980688007000c004c00d0055001e0c38076800700540038087014e005402f802b012e07bc00180a11236020c014818d00a201da001c01500be00ac04b892508f2119c239849300e2063400c819b00ee000402a801704320a740014007805601040f581c9060a11dc2388039000e002404d83df00ad002601581eb039211e42338473060a01c4004819b003a020c0c2802d053a0cbc4a683d1086100b6017802d013e04ec0a04009830a00ac0f581c908ee11c405580090106024407080b3019900261ef802b031a0022003c02b007201041828071015607ac0d5891b125e020c003818d003a00261468287039211cc249830500e200a4028806d00b601ac02381f9027605c405c8219074e0e040e78430800f07ac0e48473092611e418280710156030405b803700f607e409d80b9119600a425f8009000e05b41c28351009a09740cb819500c603ca01cc02b008207ac0e4847708e202ac02c80c5014e034c130803880b300ac02081eb039211dc238830507be029c04d8057806e07dc05580d307fe00e404e8098808302bc053802b002a01a40028073031a016407380f1102100ae015804500ba005424c808e80570054047805d015607ac01380ad060a029c184807f085e01d41f180dd08ee12740d6818d00910056020802b002a22cc00680ad016a017403f80f90179012e03f8189015901061ef8014805700541ef802a803f01240868367003d00ae00a82bf02fa048c0a68021017e02f405a818700921114221810d06ce0ee4025801f0089005601080330056005405f818702fe012405e818b001e02d200ac17f123603140cc84e3015202244a484090822134400a8056805702b403f805d124a11f428388ed00fa011200cc019030a0034065801900560614013402b810a032401581bb09b6) (ReplayFast.packedGroup 3 0x9c02280090146002c0bf804a8017001c05e804b029a00c405f8123001603fc00f400b806202fc00081fd05b610041a383e303750026022802700ba003c003800b0856251c1c6847707c601fc238803d017e033c004400f80ba003c05f80270066005400381990032085c286807d06520112007c009037a001c15d841500320aec019801503ee0ffc21d850f08b2128c0de8167075e003c0248023033a08a405d885d03220f8c41981e711c200441be4015861e0022009c017000601e2004c00103f9001e00680b48007000c056807500b9000e039806f00c1000601580150006001c48d80c50106002413081f30932)) (q (ReplayFast.packedGroup 2 0x400683df010207e400c40018042001c043800d01260634182807700a2000404682db014e025c0f7880b08ee00a42388302800f0084003808100020234004803508e500260f980210011001e1ef8021000e045404940098392024a001c0090006062c03f4003829a000c002881a8013003c089805d001e) (ReplayFast.packedGroup 1 0x380030316000400280171035000600c818b031a013c03c801300c207bc1758000800f003400140018042)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15392 : (runProg 6 (evenMask 217) (s15392,get4 s15392 0) p15392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h12 h24 h28 h60 h64 h72 h76 h79 h80 h88 h96 h102 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u96 (R u93 (R u79 Z1582 79) 93) 96)
  have u94 := (R u96 (R u88 (R u80 Z1646 80) 88) 96)
  have u92 := (R u96 (R u88 (R u80 Z1649 80) 88) 96)
  have u128 := (R u96 (R u88 (R u80 Z1652 80) 88) 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u103 (R u79 Z2423 79) 103) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R (R (R (R Z6529 u28 28) u64 64) u92 92) u128 128)
  have u77 := (R (R (R (R Z6530 u28 28) u64 64) u92 92) u128 128)
  have u61 := (R (R (R (R Z6531 u28 28) u64 64) u92 92) u128 128)
  have u125 := (R (R (R (R Z6532 u28 28) u64 64) u92 92) u128 128)
  have good : Claims4 f s15392 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6847 u64 64) u128 128),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u49 (R u1 Z1678 1) 49),(R u60 Z3009 60),(R (R Z4790 u72 72) u102 102)⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z7811 u64 64) u128 128),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,(R (R u103 Z2027 103) u111 111),Z3495,(R Z5088 u78 78)⟩,⟨Z924,(R u45 Z2333 45),Z3876,(R Z5386 u102 102)⟩,⟨(R u88 Z1231 88),Z2734,(R Z4351 u112 112),(R Z5577 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7009,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1821,Z3158,(R Z4814 u72 72)⟩,⟨(R u65 Z440 65),(R u109 (R u106 Z2110 106) 109),Z3574,(R Z5113 u78 78)⟩,⟨Z986,(R u113 Z2507 113),(R Z4000 u72 72),Z5429⟩,⟨Z1307,(R Z2784 u102 102),(R Z4479 u102 102),(R Z5643 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7580 u28 28) u92 92),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1861,(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z4847 u72 72)⟩,⟨(R u79 Z555 79),Z2212,Z3675,(R (R Z5161 u78 78) u102 102)⟩,⟨(R u29 Z1057 29),(R u113 Z2551 113),(R Z4136 u78 78),Z5472⟩,⟨Z1380,Z2840,(R Z4608 u102 102),Z5703⟩⟩,⟨⟨⟨(R (R Z193 u72 72) u76 76),(R (R (R (R Z7731 u28 28) u64 64) u92 92) u128 128),(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,Z1937,Z3366,(R (R Z4896 u72 72) u112 112)⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R u60 (R u12 Z2261 12) 60),Z3765,(R Z5335 u112 112)⟩,⟨(R u88 Z1134 88),(R u60 Z2633 60),(R Z4187 u78 78),(R Z5512 u102 102)⟩,⟨(R u29 Z1477 29),(R u113 Z2934 113),Z4720,Z5858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6856,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u113 (R u65 Z1704 65) 113),Z3041,(R Z4798 u72 72)⟩,⟨(R u103 (R u79 Z344 79) 103),Z2041,Z3512,(R (R Z5093 u78 78) u102 102)⟩,⟨Z931,(R u109 (R u106 Z2361 106) 109),Z3880,Z5406⟩,⟨(R u88 Z1240 88),Z2746,Z4368,Z5586⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7030 u64 64) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1827,(R (R Z3182 u61 61) u64 64),(R Z4822 u72 72)⟩,⟨(R u12 Z470 12),(R u106 Z2175 106),Z3594,(R (R Z5122 u78 78) u112 112)⟩,⟨Z993,(R u113 Z2515 113),(R Z4028 u72 72),(R Z5438 u112 112)⟩,⟨(R Z1330 u28 28),Z2791,Z4512,Z5652⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z7587 u28 28) u64 64) u92 92) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1865,Z3317,(R Z4866 u72 72)⟩,⟨(R u12 Z567 12),Z2230,Z3722,(R Z5179 u78 78)⟩,⟨(R u93 Z1082 93),(R u113 Z2557 113),(R Z4144 u78 78),(R Z5479 u102 102)⟩,⟨(R Z1385 u28 28),(R (R Z2864 u24 24) u64 64),(R Z4620 u102 102),(R Z5781 u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z7740 u64 64) u128 128),Z247,Z247⟩,Z1946,Z3397,(R Z4903 u72 72)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2298 45),Z3827,Z5351⟩,⟨Z1161,(R u60 Z2648 60),(R Z4280 u102 102),Z5519⟩,⟨(R u29 Z1505 29),(R u60 Z2959 60),(R (R Z4753 u72 72) u78 78),(R Z5865 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z6948 u28 28) u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1737 u42 42),Z3045,(R Z4803 u72 72)⟩,⟨Z360,Z2045,Z3533,(R Z5100 u78 78)⟩,⟨Z953,(R Z2456 u64 64),Z3884,(R Z5411 u112 112)⟩,⟨Z1254,Z2754,Z4416,(R Z5619 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z7247 u28 28) u64 64) u92 92) u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1833,(R (R (R Z3208 u94 94) u125 125) u128 128),(R Z4832 u72 72)⟩,⟨(R (R Z506 u76 76) u78 78),(R u106 Z2184 106),Z3620,(R (R Z5129 u78 78) u102 102)⟩,⟨(R (R Z1014 u24 24) u28 28),(R u49 Z2527 49),(R Z4035 u72 72),(R Z5445 u102 102)⟩,⟨Z1343,(R u103 Z2816 103),(R Z4572 u112 112),(R Z5676 u102 102)⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z7706 u28 28) u92 92),(R u12 Z158 12),(R u12 Z158 12)⟩,Z1869,Z3325,(R (R Z4872 u72 72) u102 102)⟩,⟨(R (R (R u12 Z590 12) u16 16) u28 28),(R Z2240 u111 111),Z3756,(R (R Z5185 u78 78) u112 112)⟩,⟨(R Z1116 u24 24),(R u49 Z2588 49),(R Z4167 u78 78),Z5497⟩,⟨(R (R Z1409 u92 92) u95 95),(R u88 Z2870 88),Z4692,(R (R Z5807 u102 102) u112 112)⟩⟩,⟨⟨⟨Z262,Z7749,Z262,Z262⟩,(R u103 Z2004 103),Z3434,(R Z5076 u78 78)⟩,⟨Z894,(R (R u45 (R Z2312 u13 13) 45) u61 61),Z3858,Z5361⟩,⟨(R Z1172 u24 24),(R Z2679 u124 124),Z4308,(R Z5546 u112 112)⟩,⟨(R u29 Z1509 29),Z2990,(R (R Z4758 u72 72) u78 78),(R (R Z6730 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6988 u28 28) u92 92),Z35,Z35⟩,(R u103 Z1796 103),(R u60 Z3054 60),(R Z4809 u72 72)⟩,⟨(R (R Z378 u16 16) u24 24),Z2049,Z3563,(R (R Z5106 u78 78) u102 102)⟩,⟨Z979,(R (R Z2460 u16 16) u64 64),(R (R Z3979 u72 72) u78 78),(R Z5422 u102 102)⟩,⟨(R u93 Z1281 93),Z2775,(R Z4451 u112 112),(R Z5624 u102 102)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7514 u28 28) u92 92),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1844,(R (R Z3233 u61 61) u64 64),(R Z4837 u72 72)⟩,⟨(R u12 Z521 12),(R u106 Z2188 106),Z3642,(R Z5137 u78 78)⟩,⟨Z1042,(R u49 Z2531 49),(R Z4047 u72 72),Z5452⟩,⟨(R Z1358 u94 94),(R u103 Z2827 103),(R Z4600 u102 102),Z5697⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),(R (R (R (R Z7722 u28 28) u64 64) u92 92) u128 128),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,(R u109 (R u103 Z1911 103) 109),Z3333,(R Z4890 u72 72)⟩,⟨(R (R Z694 u13 13) u16 16),(R u12 Z2249 12),Z3761,(R Z5192 u78 78)⟩,⟨(R u88 Z1122 88),(R u113 Z2612 113),(R Z4176 u78 78),(R Z5502 u112 112)⟩,⟨(R u29 Z1469 29),(R u88 Z2885 88),(R Z4704 u112 112),(R Z5813 u102 102)⟩⟩,⟨⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z7775 u64 64) u128 128),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,(R u103 Z2016 103),Z3455,(R (R Z5083 u78 78) u112 112)⟩,⟨Z906,(R (R (R u109 (R Z2328 u77 77) 109) u111 111) u125 125),Z3866,Z5380⟩,⟨Z1193,(R u113 Z2714 113),(R Z4335 u102 102),(R Z5557 u102 102)⟩,⟨(R u29 Z1568 29),Z2999,(R (R Z4764 u72 72) u78 78),(R (R (R (R Z6838 u28 28) u64 64) u92 92) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z6848,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u49 (R u1 Z1679 1) 49),Z3018,(R (R Z4794 u72 72) u112 112)⟩,⟨⟨Z300,(R (R Z7826 u64 64) u128 128),Z300,Z300⟩,(R (R u103 Z2028 103) u111 111),Z3496,(R Z5089 u78 78)⟩,⟨Z926,(R u45 Z2337 45),Z3877,(R Z5388 u102 102)⟩,⟨(R u96 (R u88 Z1232 88) 96),Z2736,(R Z4352 u112 112),(R Z5579 u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z7015 u64 64) u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1822,(R (R Z3179 u61 61) u64 64),(R (R Z4817 u72 72) u102 102)⟩,⟨Z459,(R u106 Z2165 106),Z3575,(R Z5114 u78 78)⟩,⟨Z988,(R u113 Z2509 113),(R Z4012 u72 72),Z5430⟩,⟨Z1327,(R Z2785 u102 102),Z4492,(R Z5645 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7582 u28 28) u92 92),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1862,(R (R (R (R Z3260 u95 95) u111 111) u125 125) u128 128),(R (R Z4859 u72 72) u102 102)⟩,⟨(R u79 Z556 79),Z2214,Z3677,(R (R Z5163 u78 78) u102 102)⟩,⟨(R u93 Z1070 93),(R u113 Z2552 113),(R Z4139 u78 78),(R Z5475 u102 102)⟩,⟨(R Z1382 u28 28),Z2841,(R Z4615 u102 102),Z5707⟩⟩,⟨⟨⟨(R Z218 u13 13),(R (R (R (R Z7732 u28 28) u64 64) u92 92) u128 128),(R Z218 u13 13),(R Z218 u13 13)⟩,Z1940,Z3384,(R (R Z4897 u72 72) u112 112)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u60 (R u12 Z2262 12) 60),Z3773,(R Z5343 u102 102)⟩,⟨(R u88 Z1137 88),(R u60 Z2639 60),(R Z4188 u78 78),Z5515⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z2946,Z4731,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6857,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u113 (R u65 Z1705 65) 113),Z3042,(R Z4799 u72 72)⟩,⟨(R u103 (R u79 Z346 79) 103),Z2042,Z3527,(R Z5096 u78 78)⟩,⟨Z936,(R u45 Z2383 45),Z3881,Z5407⟩,⟨(R u96 (R u88 Z1242 88) 96),Z2748,Z4372,(R Z5589 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z7127 u28 28) u64 64) u92 92) u128 128),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1828,(R Z3183 u61 61),(R Z4824 u72 72)⟩,⟨(R u12 Z471 12),(R u106 Z2178 106),Z3595,(R Z5123 u78 78)⟩,⟨Z999,(R u113 Z2516 113),(R (R Z4030 u72 72) u112 112),Z5439⟩,⟨Z1332,Z2792,(R Z4555 u102 102),(R Z5667 u112 112)⟩⟩,⟨⟨⟨Z141,Z7598,Z141,Z141⟩,Z1866,Z3318,(R Z4867 u72 72)⟩,⟨(R u12 Z574 12),Z2235,Z3733,(R Z5181 u78 78)⟩,⟨Z1091,(R u113 Z2558 113),(R Z4151 u78 78),(R Z5480 u102 102)⟩,⟨Z1406,(R (R Z2865 u24 24) u64 64),(R Z4675 u112 112),(R Z5803 u102 102)⟩⟩,⟨⟨⟨Z249,Z7741,Z249,Z249⟩,Z1947,Z3399,(R Z5073 u78 78)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2299 45),Z3829,(R Z5354 u102 102)⟩,⟨Z1167,Z2673,(R Z4293 u112 112),(R Z5523 u102 102)⟩,⟨(R u29 Z1506 29),(R u106 Z2978 106),(R (R Z4754 u72 72) u78 78),(R Z5868 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6960 u28 28) u92 92),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u106 Z1752 106),(R Z3047 u124 124),(R (R Z4804 u72 72) u102 102)⟩,⟨(R (R Z374 u16 16) u24 24),Z2046,Z3536,(R Z5101 u78 78)⟩,⟨Z954,(R Z2457 u16 16),Z3885,Z5413⟩,⟨(R u29 Z1255 29),Z2762,(R Z4435 u102 102),(R (R Z5620 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7351 u28 28) u92 92),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1836,(R (R Z3209 u94 94) u125 125),(R (R Z4833 u72 72) u112 112)⟩,⟨Z512,(R u106 Z2185 106),Z3632,(R (R Z5133 u78 78) u112 112)⟩,⟨(R (R Z1015 u24 24) u28 28),(R u49 Z2528 49),(R Z4036 u72 72),Z5448⟩,⟨(R (R Z1354 u92 92) u94 94),(R u103 Z2819 103),Z4576,(R Z5678 u102 102)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R (R (R Z7711 u28 28) u64 64) u92 92) u128 128),(R u12 Z159 12),(R u12 Z159 12)⟩,Z1871,Z3327,(R (R Z4874 u72 72) u102 102)⟩,⟨(R (R (R u12 Z591 12) u16 16) u28 28),(R Z2241 u111 111),Z3758,(R (R Z5186 u78 78) u112 112)⟩,⟨(R Z1118 u24 24),(R u49 Z2591 49),(R (R Z4171 u78 78) u112 112),Z5498⟩,⟨(R (R Z1411 u92 92) u95 95),(R u88 Z2873 88),(R Z4701 u112 112),(R (R Z5809 u102 102) u112 112)⟩⟩,⟨⟨⟨Z263,(R (R Z7758 u64 64) u128 128),Z263,Z263⟩,(R u103 Z2009 103),Z3451,(R Z5078 u78 78)⟩,⟨Z900,(R u109 Z2314 109),Z3859,Z5362⟩,⟨(R Z1173 u24 24),(R Z2680 u124 124),Z4316,(R Z5553 u102 102)⟩,⟨(R u29 Z1510 29),(R u106 Z2991 106),(R (R (R Z4759 u72 72) u78 78) u102 102),(R (R Z6795 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z6991 u28 28) u64 64) u92 92) u128 128),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u103 Z1808 103),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z4811 u72 72)⟩,⟨(R (R Z379 u16 16) u24 24),Z2050,Z3564,(R Z5109 u78 78)⟩,⟨Z983,(R (R Z2461 u16 16) u64 64),(R (R Z3980 u72 72) u78 78),Z5425⟩,⟨(R u93 Z1286 93),Z2778,(R Z4452 u112 112),(R Z5638 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7516 u28 28) u92 92),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1856,(R (R Z3234 u61 61) u64 64),(R (R Z4840 u72 72) u102 102)⟩,⟨(R u12 Z522 12),Z2189,Z3649,(R (R Z5152 u78 78) u112 112)⟩,⟨(R u29 Z1044 29),(R u49 Z2532 49),(R Z4048 u72 72),Z5453⟩,⟨(R (R Z1359 u92 92) u94 94),(R u103 Z2830 103),(R (R Z4603 u102 102) u112 112),(R Z5698 u112 112)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R (R Z7726 u28 28) u64 64) u92 92) u128 128),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,(R u109 (R u103 Z1912 103) 109),Z3335,(R Z4892 u72 72)⟩,⟨(R (R Z695 u13 13) u16 16),(R u60 (R u12 Z2252 12) 60),Z3762,Z5321⟩,⟨(R u88 Z1125 88),(R u113 Z2614 113),(R Z4183 u78 78),Z5504⟩,⟨(R u29 Z1470 29),(R u49 Z2895 49),(R Z4707 u112 112),(R Z5816 u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z7781 u64 64) u128 128),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,(R u103 Z2022 103),Z3456,(R Z5084 u78 78)⟩,⟨Z907,Z2329,Z3873,Z5381⟩,⟨(R Z1200 u95 95),(R u113 Z2719 113),(R Z4336 u102 102),(R Z5558 u102 102)⟩,⟨Z1659,(R u60 Z3002 60),(R (R Z4766 u72 72) u78 78),Z6839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z6850,(R u65 Z20 65),(R u65 Z20 65)⟩,(R u113 (R u65 Z1695 65) 113),Z3037,(R Z4795 u72 72)⟩,⟨(R (R Z326 u15 15) u39 39),(R (R u103 Z2029 103) u111 111),Z3505,(R Z5090 u78 78)⟩,⟨Z927,(R u45 Z2338 45),Z3878,(R Z5389 u102 102)⟩,⟨(R u96 (R u88 Z1236 88) 96),Z2744,Z4356,(R Z5580 u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7017,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1824,(R (R Z3180 u61 61) u64 64),(R Z4820 u72 72)⟩,⟨(R u12 Z460 12),(R u106 Z2166 106),Z3589,(R (R Z5118 u78 78) u102 102)⟩,⟨Z989,(R u113 Z2512 113),(R (R Z4015 u72 72) u102 102),(R Z5434 u102 102)⟩,⟨(R Z1328 u28 28),(R Z2786 u102 102),(R Z4495 u112 112),(R Z5646 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7583 u28 28) u92 92),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1863,(R (R (R (R Z3261 u95 95) u111 111) u125 125) u128 128),(R (R Z4863 u72 72) u112 112)⟩,⟨(R u79 Z557 79),Z2224,Z3716,(R (R Z5164 u78 78) u102 102)⟩,⟨(R u93 Z1076 93),(R u113 Z2553 113),(R Z4140 u78 78),(R (R Z5476 u102 102) u112 112)⟩,⟨(R Z1383 u28 28),Z2852,(R Z4616 u102 102),(R Z5757 u102 102)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7733,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1943,Z3393,(R Z4899 u72 72)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u106 Z2270 106),Z3774,(R Z5347 u112 112)⟩,⟨(R Z1146 u94 94),(R u60 Z2645 60),(R Z4277 u102 102),(R Z5516 u112 112)⟩,⟨(R u93 Z1493 93),(R u60 Z2947 60),Z4732,Z5862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6862 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1735,Z3043,(R Z4800 u72 72)⟩,⟨Z354,Z2043,Z3528,(R (R Z5097 u78 78) u112 112)⟩,⟨Z941,(R u45 Z2385 45),Z3882,(R Z5408 u112 112)⟩,⟨(R u96 (R u88 Z1245 88) 96),Z2749,(R Z4387 u102 102),(R Z5593 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7151 u64 64) u128 128),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1830,(R (R (R Z3206 u94 94) u125 125) u128 128),(R Z4825 u72 72)⟩,⟨(R u106 Z495 106),(R u106 Z2182 106),Z3596,(R Z5125 u78 78)⟩,⟨Z1005,(R u113 Z2518 113),(R (R Z4031 u72 72) u112 112),Z5441⟩,⟨(R Z1333 u28 28),Z2794,(R Z4556 u102 102),(R Z5674 u102 102)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z7611 u64 64) u128 128),(R u12 Z146 12),(R u12 Z146 12)⟩,Z1867,Z3319,(R (R Z4870 u72 72) u102 102)⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R Z2236 u111 111),Z3735,(R Z5182 u78 78)⟩,⟨Z1095,(R u49 Z2576 49),(R (R Z4155 u78 78) u102 102),(R Z5494 u112 112)⟩,⟨(R (R Z1407 u92 92) u95 95),(R (R Z2866 u24 24) u64 64),Z4680,(R Z5805 u102 102)⟩⟩,⟨⟨⟨Z258,Z7742,Z258,Z258⟩,Z1948,Z3401,(R Z5074 u78 78)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2303 45),Z3830,(R Z5358 u112 112)⟩,⟨(R Z1169 u24 24),(R Z2676 u124 124),(R Z4295 u112 112),(R Z5527 u112 112)⟩,⟨(R u29 Z1507 29),(R u106 Z2982 106),(R (R Z4755 u72 72) u78 78),Z5871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6966,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u106 Z1753 106),(R Z3048 u124 124),(R Z4807 u72 72)⟩,⟨(R Z375 u16 16),Z2047,Z3538,(R Z5102 u78 78)⟩,⟨Z960,(R (R Z2458 u16 16) u64 64),Z3886,Z5414⟩,⟨(R u29 Z1260 29),Z2769,(R Z4436 u102 102),(R Z5621 u102 102)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z7352 u28 28) u64 64) u92 92) u128 128),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1837,Z3211,(R Z4834 u72 72)⟩,⟨(R u12 Z515 12),(R u106 Z2186 106),Z3639,(R Z5134 u78 78)⟩,⟨(R u88 Z1021 88),(R u49 Z2529 49),(R Z4043 u72 72),(R Z5449 u112 112)⟩,⟨(R (R Z1355 u92 92) u94 94),(R u103 Z2821 103),Z4588,(R Z5679 u102 102)⟩⟩,⟨⟨⟨Z160,(R (R Z7713 u28 28) u92 92),Z160,Z160⟩,(R u45 Z1879 45),Z3328,(R (R Z4875 u72 72) u102 102)⟩,⟨(R (R Z692 u13 13) u16 16),Z2242,Z3759,(R Z5188 u78 78)⟩,⟨(R Z1119 u24 24),(R u113 Z2602 113),(R (R Z4172 u78 78) u112 112),(R Z5499 u112 112)⟩,⟨(R Z1412 u95 95),(R u88 Z2876 88),(R Z4702 u112 112),(R (R Z5810 u102 102) u112 112)⟩⟩,⟨⟨⟨Z267,(R (R Z7762 u64 64) u128 128),Z267,Z267⟩,(R u103 Z2013 103),Z3452,(R (R Z5079 u78 78) u102 102)⟩,⟨Z901,(R u109 Z2315 109),Z3860,(R Z5373 u102 102)⟩,⟨(R u88 Z1181 88),(R u49 Z2682 49),Z4320,(R (R Z5554 u102 102) u112 112)⟩,⟨(R u29 Z1564 29),(R u106 Z2992 106),(R (R Z4762 u72 72) u78 78),(R (R Z6807 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6994,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1818,(R (R u60 (R Z3077 u28 28) 60) u64 64),(R Z4812 u72 72)⟩,⟨(R Z429 u13 13),(R u103 Z2062 103),Z3566,(R (R Z5110 u78 78) u112 112)⟩,⟨Z984,(R u49 Z2505 49),(R Z3992 u72 72),(R Z5426 u112 112)⟩,⟨(R u93 Z1287 93),(R Z2781 u102 102),Z4456,Z5639⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z7521 u28 28) u64 64) u92 92) u128 128),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1857,(R (R Z3235 u61 61) u64 64),(R (R Z4844 u72 72) u112 112)⟩,⟨(R u79 Z550 79),Z2210,Z3656,(R (R Z5159 u78 78) u102 102)⟩,⟨(R u29 Z1050 29),(R u113 Z2549 113),(R Z4128 u78 78),(R Z5468 u112 112)⟩,⟨Z1360,(R u103 Z2833 103),(R (R Z4604 u102 102) u112 112),(R Z5700 u112 112)⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z7728 u28 28) u92 92),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1927,Z3337,(R Z4893 u72 72)⟩,⟨(R Z696 u13 13),(R u60 Z2259 60),Z3763,(R Z5322 u112 112)⟩,⟨Z1128,(R u113 Z2616 113),(R Z4184 u78 78),Z5505⟩,⟨(R u29 Z1473 29),(R u113 Z2921 113),Z4715,(R Z5853 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),Z7798,(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,(R (R u103 Z2024 103) u111 111),Z3458,(R Z5086 u78 78)⟩,⟨Z908,(R u45 Z2331 45),Z3874,(R Z5384 u102 102)⟩,⟨(R u88 Z1228 88),(R u113 Z2720 113),(R Z4349 u112 112),Z5575⟩,⟨(R u49 (R u1 Z1669 1) 49),(R u60 Z3005 60),(R (R Z4767 u72 72) u78 78),Z6840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6855 u64 64) u128 128),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u113 (R u65 Z1701 65) 113),Z3038,(R Z4797 u72 72)⟩,⟨(R u103 (R u79 Z341 79) 103),Z2030,Z3506,(R Z5092 u78 78)⟩,⟨Z930,(R u45 Z2339 45),Z3879,(R Z5403 u112 112)⟩,⟨(R u96 (R u88 Z1238 88) 96),Z2745,Z4364,Z5582⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7021 u64 64) u128 128),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1825,(R (R Z3181 u61 61) u64 64),(R (R Z4821 u72 72) u112 112)⟩,⟨Z465,(R u106 Z2174 106),Z3591,(R Z5121 u78 78)⟩,⟨Z992,(R u113 Z2513 113),(R (R Z4016 u72 72) u102 102),Z5437⟩,⟨(R Z1329 u28 28),Z2787,Z4508,Z5648⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z7585 u28 28) u92 92),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1864,(R (R (R Z3263 u95 95) u111 111) u125 125),(R Z4864 u72 72)⟩,⟨(R Z562 u76 76),Z2225,Z3719,(R (R Z5178 u78 78) u112 112)⟩,⟨(R u93 Z1077 93),(R u113 Z2555 113),(R Z4143 u78 78),(R Z5477 u102 102)⟩,⟨(R Z1384 u28 28),(R (R Z2862 u24 24) u64 64),(R Z4619 u102 102),(R Z5760 u102 102)⟩⟩,⟨⟨⟨(R Z244 u77 77),Z7735,(R Z244 u77 77),(R Z244 u77 77)⟩,Z1945,Z3395,(R Z4900 u72 72)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2297 45),Z3826,Z5350⟩,⟨Z1148,(R u60 Z2646 60),(R Z4279 u102 102),Z5517⟩,⟨(R (R (R (R u93 (R Z1499 u77 77) 93) u94 94) u95 95) u125 125),(R u60 Z2957 60),(R (R Z4752 u72 72) u78 78),(R Z5864 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6873 u64 64) u128 128),(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1736 u42 42),Z3044,(R Z4801 u72 72)⟩,⟨Z357,Z2044,Z3531,(R Z5098 u78 78)⟩,⟨Z942,(R u45 Z2394 45),Z3883,(R Z5410 u112 112)⟩,⟨(R u88 (R Z1250 u72 72) 88),Z2750,(R Z4388 u102 102),(R Z5612 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7216 u28 28) u92 92),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1831,(R (R (R Z3207 u94 94) u125 125) u128 128),(R (R Z4829 u72 72) u102 102)⟩,⟨(R u106 Z505 106),(R u106 Z2183 106),Z3613,(R Z5126 u78 78)⟩,⟨(R (R Z1010 u24 24) u28 28),(R u113 Z2521 113),(R (R Z4032 u72 72) u112 112),Z5442⟩,⟨Z1341,Z2796,(R Z4571 u112 112),(R (R Z5675 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R (R (R Z7696 u28 28) u64 64) u92 92) u128 128),(R u12 Z152 12),(R u12 Z152 12)⟩,Z1868,Z3320,(R (R (R Z4871 u72 72) u102 102) u112 112)⟩,⟨(R (R (R u12 Z588 12) u16 16) u28 28),(R Z2237 u111 111),Z3737,(R (R Z5183 u78 78) u112 112)⟩,⟨Z1114,(R u49 Z2579 49),(R (R Z4156 u78 78) u102 102),Z5495⟩,⟨(R (R Z1408 u92 92) u95 95),Z2867,Z4689,(R Z5806 u102 102)⟩⟩,⟨⟨⟨Z261,(R (R Z7747 u64 64) u128 128),Z261,Z261⟩,Z1950,Z3433,(R Z5075 u78 78)⟩,⟨Z883,(R u45 Z2306 45),Z3832,Z5359⟩,⟨(R Z1170 u24 24),(R Z2678 u124 124),(R Z4296 u112 112),Z5530⟩,⟨(R u29 Z1508 29),(R u106 Z2989 106),(R (R Z4756 u72 72) u78 78),(R (R Z6720 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z6983 u28 28) u92 92),(R u65 Z34 65),(R u65 Z34 65)⟩,(R Z1788 u39 39),(R Z3050 u124 124),(R (R Z4808 u72 72) u112 112)⟩,⟨(R (R Z377 u16 16) u24 24),Z2048,Z3540,(R Z5103 u78 78)⟩,⟨Z962,(R (R Z2459 u16 16) u64 64),(R Z3938 u102 102),Z5417⟩,⟨(R u29 Z1261 29),Z2771,(R Z4449 u112 112),(R Z5623 u102 102)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7490 u28 28) u92 92),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1840,(R (R Z3232 u61 61) u64 64),(R Z4836 u72 72)⟩,⟨(R u12 Z516 12),(R u106 Z2187 106),Z3641,(R Z5136 u78 78)⟩,⟨(R u88 Z1027 88),(R u49 Z2530 49),(R Z4044 u72 72),Z5450⟩,⟨(R (R Z1356 u92 92) u94 94),(R u103 Z2823 103),(R Z4599 u102 102),Z5694⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R (R (R Z7717 u28 28) u64 64) u92 92) u128 128),(R u12 Z161 12),(R u12 Z161 12)⟩,(R u45 Z1880 45),Z3331,(R (R Z4889 u72 72) u112 112)⟩,⟨(R (R Z693 u13 13) u16 16),(R u60 Z2248 60),Z3760,(R Z5189 u78 78)⟩,⟨(R Z1121 u24 24),(R u113 Z2603 113),(R Z4175 u78 78),(R Z5501 u112 112)⟩,⟨(R u29 Z1468 29),(R u88 Z2882 88),(R Z4703 u112 112),(R Z5812 u102 102)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z7770,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,(R u103 Z2015 103),Z3454,(R Z5082 u78 78)⟩,⟨Z905,(R u109 Z2322 109),Z3861,(R Z5377 u112 112)⟩,⟨Z1186,(R u113 Z2708 113),(R Z4333 u102 102),(R Z5555 u102 102)⟩,⟨(R u29 Z1566 29),(R Z2994 u124 124),(R (R (R Z4763 u72 72) u78 78) u112 112),(R (R Z6833 u28 28) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z7000 u64 64) u128 128),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1819,(R (R u60 (R Z3078 u28 28) 60) u64 64),(R Z4813 u72 72)⟩,⟨(R u65 Z434 65),(R (R (R Z2082 u72 72) u102 102) u112 112),Z3572,(R Z5111 u78 78)⟩,⟨Z985,(R u113 Z2506 113),(R Z3996 u72 72),Z5427⟩,⟨Z1304,(R Z2783 u102 102),Z4468,Z5642⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7578 u28 28) u92 92),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1860,(R Z3237 u61 61),(R Z4845 u72 72)⟩,⟨(R u79 Z551 79),Z2211,Z3672,(R (R (R Z5160 u78 78) u102 102) u112 112)⟩,⟨(R u29 Z1056 29),(R u113 Z2550 113),(R Z4132 u78 78),Z5471⟩,⟨Z1375,Z2835,(R Z4607 u102 102),(R Z5701 u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u76 76),(R (R (R (R Z7729 u28 28) u64 64) u92 92) u128 128),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,Z1936,Z3341,(R (R Z4894 u72 72) u112 112)⟩,⟨(R u80 (R u79 Z755 79) 80),(R u12 Z2260 12),Z3764,Z5334⟩,⟨(R u88 Z1133 88),(R u113 Z2617 113),(R Z4185 u78 78),Z5508⟩,⟨(R u29 Z1474 29),(R u113 Z2928 113),Z4716,(R Z5855 u112 112)⟩⟩,⟨⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z7807 u64 64) u128 128),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,(R (R u103 Z2025 103) u111 111),Z3488,(R Z5087 u78 78)⟩,⟨Z920,(R u45 Z2332 45),Z3875,(R (R Z5385 u102 102) u112 112)⟩,⟨(R u96 (R u88 Z1229 88) 96),(R Z2731 u125 125),(R Z4350 u112 112),Z5576⟩,⟨(R u49 (R u1 Z1675 1) 49),(R u60 Z3006 60),(R Z4785 u72 72),Z6842⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15392 ok15392)
