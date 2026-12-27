import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s38023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490139) (lf 9076734911060837531662) (lf 57349)) (node (lf 86441664369572064459407374) (lf 900825483422752832) (lf 1071986467645800528) (lf 86441664369572064459407374)) (node (lf 1613893) (lf 7084333437505344225310) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 747682760361295894) (lf 15906676901) (lf 15906676901))) (node (node (lf 7305658333200028598407) (lf 105564056191040) (lf 7674674279463350894614) (lf 7305658333200028598407)) (node (lf 130303739076749) (lf 11543904300) (lf 130303739076749) (lf 130303739076749)) (node (lf 876619) (lf 123159664394326) (lf 876619) (lf 876619)) (node (lf 202317119488048) (lf 1130537657895387172) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 10671480967) (lf 900827138327379996) (lf 15839313990) (lf 10671480967)) (node (lf 64325255864341) (lf 9371657641756916432920) (lf 64325255864341) (lf 64325255864341)) (node (lf 990909030104334484) (lf 9371810779537410097204) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1720444884026638398) (lf 1130537660177088582) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 30238650327059) (lf 810742495423397932) (lf 9002893910262034235440) (lf 30238650327059)) (node (lf 1400987) (lf 117658213859356) (lf 1400987) (lf 1400987)) (node (lf 8523604055) (lf 1044920334828765192) (lf 8523604055) (lf 8523604055)) (node (lf 3211559) (lf 8560081958509419560968) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3342697) (lf 127553281785876) (lf 1335435)) (node (lf 10773132750418740527108) (lf 1008916280780783688) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736542807803314182) (lf 1144001175226859550) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16577798375) (lf 16845668388) (lf 16577798375) (lf 16577798375))) (node (node (lf 7379382255801213173892) (lf 702645109250031640) (lf 107763145932836) (lf 7379382255801213173892)) (node (lf 61026049810447) (lf 810743600102408238) (lf 61026049810447) (lf 61026049810447)) (node (lf 14027382927) (lf 954857684640120876) (lf 14027382927) (lf 14027382927)) (node (lf 16443662517) (lf 1130538757541249062) (lf 16443662517) (lf 16443662517))) (node (node (lf 7674638247921714299016) (lf 783713201077731358) (lf 15839592552) (lf 7674638247921714299016)) (node (lf 9002857885867424759956) (lf 6641611576436974796824) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553951430) (lf 954873077803057206) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195139) (lf 16846258264) (lf 3195139) (lf 3195139))) (node (node (lf 963857191877664914) (lf 95668450803758) (lf 1062977067220271152) (lf 963857191877664914)) (node (lf 12953559213) (lf 7084360458003596869660) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457315920) (lf 882790748511567884) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178809) (lf 936823495189987336) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9463472261) (lf 3391869) (lf 8560117993903508357140) (lf 9463472261)) (node (lf 10847144912192639614982) (lf 1144037463741677664) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874311) (lf 11543167020) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906726091) (lf 720923) (lf 15906726091) (lf 15906726091))) (node (node (lf 3020136461) (lf 864774695835664408) (lf 17181229094) (lf 3020136461)) (node (lf 8781442908838841073806) (lf 116557896908854) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 663625) (lf 810743594062610478) (lf 663625) (lf 663625)) (node (lf 17114783959) (lf 140749299908635) (lf 17114783959) (lf 17114783959))) (node (node (lf 29139004497941) (lf 1008895937332641822) (lf 140748494929956) (lf 29139004497941)) (node (lf 35737953558581) (lf 1008889885857595416) (lf 35737953558581) (lf 35737953558581)) (node (lf 12691792317210438565912) (lf 9371909865326282195008) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3293449) (lf 140753461534830) (lf 3293449) (lf 3293449))) (node (node (lf 84122774184073) (lf 1144021519413788718) (lf 1062958376864497732) (lf 84122774184073)) (node (lf 8523341855) (lf 9371810766343270563868) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 882790748645785614) (lf 843843) (lf 843843)) (node (lf 3293509) (lf 15838838796) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1543626759) (lf 89620667826204) (lf 127553416003606) (lf 1543626759)) (node (lf 26941055131661) (lf 783712106733486108) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135164195684672269221896) (lf 139650057355316) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 17114718443) (lf 747687708499165220) (lf 17114718443) (lf 17114718443))) (node (node (lf 25840603750407) (lf 878288799225069596) (lf 127555697705016) (lf 25840603750407)) (node (lf 864788446912544912) (lf 6420169582758764707864) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 8929188018558074372242) (lf 7822320302841473335342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140753999134904) (lf 1044942876092203076) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 117108257235077) (lf 12886237248) (lf 8781587019075087368230) (lf 117108257235077)) (node (lf 516123) (lf 6420178592157042720796) (lf 516123) (lf 516123)) (node (lf 2056415) (lf 16845438984) (lf 2056415) (lf 2056415)) (node (lf 3391773) (lf 96766150443016) (lf 3391773) (lf 3391773))) (node (node (lf 1269899) (lf 1144021519816441908) (lf 8560226107782356140102) (lf 1269899)) (node (lf 141300197744817) (lf 109961766567966) (lf 141300197744817) (lf 141300197744817)) (node (lf 1990819) (lf 1130500273425743892) (lf 1990819) (lf 1990819)) (node (lf 3375445) (lf 96766553096206) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 548883) (lf 3408225) (lf 140747018534926) (lf 548883)) (node (lf 999903581552459926) (lf 954870336271843392) (lf 140753058463832) (lf 999903581552459926)) (node (lf 97926681115941660810297348) (lf 8264925058224903012382) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003074085041038983332) (lf 1130511268676403222) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1188989884648439812) (lf 116559172468820) (lf 891795195497594902) (lf 1188989884648439812)) (node (lf 8707655931444491223180) (lf 12886081600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436432453) (lf 783720896786710572) (lf 5436432453) (lf 5436432453)) (node (lf 16577896691) (lf 882796796832153638) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 963877533110681628) (lf 127557308317776) (lf 79724190736521)) (node (lf 101716973740181) (lf 116558433779736) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 9371846808334429126708) (lf 1761367) (lf 1761367)) (node (lf 9445881521099734106334) (lf 114359611883600) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 47832447049751) (lf 900814488306475052) (lf 8560181059691454447664) (lf 47832447049751)) (node (lf 1548349) (lf 774704901438930972) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1130537656016338952) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 7674674271766769500168) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 17181081620) (lf 7158066364012550996100)) (node (lf 88255274414894044026257412) (lf 963886881576763476) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 13490512007) (lf 8265006123018195828766) (lf 13490512007) (lf 13490512007)) (node (lf 16040911047) (lf 16845766704) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803498022609028) (lf 13087473688) (lf 127554355527716) (lf 900803498022609028)) (node (lf 131403519221931) (lf 954858788178526254) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040681615) (lf 7379562415175108132908) (lf 16040681615) (lf 16040681615)) (node (lf 16443416757) (lf 891809493645049904) (lf 16443416757) (lf 16443416757))) (node (node (lf 1543675923) (lf 89620801306654) (lf 16376496244) (lf 1543675923)) (node (lf 31339772796967) (lf 7822203197156533583896) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553853078) (lf 1144030862041055286) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3285391) (lf 135247849783323) (lf 3285391) (lf 3285391))) (node (node (lf 1253401) (lf 900815587817930787) (lf 140753327489072) (lf 1253401)) (node (lf 12684992669) (lf 8264952078723155656732) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490641) (lf 85221547114508) (lf 141302345490641) (lf 141302345490641)) (node (lf 3391803) (lf 1044909887320686600) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10000375941) (lf 3506557) (lf 9002947938064399990804) (lf 10000375941)) (node (lf 126455515504802) (lf 774702708455473176) (lf 126455515504802) (lf 126455515504802)) (node (lf 57729259986953) (lf 123156845821996) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224444023324234301610) (lf 16846225512) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293049483) (lf 954852741401444376) (lf 114361021104176) (lf 95118293049483)) (node (lf 1450033) (lf 954868683783176256) (lf 1450033) (lf 1450033)) (node (lf 14027399313) (lf 9371756733043346669614) (lf 14027399313) (lf 14027399313)) (node (lf 1144050111280365782) (lf 1130512370469748792) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 83417800140907063963435012) (lf 1144001175226966046) (lf 1153052357497307172) (lf 83417800140907063963435012)) (node (lf 1405154423445291032) (lf 7896071238244798824472) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 778323) (lf 8265105225299742343240) (lf 778323) (lf 778323)) (node (lf 3162383) (lf 81372987424776) (lf 3162383) (lf 3162383))) (node (node (lf 828746454143238280) (lf 878307492533633076) (lf 1062963874422718532) (lf 828746454143238280)) (node (lf 12819226783) (lf 9371846795140289593372) (lf 12819226783) (lf 12819226783)) (node (lf 1925349) (lf 85221681332238) (lf 1925349) (lf 1925349)) (node (lf 3227975) (lf 1062950676524892172) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4764917767) (lf 86871082819614) (lf 17181098006) (lf 4764917767)) (node (lf 11068262641749675245580) (lf 954848892573876252) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 128107132035271) (lf 17046683702) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773452463) (lf 1130504672546062372) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387275) (lf 878296495806578716) (lf 17181376568) (lf 96216999387275)) (node (lf 3691421747) (lf 7895909108658213191704) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610133) (lf 7896161322331974303790) (lf 64327403610133) (lf 64327403610133)) (node (lf 2089211) (lf 1130537660042870852) (lf 2089211) (lf 2089211))) (node (node (lf 117110136348821) (lf 14227767363) (lf 1153055656166457382) (lf 117110136348821)) (node (lf 1564861) (lf 7379409283991684235292) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1130494775062216712) (lf 1728667) (lf 1728667)) (node (lf 3522845) (lf 114358336749576) (lf 3522845) (lf 3522845))) (node (node (lf 1279055281468424204) (lf 109955995164726) (lf 129755660353606) (lf 1279055281468424204)) (node (lf 1153027620231151800) (lf 139648580960286) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7852597349) (lf 891797948303196180) (lf 7852597349) (lf 7852597349)) (node (lf 3359063) (lf 17181032462) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1153003977911222292) (lf 1204357)) (node (lf 319523) (lf 1008913531800387648) (lf 140753461166168) (lf 319523)) (node (lf 1026937276696404162) (lf 7822230222052832739358) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274567) (lf 137998776336406) (lf 7047274567) (lf 7047274567))) (node (node (lf 84122371432583) (lf 117657408553027) (lf 129752439128086) (lf 84122371432583)) (node (lf 1433647) (lf 15033565280) (lf 1433647) (lf 1433647)) (node (lf 1495239061718728716) (lf 7895990184446622285868) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16577880243) (lf 936839992360697894) (lf 16577880243) (lf 16577880243))) (node (node (lf 114908697059465) (lf 1144000075715338268) (lf 135253889826896) (lf 114908697059465)) (node (lf 134702859493557) (lf 6420241640352802766872) (lf 134702859493557) (lf 134702859493557)) (node (lf 65426780905495) (lf 8265105214304626065460) (lf 65426780905495) (lf 65426780905495)) (node (lf 9408965512754617893054) (lf 1071971070926241872) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118207768879251) (lf 963864884029186092) (lf 936845485422542896) (lf 118207768879251)) (node (lf 532541) (lf 6641611578635998052380) (lf 532541) (lf 532541)) (node (lf 17114587351) (lf 698136016963354636) (lf 17114587351) (lf 17114587351)) (node (lf 3506477) (lf 8560172030501967134728) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483101701) (lf 3211639) (lf 7305658332095684329492) (lf 2483101701)) (node (lf 810742502000967812) (lf 1144030862041055299) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 127008023044231) (lf 9371846796239801221150) (lf 127008023044231) (lf 127008023044231)) (node (lf 15503777959) (lf 13154607172) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 878297595049787416) (lf 96768163708966) (lf 13624254603)) (node (lf 131403519221903) (lf 98965710618676) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071978771065159878) (lf 9371810775139363586092) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 65427854778423) (lf 138000521166896) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 12013707411) (lf 864777994370547742) (lf 17181818990) (lf 12013707411)) (node (lf 65424767508503) (lf 810731499434704920) (lf 65424767508503) (lf 65424767508503)) (node (lf 48934106603545) (lf 7822320312737077985344) (lf 48934106603545) (lf 48934106603545)) (node (lf 3449251) (lf 1071984265065775208) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301641) (lf 954858789453594670) (lf 8560181064089500958776) (lf 31337759301641)) (node (lf 4362592303) (lf 954848888547098652) (lf 4362592303) (lf 4362592303)) (node (lf 140752589668572) (lf 1130538755796418572) (lf 140752589668572) (lf 140752589668572)) (node (lf 3350935) (lf 1062977064535916552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 3408255) (lf 1153049057888632852) (lf 13221666949)) (node (lf 1400875) (lf 864774701003046936) (lf 1400875) (lf 1400875)) (node (lf 57730333745221) (lf 116559910174766) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906717868) (lf 16846274670) (lf 15906717868) (lf 15906717868))) (node (node (lf 95118293049477) (lf 963877532842246168) (lf 130853695766576) (lf 95118293049477)) (node (lf 4362477613) (lf 963880281084444744) (lf 4362477613) (lf 4362477613)) (node (lf 1728595) (lf 963865983540707374) (lf 1728595) (lf 1728595)) (node (lf 17249001705) (lf 1130537659237564472) (lf 17249001705) (lf 17249001705))) (node (node (lf 117108257235091) (lf 11678277678) (lf 9002803832771928522790) (lf 117108257235091)) (node (lf 12953526425) (lf 9371846792941266337816) (lf 12953526425) (lf 12953526425)) (node (lf 1558297153620230170) (lf 9371954912317672259668) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3391763) (lf 6124994647185017716744) (lf 3391763) (lf 3391763))) (node (node (lf 101165338640520) (lf 954870335466537012) (lf 129755526135876) (lf 101165338640520)) (node (lf 1581121) (lf 8265105201110486532124) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1130534357884059662) (lf 1925351) (lf 1925351)) (node (lf 3375433) (lf 936825694213242892) (lf 3375433) (lf 3375433)))) (node (node (node (lf 11208302727) (lf 1597584) (lf 1153012774138593302) (lf 11208302727)) (node (lf 97318390292645) (lf 783713206245113886) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 139650862661696) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449944145) (lf 1130512369127571492) (lf 7449944145) (lf 7449944145))) (node (node (lf 9731956871) (lf 878300893853155356) (lf 127556503011396) (lf 9731956871)) (node (lf 16308920467) (lf 6346391613663047041048) (lf 16308920467) (lf 16308920467)) (node (lf 12544308436063486623764) (lf 9371909855430677545006) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 25502318652) (lf 1130517868967493702) (lf 25502318652) (lf 25502318652))) (node (node (lf 7822230218758660702340) (lf 14362894422) (lf 9002839867066505691184) (lf 7822230218758660702340)) (node (lf 2056381) (lf 9371657643955939688476) (lf 2056381) (lf 2056381)) (node (lf 15101305045) (lf 882790748243132424) (lf 15101305045) (lf 15101305045)) (node (lf 3490079) (lf 135249057988616) (lf 3490079) (lf 3490079))) (node (node (lf 990878240020267148) (lf 117653516083254) (lf 1153049061244076102) (lf 990878240020267148)) (node (lf 565315) (lf 7084324430306089467934) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 138004548190228) (lf 7852564517) (lf 7852564517)) (node (lf 3178841) (lf 7674638246268285353998) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 107762072190996) (lf 1204359)) (node (lf 1368227) (lf 954873077803057219) (lf 1099008067020685416) (lf 1368227)) (node (lf 1026937276495052932) (lf 864777994169139230) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986798663) (lf 1130538756467507222) (lf 7986798663) (lf 7986798663))) (node (node (lf 110510650499205) (lf 139648916652158) (lf 1153049058022850582) (lf 110510650499205)) (node (lf 26941189316623) (lf 864785696119324716) (lf 26941189316623) (lf 26941189316623)) (node (lf 14027415751) (lf 7896017206044386557996) (lf 14027415751) (lf 14027415751)) (node (lf 7852679253) (lf 138004548337702) (lf 7852679253) (lf 7852679253))) (node (node (lf 114910844559501) (lf 13087522846) (lf 15972810840) (lf 114910844559501)) (node (lf 134702859460757) (lf 7379472332187444281368) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511405016791359471638) (lf 954868679756480566) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17248821441) (lf 1130538760359821392) (lf 17248821441) (lf 17248821441))) (node (node (lf 118208171532435) (lf 1144008874291871788) (lf 1044931877553242160) (lf 118208171532435)) (node (lf 4094009373) (lf 7822203199355556839452) (lf 4094009373) (lf 4094009373)) (node (lf 17114587295) (lf 738675560435449868) (lf 17114587295) (lf 17114587295)) (node (lf 3195187) (lf 891787498916200456) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630618117) (lf 3449251) (lf 7231952420594004721684) (lf 4630618117)) (node (lf 1368103) (lf 1144031961552699459) (lf 1368103) (lf 1368103)) (node (lf 48933166964805) (lf 9371909846634584522782) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 16845946950) (lf 15638257865) (lf 15638257865))) (node (node (lf 1155085) (lf 83567380447256) (lf 11140792358) (lf 1155085)) (node (lf 131403384938639) (lf 1008905282241953844) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071978771065127054) (lf 9371900847131911159852) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 13798732086115580952630) (lf 1071953478740197424) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7748434236364146507923) (lf 954852741804097566) (lf 7305658340891777351716) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 9371756720948718764056) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 53332287332425) (lf 7896161332227578953792) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178761) (lf 17181925612) (lf 3178761) (lf 3178761))) (node (node (lf 48929945329673) (lf 1008901984982138926) (lf 1099008063799459896) (lf 48929945329673)) (node (lf 4228309023) (lf 7379562406379015110684) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 738675560569667598) (lf 843877) (lf 843877)) (node (lf 3506497) (lf 1153055654153191432) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1006706695) (lf 3539327) (lf 107762206408726) (lf 1006706695)) (node (lf 15772000427) (lf 1143997877900525592) (lf 15772000427) (lf 15772000427)) (node (lf 48933703852041) (lf 105565196386356) (lf 48933703852041) (lf 48933703852041)) (node (lf 8523735147) (lf 16846340214) (lf 8523735147) (lf 8523735147))) (node (node (lf 774704907278172292) (lf 1143997876692082712) (lf 107764488110136) (lf 774704907278172292)) (node (lf 106114751766673) (lf 1144030863249358932) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 7822284274044454305838) (lf 14295916691) (lf 14295916691)) (node (lf 17248985273) (lf 936856485035114564) (lf 17248985273) (lf 17248985273))) (node (node (lf 86321931657349) (lf 442403) (lf 1153029267886997542) (lf 86321931657349)) (node (lf 499755) (lf 9371909843336049639448) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 698136016694919176) (lf 2056413) (lf 2056413)) (node (lf 3277079) (lf 675614716802023432) (lf 3277079) (lf 3277079))) (node (node (lf 221203) (lf 1008905279020490804) (lf 1153049061109858372) (lf 221203)) (node (lf 1441187619047702576) (lf 95668115193886) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1990891) (lf 1130493676355878932) (lf 1990891) (lf 1990891)) (node (lf 3440973) (lf 140746884317196) (lf 3440973) (lf 3440973)))) (node (node (node (lf 13355835527) (lf 98966986424372) (lf 1062946279149404182) (lf 13355835527)) (node (lf 97318390243469) (lf 900806796556959774) (lf 97318390243469) (lf 97318390243469)) (node (lf 936859236700815496) (lf 139651399532616) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202317522337872) (lf 138004548321316) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 96217938911371) (lf 864780749122306076) (lf 17181474884) (lf 96217938911371)) (node (lf 64325255864371) (lf 7379409281792660979736) (lf 64325255864371) (lf 64325255864371)) (node (lf 134705007206597) (lf 1144013269854765108) (lf 134705007206597) (lf 134705007206597)) (node (lf 2089087) (lf 138004548599878) (lf 2089087) (lf 2089087))) (node (node (lf 30238247673875) (lf 17046986878) (lf 7674728336952530599984) (lf 30238247673875)) (node (lf 2056383) (lf 10469425180) (lf 2056383) (lf 2056383)) (node (lf 1826911) (lf 936833943771676680) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 7305658325498614562824) (lf 3260709) (lf 3260709))) (node (node (lf 1302559) (lf 123158389325878) (lf 129756331442256) (lf 1302559)) (node (lf 1614019) (lf 8264916051025648255006) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 10066550806) (lf 15638241477) (lf 15638241477)) (node (lf 3359067) (lf 891790797451083790) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 90117) (lf 3539291) (lf 129751902257166) (lf 90117)) (node (lf 122606218043535) (lf 900827140743299136) (lf 1099008065410072656) (lf 122606218043535)) (node (lf 5704851525) (lf 7379481342685233922078) (lf 5704851525) (lf 5704851525)) (node (lf 16443547845) (lf 792718756635082774) (lf 16443547845) (lf 16443547845))) (node (node (lf 1122313) (lf 105562780491840) (lf 1153022669743390742) (lf 1122313)) (node (lf 130304812884109) (lf 11678122030) (lf 130304812884109) (lf 130304812884109)) (node (lf 614411) (lf 139652339056726) (lf 614411) (lf 614411)) (node (lf 7986913395) (lf 1130538757407031332) (lf 7986913395) (lf 7986913395))) (node (node (lf 11745222791) (lf 954852741669879836) (lf 135253218738246) (lf 11745222791)) (node (lf 64324987297813) (lf 95667712540696) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269653364884) (lf 7822320306140008218676) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 14093884494345342271550) (lf 1107994370387132486) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 47830836371475) (lf 94568939175980) (lf 1153029268558086192) (lf 47830836371475)) (node (lf 2056363) (lf 123155772080156) (lf 2056363) (lf 2056363)) (node (lf 6376054815) (lf 138004548091912) (lf 6376054815) (lf 6376054815)) (node (lf 3227943) (lf 1062946278209880072) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3285391) (lf 15838904340) (lf 1597579)) (node (lf 10773348927599370608674) (lf 1144024264971190339) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 98531217821732469624815622) (lf 7379562407478526738462) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257863) (lf 11141341222) (lf 15638257863) (lf 15638257863))) (node (node (lf 900799099506311300) (lf 711652308504789016) (lf 108862657576996) (lf 900799099506311300)) (node (lf 61026049777679) (lf 95667175735342) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040845521) (lf 963864884029079596) (lf 16040845521) (lf 16040845521)) (node (lf 134706483601589) (lf 140748628738075) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 936845489248256140) (lf 878297595452440606) (lf 130857453863016) (lf 936845489248256140)) (node (lf 9002839869819446395028) (lf 783709901670432792) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 1008916274136809526) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3219847) (lf 130852286480472) (lf 3219847) (lf 3219847))) (node (node (lf 963853893275631750) (lf 107214061092910) (lf 9003056039848619868208) (lf 963853893275631750)) (node (lf 12953559197) (lf 7379508363183486566428) (lf 12953559197) (lf 12953559197)) (node (lf 193520556818520) (lf 891797947766325260) (lf 193520556818520) (lf 193520556818520)) (node (lf 3211577) (lf 8560226073697495678984) (lf 3211577) (lf 3211577)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 891794095985967124) (lf 10000343173)) (node (lf 88859811120685952352403462) (lf 702645114417414168) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 105564659515436) (lf 44535120453641) (lf 44535120453641)) (node (lf 15906726059) (lf 1269848) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887652997285959254020) (lf 878307490654584856) (lf 101166881374256) (lf 9887652997285959254020)) (node (lf 8781505959783715651726) (lf 123154966773814) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 794705) (lf 7084360467899201519662) (lf 794705) (lf 794705)) (node (lf 16577781975) (lf 140749300785200) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 1008893184392585246) (lf 1062977066414964772) (lf 46731190542357)) (node (lf 31339772813337) (lf 1143997876691976216) (lf 31339772813337) (lf 31339772813337)) (node (lf 12691760790363645214744) (lf 9371954901322555981888) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3326217) (lf 1130538762775740532) (lf 3326217) (lf 3326217))) (node (node (lf 101715094462613) (lf 98966985687092) (lf 1153030369411907652) (lf 101715094462613)) (node (lf 12953575599) (lf 7822320292945868685340) (lf 12953575599) (lf 12953575599)) (node (lf 942147) (lf 891797947900542990) (lf 942147) (lf 942147)) (node (lf 3342661) (lf 135249326424076) (lf 3342661) (lf 3342661)))) (node (node (node (lf 2617368583) (lf 85771571191836) (lf 15838920726) (lf 2617368583)) (node (lf 24741897609229) (lf 810733704497758236) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455614661) (lf 12885426230) (lf 114912455614661) (lf 114912455614661)) (node (lf 140203773485231) (lf 1130494776941264932) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9961448981879698046982) (lf 10940022812) (lf 15839199288) (lf 9961448981879698046982)) (node (lf 105564995960976) (lf 6641530511643681980440) (lf 105564995960976) (lf 105564995960976)) (node (lf 1744981) (lf 7896107279136445759534) (lf 1744981) (lf 1744981)) (node (lf 135256306679992) (lf 138004548583492) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 117110136316053) (lf 13423108168) (lf 129753512869926) (lf 117110136316053)) (node (lf 417835) (lf 6641539521041959993372) (lf 417835) (lf 417835)) (node (lf 1826971) (lf 738675560167014408) (lf 1826971) (lf 1826971)) (node (lf 3440925) (lf 101164197019656) (lf 3440925) (lf 3440925))) (node (node (lf 1286173) (lf 105557411676195) (lf 1062963874556936262) (lf 1286173)) (node (lf 141300197728433) (lf 116558836432926) (lf 141300197728433) (lf 141300197728433)) (node (lf 1597603) (lf 1130504671472320532) (lf 1597603) (lf 1597603)) (node (lf 3391829) (lf 9530179598) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440993) (lf 1062977064938569742) (lf 77978150488493595035746308)) (node (lf 999903581552459918) (lf 963875879145463872) (lf 130857722298456) (lf 999903581552459918)) (node (lf 125908377215173) (lf 9371729702649489375262) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 891797948437413910) (lf 1892455) (lf 1892455))) (node (node (lf 9740205143286557491204) (lf 116557896908867) (lf 1153030366324899862) (lf 9740205143286557491204)) (node (lf 8707709976289488486540) (lf 13422952520) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5033730061) (lf 7084333445201925619756) (lf 5033730061) (lf 5033730061)) (node (lf 16443662547) (lf 1130511269750145062) (lf 16443662547) (lf 16443662547))) (node (node (lf 97316511015053) (lf 1008892084880957468) (lf 15839395920) (lf 97316511015053)) (node (lf 99517816152213) (lf 117657945423896) (lf 99517816152213) (lf 99517816152213)) (node (lf 65426915254343) (lf 7896161325630509187124) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445881521099734106302) (lf 138002668650576) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 84023517438318590189256710) (lf 900827139401121836) (lf 1062958375522320432) (lf 84023517438318590189256710)) (node (lf 4362575925) (lf 7084324429206577840156) (lf 4362575925) (lf 4362575925)) (node (lf 17114603743) (lf 1107970729612066824) (lf 17114603743) (lf 17114603743)) (node (lf 3375405) (lf 7305793433487435923464) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1089541) (lf 3482023) (lf 7231862348601457147924) (lf 1089541)) (node (lf 99517413499013) (lf 1008922871206674499) (lf 99517413499013) (lf 99517413499013)) (node (lf 118210990497927) (lf 9371810767442782191646) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040911015) (lf 12349300792) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 774708756306296856) (lf 15839035428) (lf 1138699)) (node (lf 97318524477583) (lf 963865987433283630) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040845511) (lf 7822284272944942678060) (lf 16040845511) (lf 16040845511)) (node (lf 1103514964915290292) (lf 936845489918836784) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 3422740499) (lf 86865915330590) (lf 16510713974) (lf 3422740499)) (node (lf 31339772796951) (lf 7895990173451506008088) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798001593970114710) (lf 1008923970718318646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293443) (lf 138005219033176) (lf 3293443) (lf 3293443))) (node (node (lf 13745439023113) (lf 900815593925050414) (lf 1153056756349190192) (lf 13745439023113)) (node (lf 864795044384964764) (lf 9371756723147742019612) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 141302345474257) (lf 1044920335097200652) (lf 141302345474257) (lf 141302345474257)) (node (lf 3473723) (lf 129751499603976) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3539325) (lf 129752304910356) (lf 11074117765)) (node (lf 1035923583015338118) (lf 783709907710230552) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852101) (lf 98967723868206) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906717924) (lf 1933467) (lf 15906717924) (lf 15906717924))) (node (node (lf 86321394720901) (lf 954846689523949592) (lf 11811881008) (lf 86321394720901)) (node (lf 35737416622125) (lf 1008911879311720512) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206673) (lf 864786790262161454) (lf 15101206673) (lf 15101206673)) (node (lf 17249001717) (lf 1130517868027969592) (lf 17249001717) (lf 17249001717))) (node (node (lf 83418980840614172431630340) (lf 1144021518340046878) (lf 6789194543922755797030) (lf 83418980840614172431630340)) (node (lf 106115288703129) (lf 8265006119719660945432) (lf 106115288703129) (lf 106115288703129)) (node (lf 778315) (lf 9371954905720602493000) (lf 778315) (lf 778315)) (node (lf 3211535) (lf 1062930885046861832) (lf 3211535) (lf 3211535))) (node (node (lf 84122707067016) (lf 900818886352986164) (lf 9002947964452679057476) (lf 84122707067016)) (node (lf 17114325167) (lf 7896161312436369653788) (lf 17114325167) (lf 17114325167)) (node (lf 1990885) (lf 137998239465486) (lf 1990885) (lf 1990885)) (node (lf 3260743) (lf 7674728317161321299980) (lf 3260743) (lf 3260743)))) (node (node (node (lf 4765048839) (lf 107212988088350) (lf 6494001593950499291158) (lf 4765048839)) (node (lf 11068316686594672508940) (lf 1144000076923781148) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 114912455614601) (lf 109964048269376) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911023) (lf 882795697320525860) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956875) (lf 783712101566103580) (lf 108864805060676) (lf 9731956875)) (node (lf 92487031301390908245950482) (lf 8264843990133075312664) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135043605) (lf 8265096203806836424750) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056435) (lf 1107993270875504708) (lf 2056435) (lf 2056435))) (node (node (lf 6641530511650192507012) (lf 14228676692) (lf 7674674293757002055728) (lf 6641530511650192507012)) (node (lf 1548467) (lf 7822131141761518780444) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1130500272620437512) (lf 2056395) (lf 2056395)) (node (lf 3359007) (lf 9127526408) (lf 3359007) (lf 3359007))) (node (node (lf 103914386137229) (lf 109964249595958) (lf 1098987168514900038) (lf 103914386137229)) (node (lf 1153027620231151792) (lf 6420241643651337650206) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7047258181) (lf 1130512368053829652) (lf 7047258181) (lf 7047258181)) (node (lf 3408215) (lf 738668410120208398) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1335429) (lf 3539297) (lf 90169885884436) (lf 1335429)) (node (lf 352291) (lf 1144019866924613667) (lf 140753863868504) (lf 352291)) (node (lf 954873085387358340) (lf 7896017198347805163550) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7047274535) (lf 1044920335768289302) (lf 7047274535) (lf 7047274535))) (node (node (lf 110510650499207) (lf 117660831580246) (lf 1071939182068957206) (lf 110510650499207)) (node (lf 26941189349415) (lf 17046831230) (lf 26941189349415) (lf 26941189349415)) (node (lf 182524299526156) (lf 8264925065921484406828) (lf 182524299526156) (lf 182524299526156)) (node (lf 16309182643) (lf 91269867700262) (lf 16309182643) (lf 16309182643))) (node (node (lf 114910844559503) (lf 1144021518205829148) (lf 17181573200) (lf 114910844559503)) (node (lf 101716973625493) (lf 6641602569237720039448) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151174) (lf 9371909858729212428340) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249067233) (lf 1130534362313244752) (lf 17249067233) (lf 17249067233))) (node (node (lf 87421443301511) (lf 1008900885470511148) (lf 8560226095687728234544) (lf 87421443301511)) (node (lf 4094074925) (lf 783712100693688348) (lf 4094074925) (lf 4094074925)) (node (lf 14967038111) (lf 698139315498287116) (lf 14967038111) (lf 14967038111)) (node (lf 3359023) (lf 1062957273326321672) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 6789194534027151147028) (lf 4630585349)) (node (lf 1026919682631049378) (lf 1144030866671910996) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466154191170060422) (lf 7896161313535881281566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266164902) (lf 16845930564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 810737553325326360) (lf 101166210285606) (lf 11476787339)) (node (lf 131403384971431) (lf 864790094165835828) (lf 131403384971431) (lf 131403384971431)) (node (lf 999913480043151502) (lf 8265042159511796252716) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 13798732086116386390102) (lf 1044931880975925296) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 14161191059) (lf 878307491057238046) (lf 135256305746036) (lf 14161191059)) (node (lf 65424633258023) (lf 7084360455804573614104) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348809) (lf 7896107289032050409536) (lf 53332287348809) (lf 53332287348809)) (node (lf 3482023) (lf 140753058881640) (lf 3482023) (lf 3482023))) (node (node (lf 48929945346057) (lf 963865988708352046) (lf 936849883469054008) (lf 48929945346057)) (node (lf 4362592287) (lf 963856087936057372) (lf 4362592287) (lf 4362592287)) (node (lf 1153045214564942032) (lf 140747891376140) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3375425) (lf 1153049057083326472) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221798021) (lf 3441023) (lf 1153055654958497812) (lf 13221798021)) (node (lf 3154485291) (lf 900803498022076440) (lf 3154485291) (lf 3154485291)) (node (lf 48933166948361) (lf 117659421818926) (lf 48933166948361) (lf 48933166948361)) (node (lf 130307833233580) (lf 16846323828) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 702640716170477700) (lf 1008889885857701912) (lf 134152230699056) (lf 702640716170477700)) (node (lf 106114751783085) (lf 1008916277358231624) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1008901980485500974) (lf 5839167571) (lf 5839167571)) (node (lf 17249001657) (lf 1130538758749208632) (lf 17249001657) (lf 17249001657))) (node (node (lf 99516339626131) (lf 13087653934) (lf 9076590809066900946982) (lf 99516339626131)) (node (lf 105565532881048) (lf 8265096191712208519192) (lf 105565532881048) (lf 105565532881048)) (node (lf 1827037) (lf 9371954913417183887446) (lf 1827037) (lf 1827037)) (node (lf 3277077) (lf 6493929528659879837704) (lf 3277077) (lf 3277077))) (node (node (lf 101165338624136) (lf 963869282075697204) (lf 1107993268392230980) (lf 101165338624136)) (node (lf 11806208975238779568176) (lf 9371909845535072895004) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990887) (lf 10403086356) (lf 1990887) (lf 1990887)) (node (lf 3457353) (lf 8560226075896518934540) (lf 3457353) (lf 3457353)))) (node (node (node (lf 13355786375) (lf 94568939913260) (lf 6789194535126662774806) (lf 13355786375)) (node (lf 97318390292621) (lf 810734804009386014) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 116561655005256) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449944113) (lf 90170356072484) (lf 7449944113) (lf 7449944113))) (node (node (lf 96217938927759) (lf 89620667088924) (lf 15839297604) (lf 96217938927759)) (node (lf 1089970077883973778) (lf 6420178589958019465240) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 12544308434414017740820) (lf 9371954891426951331886) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 25502318652) (lf 108862053744710) (lf 25502318652) (lf 25502318652))) (node (node (lf 7822230220957683957892) (lf 15033720928) (lf 9076626843361478115376) (lf 7822230220957683957892)) (node (lf 1564851) (lf 94568469331996) (lf 1564851) (lf 1564851)) (node (lf 15101304989) (lf 1130511267736879112) (lf 15101304989) (lf 15101304989)) (node (lf 3522847) (lf 17180983304) (lf 3522847) (lf 3522847))) (node (node (lf 990895282651873428) (lf 117660831105078) (lf 1153055658313941062) (lf 990895282651873428)) (node (lf 581699) (lf 7379472335485979164702) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1071941933398343700) (lf 6778560549) (lf 6778560549)) (node (lf 3211609) (lf 7674674275065304383502) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 108861583835156) (lf 1335431)) (node (lf 1400995) (lf 954873085252239432) (lf 1153055660595642472) (lf 1400995)) (node (lf 1630279) (lf 954849988058726430) (lf 1630279) (lf 1630279)) (node (lf 7986798631) (lf 140747891458070) (lf 7986798631) (lf 7986798631))) (node (node (lf 110511187370117) (lf 139647641436227) (lf 140753327276054) (lf 110511187370117)) (node (lf 61026184060967) (lf 954857688666898476) (lf 61026184060967) (lf 61026184060967)) (node (lf 14027415695) (lf 8264952087519248678956) (lf 14027415695) (lf 14027415695)) (node (lf 7852433461) (lf 1071947981182058534) (lf 7852433461) (lf 7852433461))) (node (node (lf 114910844559497) (lf 774708756708950046) (lf 16375513176) (lf 114910844559497)) (node (lf 134702322458773) (lf 7822194189957278826520) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038389123694614) (lf 963875879145439286) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 141304291655872) (lf 127553751547992) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 118208171532423) (lf 1144008871808360492) (lf 129754183958576) (lf 118208171532423)) (node (lf 499757) (lf 7895990175650529263644) (lf 499757) (lf 499757)) (node (lf 1843297) (lf 747682759690207244) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 8560181037701221892104) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 7305739396888977145876) (lf 2483200005)) (node (lf 10846928735012479320070) (lf 1144031966183538774) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729259987013) (lf 9371954882630858309662) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241481) (lf 13959299099) (lf 15638241481) (lf 15638241481))) (node (node (lf 24740957888517) (lf 107212584697880) (lf 15839051814) (lf 24740957888517)) (node (lf 131404458745999) (lf 1144013271063314484) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071978770662473870) (lf 8265105209906579554348) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114783987) (lf 1130537658700693552) (lf 17114783987) (lf 17114783987))) (node (node (lf 1220629) (lf 954849988058832926) (lf 1153012775078117412) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 864774695634255896) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332287332377) (lf 8265096213702441074752) (lf 53332287332377) (lf 53332287332377)) (node (lf 3211529) (lf 1099009161364930670) (lf 3211529) (lf 3211529))) (node (node (lf 48932092846101) (lf 1008901980485607470) (lf 1153052358839484472) (lf 48932092846101)) (node (lf 8523341879) (lf 7822284264148849655836) (lf 8523341879) (lf 8523341879)) (node (lf 942181) (lf 1130493675953225742) (lf 942181) (lf 942181)) (node (lf 3522881) (lf 1153056753664835592) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1543577607) (lf 89620399390744) (lf 108861718052886) (lf 1543577607)) (node (lf 11745452171) (lf 711654512695427100) (lf 11745452171) (lf 11745452171)) (node (lf 57729796874249) (lf 109963242962996) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960495) (lf 2097179) (lf 7449960495) (lf 7449960495))) (node (node (lf 774704907479523460) (lf 1144021517937393688) (lf 108863999754296) (lf 774704907479523460)) (node (lf 864788446912544912) (lf 1144037460319125600) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16309215443) (lf 7896071250339426730030) (lf 16309215443) (lf 16309215443)) (node (lf 16443580601) (lf 1130517868833275972) (lf 16443580601) (lf 16443580601))) (node (node (lf 99516339658901) (lf 1335350) (lf 891803991590617126) (lf 99516339658901)) (node (lf 499739) (lf 9371954879332323426328) (lf 499739) (lf 499739)) (node (lf 1810587) (lf 698139315229851656) (lf 1810587) (lf 1810587)) (node (lf 3326231) (lf 1062931984558505992) (lf 3326231) (lf 3326231))) (node (node (lf 1286299) (lf 1008913530995081268) (lf 140753327652932) (lf 1286299)) (node (lf 1441187619047669808) (lf 98966650126366) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925315) (lf 747682760227078164) (lf 1925315) (lf 1925315)) (node (lf 3457357) (lf 1062977064804352012) (lf 3457357) (lf 3457357)))) (node (node (node (lf 11208417415) (lf 10939924534) (lf 9076590800270807924758) (lf 11208417415)) (node (lf 130304007577765) (lf 954849992085504030) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044945627757707400) (lf 117661971955796) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202317522337840) (lf 1071946881670430756) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 10671480971) (lf 864776894858919964) (lf 114362497499206) (lf 10671480971)) (node (lf 64324987412517) (lf 7822131139562495524888) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510330671253) (lf 7379562419573154644020) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563640414) (lf 1071965573368102982) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 30238650343447) (lf 17047249022) (lf 882802289893998640) (lf 30238650343447)) (node (lf 1466539) (lf 105563585773596) (lf 1466539) (lf 1466539)) (node (lf 6510338135) (lf 1130517864806744072) (lf 6510338135) (lf 6510338135)) (node (lf 3309861) (lf 7305703361494888349704) (lf 3309861) (lf 3309861))) (node (node (lf 10551816850382935736334) (lf 139648916504630) (lf 140751447720016) (lf 10551816850382935736334)) (node (lf 1630403) (lf 9371720695450234617886) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 16845553686) (lf 15638241445) (lf 15638241445)) (node (lf 3391835) (lf 936826793724870670) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 1098956382189322254) (lf 155653)) (node (lf 855771350710796430) (lf 954868685058244672) (lf 140753327751248) (lf 855771350710796430)) (node (lf 6778691653) (lf 7822203200455068467230) (lf 6778691653) (lf 6778691653)) (node (lf 16443547813) (lf 1130500273559961622) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188963496369373188) (lf 109960827043907) (lf 882787996242837526) (lf 1188963496369373188)) (node (lf 6936768500368374268044) (lf 12080775220) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1925323) (lf 139653010145376) (lf 1925323) (lf 1925323)) (node (lf 7852679219) (lf 792724804284579878) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745353871) (lf 954848888547205148) (lf 17181491270) (lf 11745353871)) (node (lf 93091568025198314593337364) (lf 10200989720) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098995421161226388) (lf 7896107282434980642868) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358953199) (lf 1130538759688732742) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 47832446984211) (lf 864785697394393132) (lf 7674737344151785357360) (lf 47832446984211)) (node (lf 2056347) (lf 139648446742556) (lf 2056347) (lf 2056347)) (node (lf 8523603999) (lf 1071941932593037320) (lf 8523603999) (lf 8523603999)) (node (lf 3260711) (lf 9002803816279254106120) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3375473) (lf 134150351650836) (lf 1335443)) (node (lf 10773348923200854310916) (lf 1144024269602144328) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14430052551) (lf 7822284265248361283614) (lf 14430052551) (lf 14430052551)) (node (lf 15638257831) (lf 16845684774) (lf 15638257831) (lf 15638257831))) (node (node (lf 900803497552822404) (lf 878288798956634136) (lf 114360215797796) (lf 900803497552822404)) (node (lf 91277957943850287122169894) (lf 864786795630952494) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 16040730767) (lf 1008900880973873196) (lf 16040730767) (lf 16040730767)) (node (lf 16443547861) (lf 140748629696550) (lf 16443547861) (lf 16443547861))) (node (node (lf 936845489248256136) (lf 810737553727979550) (lf 135255500439656) (lf 936845489248256136)) (node (lf 9002857884217955877012) (lf 7084333434206809341976) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 1144024264971190326) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3227907) (lf 138004682096728) (lf 3227907) (lf 3227907))) (node (node (lf 963857191877664902) (lf 864786796906020910) (lf 1071986465498316848) (lf 963857191877664902)) (node (lf 12685058221) (lf 7822230220953321111580) (lf 12685058221) (lf 12685058221)) (node (lf 193520556818512) (lf 1130512367516958732) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277113) (lf 1062963870396186632) (lf 3277113) (lf 3277113)))) (node (node (node (lf 11074084997) (lf 3441021) (lf 1153030366190682132) (lf 11074084997)) (node (lf 127005338427527) (lf 711652313672171544) (lf 127005338427527) (lf 127005338427527)) (node (lf 57730333745223) (lf 109962706092076) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040943819) (lf 2056280) (lf 16040943819) (lf 16040943819))) (node (node (lf 86321394720907) (lf 900803493190197272) (lf 107763951239216) (lf 86321394720907)) (node (lf 8781505959783715618958) (lf 139647641436214) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6510223433) (lf 7896017207143898185774) (lf 6510223433) (lf 6510223433)) (node (lf 140204310421719) (lf 882806692436803640) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 46732801155093) (lf 1008913529518686238) (lf 1153049058962374692) (lf 46732801155093)) (node (lf 35737953558553) (lf 7379562404179991855128) (lf 35737953558553) (lf 35737953558553)) (node (lf 12691792317210438467608) (lf 7896161336625625464904) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178765) (lf 140753998405750) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 864790095440904244) (lf 936856480538820676) (lf 101715094462601)) (node (lf 12953575583) (lf 7896107269240841109532) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1130512367651176462) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162439) (lf 17181016076) (lf 3162439) (lf 3162439)))) (node (node (node (lf 4764852231) (lf 107212853870620) (lf 130851950936086) (lf 4764852231)) (node (lf 26941055082509) (lf 864776900026302492) (lf 26941055082509) (lf 26941055082509)) (node (lf 128106595147973) (lf 13422362678) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943791) (lf 792723704772952100) (lf 16040943791) (lf 16040943791))) (node (node (lf 1215997189164187654) (lf 13087506460) (lf 130854232637496) (lf 1215997189164187654)) (node (lf 105564995944592) (lf 702645108377616408) (lf 105564995944592) (lf 105564995944592)) (node (lf 64327403610181) (lf 8265042160611307880494) (lf 64327403610181) (lf 64327403610181)) (node (lf 140753999036600) (lf 1071964473856475204) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 99516339626117) (lf 13422362691) (lf 140748629147686) (lf 99516339626117)) (node (lf 417819) (lf 711654506655629340) (lf 417819) (lf 417819)) (node (lf 1728715) (lf 1130493675550572552) (lf 1728715) (lf 1728715)) (node (lf 3473693) (lf 107761266884616) (lf 3473693) (lf 3473693))) (node (node (lf 10478020865789331144716) (lf 105557613084726) (lf 1153035867104346182) (lf 10478020865789331144716)) (node (lf 141300197695665) (lf 117658348077086) (lf 141300197695665) (lf 141300197695665)) (node (lf 8929278100447367282850) (lf 882790749048438804) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3424597) (lf 130851414065166) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1106053) (lf 3473761) (lf 82473304375316) (lf 1106053)) (node (lf 8191210140077751713934) (lf 963877535526600768) (lf 134156257230936) (lf 8191210140077751713934)) (node (lf 117111478853765) (lf 7084360459103108497438) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 1130512368188047382) (lf 7449944167) (lf 7449944167))) (node (node (lf 1188989885655097350) (lf 116561319952468) (lf 936831191771381782) (lf 1188989885655097350)) (node (lf 8707709974640019669132) (lf 14228258900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436383245) (lf 7379481350381815316524) (lf 5436383245) (lf 5436383245)) (node (lf 16443662515) (lf 891803996086911014) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697059469) (lf 1008913529384468508) (lf 130855843250256) (lf 114908697059469)) (node (lf 103916265447589) (lf 123155503644696) (lf 103916265447589) (lf 103916265447589)) (node (lf 48934106488855) (lf 8265096207105371308084) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445881521099733975230) (lf 1044949473161969744) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84023517546404981246148614) (lf 954857689941966892) (lf 9002902917461288992816) (lf 84023517546404981246148614)) (node (lf 4362575917) (lf 7895981168451274506268) (lf 4362575917) (lf 4362575917)) (node (lf 15101321375) (lf 1130538755527983112) (lf 15101321375) (lf 15101321375)) (node (lf 3391789) (lf 7674728314962298044424) (lf 3391789) (lf 3391789)))) (node (node (node (lf 872488965) (lf 3277173) (lf 738671708655091732) (lf 872488965)) (node (lf 125906229502117) (lf 1008922877850550356) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503909063) (lf 7822320294045380313118) (lf 15503909063) (lf 15503909063)) (node (lf 16577781959) (lf 16845832248) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 774702703288090648) (lf 135250937036836) (lf 1006739467)) (node (lf 131403519221927) (lf 1008901983707070510) (lf 131403519221927) (lf 131403519221927)) (node (lf 14966907023) (lf 7896071249239915102252) (lf 14966907023) (lf 14966907023)) (node (lf 2023543) (lf 1130517867491098672) (lf 2023543) (lf 2023543))) (node (node (lf 82814444134824463330082835) (lf 107212987351070) (lf 2097388) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 8264925054926368129048) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348821) (lf 1144031961552699446) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 17181139032) (lf 3350935) (lf 3350935))) (node (node (lf 31337759301653) (lf 900815587818102830) (lf 1062957276547547192) (lf 31337759301653)) (node (lf 1564735) (lf 864776894657511452) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 1071941932861472780) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3506491) (lf 1107960283043397640) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 3359103) (lf 140747421188116) (lf 13221601413)) (node (lf 126455045701766) (lf 810731505474502680) (lf 126455045701766) (lf 126455045701766)) (node (lf 57729796874309) (lf 105564793733166) (lf 57729796874309) (lf 57729796874309)) (node (lf 130307833233580) (lf 2056428) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95117487743109) (lf 954870333587488792) (lf 127555160834096) (lf 95117487743109)) (node (lf 3288719405) (lf 1144019868133081152) (lf 3288719405) (lf 3288719405)) (node (lf 123709085524113) (lf 900815587817996334) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577896681) (lf 138001058037816) (lf 16577896681) (lf 16577896681))) (node (node (lf 86321931657363) (lf 11544059948) (lf 7674638259462424887334) (lf 86321931657363)) (node (lf 12953526453) (lf 9371810764144247308312) (lf 12953526453) (lf 12953526453)) (node (lf 778267) (lf 8265105231896812109908) (lf 778267) (lf 778267)) (node (lf 3244303) (lf 1153002877594271752) (lf 3244303) (lf 3244303))) (node (node (lf 101165338640532) (lf 900827139937992756) (lf 1153035866970128452) (lf 101165338640532)) (node (lf 17114325151) (lf 8265096193911231774748) (lf 17114325151) (lf 17114325151)) (node (lf 1876163) (lf 1044920335231418382) (lf 1876163) (lf 1876163)) (node (lf 3293511) (lf 882782498684698636) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9597689991) (lf 1335440) (lf 7305658333195195957270) (lf 9597689991)) (node (lf 11068316684945203691532) (lf 10604380190) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 128106595147913) (lf 116561118134336) (lf 128106595147913) (lf 128106595147913)) (node (lf 17114718383) (lf 1130511269615927332) (lf 17114718383) (lf 17114718383))) (node (node (lf 87420906365063) (lf 878297595318222876) (lf 114362363281476) (lf 87420906365063)) (node (lf 12148170899) (lf 9371648634557661675544) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486623812) (lf 9371900848231422787630) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056427) (lf 1130538759554515012) (lf 2056427) (lf 2056427))) (node (node (lf 7822122132367603810436) (lf 14362632278) (lf 828759094365454384) (lf 7822122132367603810436)) (node (lf 1548459) (lf 7895918118056491204636) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 828747552714588168) (lf 1663131) (lf 1663131)) (node (lf 3408159) (lf 127552476479496) (lf 3408159) (lf 3408159))) (node (node (lf 121506572181645) (lf 116559171977270) (lf 140750776631366) (lf 121506572181645)) (node (lf 1153027620231119024) (lf 6641602572536254922782) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047258149) (lf 936833944576983060) (lf 7047258149) (lf 7047258149)) (node (lf 3424599) (lf 7674593210272011567118) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1597573) (lf 3195235) (lf 96766955749396) (lf 1597573)) (node (lf 417827) (lf 1144019866924638272) (lf 140753998102616) (lf 417827)) (node (lf 1026930679425286276) (lf 8264952079822667284510) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449927751) (lf 1071941933532561430) (lf 7449927751) (lf 7449927751))) (node (node (lf 110511187370119) (lf 123154966773827) (lf 140747555405846) (lf 110511187370119)) (node (lf 26941189349391) (lf 783720902826508332) (lf 26941189349391) (lf 26941189349391)) (node (lf 182523896823820) (lf 9371729710346070769708) (lf 182523896823820) (lf 182523896823820)) (node (lf 9224480056519836713138) (lf 137999850078246) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97316510998665) (lf 10940039198) (lf 15570108504) (lf 97316510998665)) (node (lf 134702591025317) (lf 774702702415675416) (lf 134702591025317) (lf 134702591025317)) (node (lf 103366625961301253300994070) (lf 9371954894725486215220) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 17249067201) (lf 1098992668690514000) (lf 17249067201) (lf 17249067201))) (node (node (lf 118208171548823) (lf 1008900880973979692) (lf 1062963873080541232) (lf 118208171548823)) (node (lf 4094074909) (lf 7084333436405832597532) (lf 4094074909) (lf 4094074909)) (node (lf 2089183) (lf 698140415009931276) (lf 2089183) (lf 2089183)) (node (lf 3408175) (lf 1153029265873731592) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1409392645) (lf 3277175) (lf 7674638249566820237332) (lf 1409392645)) (node (lf 1026915284114751620) (lf 1008923970718318659) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 9371900839435329765406) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 13288128539) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 810731500307120152) (lf 107763280150566) (lf 13624270987)) (node (lf 131403384971407) (lf 900818891184865332) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071971074081079438) (lf 7896161321232462676012) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 13798732086116386258998) (lf 1130531061630828592) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 12013723795) (lf 900806791725080606) (lf 17181868148) (lf 12013723795)) (node (lf 65424633258007) (lf 7896017195049270280216) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348761) (lf 8265042170506912530496) (lf 53332287348761) (lf 53332287348761)) (node (lf 3514795) (lf 138004683128942) (lf 3514795) (lf 3514795))) (node (node (lf 48932092846103) (lf 963865983540813870) (lf 1062963873617412152) (lf 48932092846103)) (node (lf 8523358271) (lf 1008892084880850972) (lf 8523358271) (lf 8523358271)) (node (lf 140752589668560) (lf 698140415144149006) (lf 140752589668560) (lf 140752589668560)) (node (lf 3408193) (lf 1099008060578234376) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 96767089967126) (lf 7231862348606289805445)) (node (lf 11745468587) (lf 954846693550620696) (lf 11745468587) (lf 11745468587)) (node (lf 57729259970569) (lf 123156980039726) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906668716) (lf 16509747227) (lf 15906668716) (lf 15906668716))) (node (node (lf 774698310208405636) (lf 1008913529116033048) (lf 135251742343216) (lf 774698310208405636)) (node (lf 97318524526737) (lf 1144024266179592264) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 1144009971319881774) (lf 14430150867) (lf 14430150867)) (node (lf 16577798329) (lf 891820488761327684) (lf 16577798329) (lf 16577798329))) (node (node (lf 117108525670547) (lf 12080930868) (lf 1153018272770555942) (lf 117108525670547)) (node (lf 516157) (lf 9371900836136794882072) (lf 516157) (lf 516157)) (node (lf 1810643) (lf 138000520839195) (lf 1810643) (lf 1810643)) (node (lf 3162391) (lf 7305586267904576503816) (lf 3162391) (lf 3162391))) (node (node (lf 237595) (lf 963877534721294388) (lf 140750642413636) (lf 237595)) (node (lf 11806208975238779568176) (lf 9371954881531346681884) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1892547) (lf 16845537300) (lf 1892547) (lf 1892547)) (node (lf 3375437) (lf 1044912086343942156) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10134610055) (lf 94567664214060) (lf 7305703369191469744150) (lf 10134610055)) (node (lf 130303739125901) (lf 86871082713118) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 117661166649416) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449747505) (lf 137999715860516) (lf 7449747505) (lf 7449747505))) (node (node (lf 10671497359) (lf 85766403702812) (lf 134153572876356) (lf 10671497359)) (node (lf 1482805) (lf 6641539518842936737816) (lf 1482805) (lf 1482805)) (node (lf 134704470319301) (lf 864790088797044788) (lf 134704470319301) (lf 134704470319301)) (node (lf 3113020) (lf 138001997561926) (lf 3113020) (lf 3113020))) (node (node (lf 7822230220957885309060) (lf 15033172035) (lf 1153022671488221232) (lf 7822230220957885309060)) (node (lf 1564843) (lf 95667980976156) (lf 1564843) (lf 1564843)) (node (lf 14832803997) (lf 891797947497889800) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 1062939681140015112) (lf 3178789) (lf 3178789))) (node (node (lf 990895282651873420) (lf 123156241842230) (lf 1153056757825585222) (lf 990895282651873420)) (node (lf 614467) (lf 7822194193255813709854) (lf 614467) (lf 614467)) (node (lf 15906709733) (lf 1130537656821645332) (lf 15906709733) (lf 15906709733)) (node (lf 3277145) (lf 828740402667782158) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 114359142055956) (lf 1597575)) (node (lf 1466531) (lf 963880284506996808) (lf 1153056760107286632) (lf 1466531)) (node (lf 12027736550504451858498) (lf 963857187447685150) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 6912794663) (lf 140754333909014) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187435657) (lf 139651064135806) (lf 91270471270436) (lf 110511187435657)) (node (lf 61026184060943) (lf 1008900884195442732) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966988999) (lf 9371756731943835041836) (lf 14966988999) (lf 14966988999)) (node (lf 13724904574675183108148) (lf 1098969578946330662) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 792713258540826760) (lf 774706001822973982) (lf 16509747288) (lf 792713258540826760)) (node (lf 6936804533563976614036) (lf 7895981166252251250712) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 118211661586583) (lf 1008911876090232886) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 138004279394392) (lf 3162371) (lf 3162371))) (node (node (lf 711652314142883974) (lf 810743601377476654) (lf 1107982273275953200) (lf 711652314142883974)) (node (lf 499741) (lf 8264925057125391384604) (lf 499741) (lf 499741)) (node (lf 53332690018385) (lf 792718755963994124) (lf 53332690018385) (lf 53332690018385)) (node (lf 3359031) (lf 1062958372837965832) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 7674674278363839266836) (lf 4630683653)) (node (lf 10847144912193109418018) (lf 1144037461594194016) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 40136939708425) (lf 95669054717996) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108541542600) (lf 13959913552) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1946263557) (lf 864774695634100248) (lf 130853024677926) (lf 1946263557)) (node (lf 7010555477762724118670) (lf 105562780467254) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 9371909854331165917228) (lf 1712209) (lf 1712209)) (node (lf 16577880279) (lf 1107982275759226928) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496403) (lf 963857187447791646) (lf 1153030367264423972) (lf 15944596496403)) (node (lf 93696104730988573316399126) (lf 954846689523843096) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972287513) (lf 9371900858127027437632) (lf 48933972287513) (lf 48933972287513)) (node (lf 3227913) (lf 1108016360619688046) (lf 3227913) (lf 3227913))) (node (node (lf 48932092846089) (lf 1144009973803499566) (lf 7674737355146901635140) (lf 48932092846089)) (node (lf 4228243487) (lf 7896071240443822080028) (lf 4228243487) (lf 4228243487)) (node (lf 827459) (lf 747682759824424974) (lf 827459) (lf 827459)) (node (lf 3547567) (lf 114358605185036) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 83572547936280) (lf 114359276273686) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 10470162460) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 57730333745161) (lf 116560312827956) (lf 57730333745161) (lf 57730333745161)) (node (lf 7449927727) (lf 2097307) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 734173611149213724) (lf 114361557975096) (lf 1171471)) (node (lf 105564995961004) (lf 5829873772398985314328) (lf 105564995961004) (lf 105564995961004)) (node (lf 14430134419) (lf 8265006131814288850990) (lf 14430134419) (lf 14430134419)) (node (lf 17248886969) (lf 107762542116932) (lf 17248886969) (lf 17248886969))) (node (node (lf 117108525703317) (lf 548918) (lf 8560181054193896308774) (lf 117108525703317)) (node (lf 516147) (lf 86871887822876) (lf 516147) (lf 516147)) (node (lf 1827027) (lf 1130485978969063432) (lf 1827027) (lf 1827027)) (node (lf 3424537) (lf 1153003977105915912) (lf 3424537) (lf 3424537))) (node (node (lf 1302683) (lf 1144013272338382900) (lf 1153056757691367492) (lf 1302683)) (node (lf 1441187618913452080) (lf 10603642910) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 1925283) (lf 1130494775867523092) (lf 1925283) (lf 1925283)) (node (lf 3490125) (lf 675618015336906766) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13355901063) (lf 9664225334) (lf 1153018271696814102) (lf 13355901063)) (node (lf 103915728511117) (lf 1008893187614048286) (lf 103915728511117) (lf 103915728511117)) (node (lf 1044949476249747592) (lf 123159530176596) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 202317522141232) (lf 1130534359360454692) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 11745222795) (lf 878307490923020316) (lf 13288276038) (lf 11745222795)) (node (lf 31339638464533) (lf 7895918115857467949080) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 7896071253637961613364) (lf 134704470204565) (lf 134704470204565)) (node (lf 1720444884563640382) (lf 1130534361642156102) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 47830836387863) (lf 783720904101576748) (lf 8560172052492199690288) (lf 47830836387863)) (node (lf 1466523) (lf 109961632350236) (lf 1466523) (lf 1466523)) (node (lf 8523620447) (lf 85221278679048) (lf 8523620447) (lf 8523620447)) (node (lf 3326245) (lf 7674638242969750470664) (lf 3326245) (lf 3326245))) (node (node (lf 10551960982613777399830) (lf 139646432993334) (lf 1062977069367754832) (lf 10551960982613777399830)) (node (lf 1663171) (lf 6641611579735509680158) (lf 1663171) (lf 1663171)) (node (lf 16443613413) (lf 738675561106538518) (lf 16443613413) (lf 16443613413)) (node (lf 3440987) (lf 8781587005880947834894) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 548871) (lf 3375457) (lf 1107963581578280974) (lf 548871)) (node (lf 999886538786652302) (lf 954868679756505152) (lf 129757942186072) (lf 999886538786652302)) (node (lf 5704818693) (lf 7895990176750040891422) (lf 5704818693) (lf 5704818693)) (node (lf 15369543845) (lf 882790749182656534) (lf 15369543845) (lf 15369543845))) (node (node (lf 9740205143286557491204) (lf 109964250185800) (lf 1153029266813255702) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 1179702) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1663115) (lf 6641611587432091074604) (lf 1663115) (lf 1663115)) (node (lf 7986896947) (lf 1130500274633703462) (lf 7986896947) (lf 7986896947))) (node (node (lf 6420178585566483398790) (lf 963856087936163868) (lf 13959364688) (lf 6420178585566483398790)) (node (lf 101716973740197) (lf 109961363914776) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653250196) (lf 8265042163909842763828) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141304358887615) (lf 140750777180230) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 47830836371463) (lf 864785690951942188) (lf 891809489148756016) (lf 47830836371463)) (node (lf 9224227824150015983770) (lf 6420241642551826022428) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321431) (lf 1098963530357309448) (lf 15101321431) (lf 15101321431)) (node (lf 3309863) (lf 7305739390291907379208) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3408241) (lf 135249863294996) (lf 1597587)) (node (lf 10773348927598900822020) (lf 963886874261880899) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503794375) (lf 7896071241543333707806) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 11812429872) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803498022609030) (lf 10939990040) (lf 11006574628) (lf 900803498022609030)) (node (lf 91277957943850287122169870) (lf 900815592649981998) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13624729743) (lf 1144008871808253996) (lf 13624729743) (lf 13624729743)) (node (lf 16443547829) (lf 882802294390292528) (lf 16443547829) (lf 16443547829))) (node (node (lf 936845489248239752) (lf 810734798842003486) (lf 17181769832) (lf 936845489248239752)) (node (lf 9002857885867424645268) (lf 7379481339386699038744) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108003719927611542) (lf 963886874261880886) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3260675) (lf 138005084799064) (lf 3260675) (lf 3260675))) (node (node (lf 963857191810515078) (lf 864786790463569966) (lf 1099008063262588976) (lf 963857191810515078)) (node (lf 12685058205) (lf 7896017197248293535772) (lf 12685058205) (lf 12685058205)) (node (lf 193520556769360) (lf 936833944040112140) (lf 193520556769360) (lf 193520556769360)) (node (lf 3359035) (lf 1153035862943596552) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13221568645) (lf 3473789) (lf 936830092259754004) (lf 13221568645)) (node (lf 95668720124038) (lf 10201727000) (lf 95668720124038) (lf 95668720124038)) (node (lf 48933166964745) (lf 117659287601196) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943787) (lf 15570526312) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743115) (lf 900827138058944536) (lf 108863462883376) (lf 95117487743115)) (node (lf 8781505959233624260750) (lf 900825488254632000) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 15101206729) (lf 8264952088618760306734) (lf 15101206729) (lf 15101206729)) (node (lf 140204310323415) (lf 1130511270958104632) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 46732801187861) (lf 1144003926154002462) (lf 140753327390756) (lf 46732801187861)) (node (lf 35737953542169) (lf 7822284261949826400280) (lf 35737953542169) (lf 35737953542169)) (node (lf 12691792317210304249880) (lf 9371900862525073948744) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195149) (lf 140754334695542) (lf 3195149) (lf 3195149))) (node (node (lf 101715094446217) (lf 864790088998453300) (lf 8560226106682844512324) (lf 101715094446217)) (node (lf 17114341567) (lf 8265042150715703230492) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 936833944174329870) (lf 1892581) (lf 1892581)) (node (lf 3211591) (lf 1062946278478315532) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2617434119) (lf 89620802043934) (lf 135249997512726) (lf 2617434119)) (node (lf 11068316686594672508964) (lf 900805697045331996) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 110514274869385) (lf 15033172022) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 1130500274499485732) (lf 17114718439) (lf 17114718439))) (node (node (lf 87420906365067) (lf 774704902311346204) (lf 135252279214136) (lf 87420906365067)) (node (lf 1466419) (lf 7084252369413516525592) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 9371846805035894243374) (lf 48933972254741) (lf 48933972254741)) (node (lf 140753864818872) (lf 1098986071620747332) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 117108525670533) (lf 14228414548) (lf 1062977066549182502) (lf 117108525670533)) (node (lf 11584834534455200006170) (lf 7084261378811794538524) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056403) (lf 747682759421771784) (lf 2056403) (lf 2056403)) (node (lf 3490077) (lf 108860778528776) (lf 3490077) (lf 3490077))) (node (node (lf 1279055281468424212) (lf 107215269134390) (lf 1044943972181147718) (lf 1279055281468424212)) (node (lf 869299194305118384) (lf 123155906297886) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876069) (lf 1130511268542185492) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 135249460641806) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 6124994653782087483412) (lf 1138821)) (node (lf 303139) (lf 1008911876090257472) (lf 17181802584) (lf 303139)) (node (lf 125907571875973) (lf 7379508364282998194206) (lf 125907571875973) (lf 125907571875973)) (node (lf 7986815079) (lf 936833944711200790) (lf 7986815079) (lf 7986815079))) (node (node (lf 1188989885655097348) (lf 117658684096598) (lf 1153035863883120662) (lf 1188989885655097348)) (node (lf 8707709976289488437388) (lf 14362476630) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 182524299526212) (lf 7822203208151649861676) (lf 182524299526212) (lf 182524299526212)) (node (lf 16577880275) (lf 1130512369261789222) (lf 16577880275) (lf 16577880275))) (node (node (lf 97316511015049) (lf 1144003926019784732) (lf 134154378182736) (lf 97316511015049)) (node (lf 103916265447573) (lf 139648178307096) (lf 103916265447573) (lf 103916265447573)) (node (lf 65426915254295) (lf 9371900851529957670964) (lf 65426915254295) (lf 65426915254295)) (node (lf 9445881521099197104318) (lf 138004548681808) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 87421443301523) (lf 954857684640227372) (lf 9076689893756261417008) (lf 87421443301523)) (node (lf 4362575901) (lf 9371720694350722990108) (lf 4362575901) (lf 4362575901)) (node (lf 1827031) (lf 140747891343368) (lf 1827031) (lf 1827031)) (node (lf 3457325) (lf 882780299661443080) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3162487) (lf 8560027921910960783380) (lf 1409359877)) (node (lf 125905692565637) (lf 1144030864524427348) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430036103) (lf 8265042151815214858270) (lf 14430036103) (lf 14430036103)) (node (lf 16577781927) (lf 13153894427) (lf 16577781927) (lf 16577781927))) (node (node (lf 9597722763) (lf 783715955561054232) (lf 17181212708) (lf 9597722763)) (node (lf 131404458762415) (lf 1144009972528431150) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040648847) (lf 8265006130714777223212) (lf 16040648847) (lf 16040648847)) (node (lf 69826975031351) (lf 96767425839152) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10134659219) (lf 864777994168983582) (lf 135255903092846) (lf 10134659219)) (node (lf 65424767508519) (lf 9371729699350954491928) (lf 65424767508519) (lf 65424767508519)) (node (lf 48934106603593) (lf 1144037459110920246) (lf 48934106603593) (lf 48934106603593)) (node (lf 3416479) (lf 138004548878440) (lf 3416479) (lf 3416479))) (node (node (lf 48929945346069) (lf 900827139535339566) (lf 891813887195267128) (lf 48929945346069)) (node (lf 4362592311) (lf 900805692213346332) (lf 4362592311) (lf 4362592311)) (node (lf 123709958095056) (lf 1107970729880502284) (lf 123709958095056) (lf 123709958095056)) (node (lf 3522875) (lf 140746615881736) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 3383707) (lf 1062977065341222932) (lf 11074183301)) (node (lf 1035923583015338118) (lf 83572547829784) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120437257) (lf 109962840309806) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307833233580) (lf 15973179502) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 95118293082253) (lf 963853888912908312) (lf 15839133744) (lf 95118293082253)) (node (lf 4362477615) (lf 954873081829687368) (lf 4362477615) (lf 4362477615)) (node (lf 123159329702032) (lf 954858784151748654) (lf 123159329702032) (lf 123159329702032)) (node (lf 16577896633) (lf 138004548485176) (lf 16577896633) (lf 16577896633))) (node (node (lf 99516071190675) (lf 13087637548) (lf 1062946280223146022) (lf 99516071190675)) (node (lf 12416622745) (lf 8265042148516679974936) (lf 12416622745) (lf 12416622745)) (node (lf 680011) (lf 9371909876321398472788) (lf 680011) (lf 680011)) (node (lf 3293455) (lf 82472499068936) (lf 3293455) (lf 3293455))) (node (node (lf 828746454143238280) (lf 954862087988478004) (lf 1044942872669519940) (lf 828746454143238280)) (node (lf 1144019871287591070) (lf 9371900838335818137628) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1876131) (lf 1071941932995690510) (lf 1876131) (lf 1876131)) (node (lf 3342663) (lf 891789697939456012) (lf 3342663) (lf 3342663)))) (node (node (node (lf 10134560903) (lf 1179715) (lf 747680007421476886) (lf 10134560903)) (node (lf 11068316686594672459788) (lf 774706006990356510) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107132035269) (lf 123158187999296) (lf 128107132035269) (lf 128107132035269)) (node (lf 1144045712696983726) (lf 891802896575283236) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96216999387271) (lf 810737553593761820) (lf 13154058308) (lf 96216999387271)) (node (lf 16308936883) (lf 86871619387416) (lf 16308936883) (lf 16308936883)) (node (lf 12544182333624451366932) (lf 8265105211006091182126) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3113076) (lf 936857584546742342) (lf 3113076) (lf 3113076))) (node (node (lf 7822230220957885309074) (lf 14362001475) (lf 1062950678940811312) (lf 7822230220957885309074)) (node (lf 1548443) (lf 8264852999531353325596) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 1130504670667014152) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3440927) (lf 15838806024) (lf 3440927) (lf 3440927))) (node (node (lf 846763051944411276) (lf 116553870237750) (lf 1062977068696666182) (lf 846763051944411276)) (node (lf 1153027620096901296) (lf 774706000950558750) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7852564549) (lf 137998642118676) (lf 7852564549) (lf 7852564549)) (node (lf 3490135) (lf 747675609374965774) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 101165002326036) (lf 1138823)) (node (lf 1351843) (lf 1144021520621748288) (lf 1071986469256413288) (lf 1351843)) (node (lf 8412670170696942895236) (lf 9371756724247253647390) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449927719) (lf 1098963531296833558) (lf 7449927719) (lf 7449927719))) (node (node (lf 84122371432581) (lf 123158389719136) (lf 1062977065475440662) (lf 84122371432581)) (node (lf 61026184060971) (lf 810742500590780460) (lf 61026184060971) (lf 61026184060971)) (node (lf 182524299477004) (lf 7084360466799689891884) (lf 182524299477004) (lf 182524299477004)) (node (lf 2007157) (lf 1044926383417786406) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 10603749406) (lf 1933400) (lf 114908697043081)) (node (lf 134702591025301) (lf 7084324427007554584600) (lf 134702591025301) (lf 134702591025301)) (node (lf 103367511432038939215151126) (lf 900825483422728246) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 141304358772929) (lf 1130537660848177232) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 118207768879239) (lf 1008913530458210348) (lf 8781587024572645507120) (lf 118207768879239)) (node (lf 499765) (lf 7379481341585722294300) (lf 499765) (lf 499765)) (node (lf 1826975) (lf 10403020812) (lf 1826975) (lf 1826975)) (node (lf 3457327) (lf 7674737322161552801800) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2483134469) (lf 3342711) (lf 8560081965106489327636) (lf 2483134469)) (node (lf 1026919682161262724) (lf 1008923977362178134) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 8265105202209998159902) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 13288824902) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7453250302387237781643) (lf 89620398653464) (lf 114360350015526) (lf 7453250302387237781643)) (node (lf 131404458746023) (lf 954862086713409588) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978771065159822) (lf 8265096202707324796972) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 13798700558169410289718) (lf 138004548419632) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 14161207443) (lf 900827138461597726) (lf 17181884534) (lf 14161207443)) (node (lf 65424633159703) (lf 8264952076524132401176) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106505241) (lf 9371846814931498893376) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 138005085782132) (lf 3547567) (lf 3547567))) (node (node (lf 31337759285257) (lf 963877534318641198) (lf 129754720829496) (lf 31337759285257)) (node (lf 4228309039) (lf 1144000075715231772) (lf 4228309039) (lf 4228309039)) (node (lf 140752589652176) (lf 10403037198) (lf 140752589652176) (lf 140752589652176)) (node (lf 3440961) (lf 140753327161352) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1105927) (lf 3506559) (lf 101165136543766) (lf 1105927)) (node (lf 11611234443) (lf 963853892805378072) (lf 11611234443) (lf 11611234443)) (node (lf 57730333810761) (lf 12080037940) (lf 57730333810761) (lf 57730333810761)) (node (lf 1957999) (lf 16510050422) (lf 1957999) (lf 1957999))) (node (node (lf 774704907479523466) (lf 1144003925751349272) (lf 17181311024) (lf 774704907479523466)) (node (lf 106114751783057) (lf 1008922874427998292) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309199059) (lf 7379562416274619760686) (lf 16309199059) (lf 16309199059)) (node (lf 17248985321) (lf 1130512371275055172) (lf 17248985321) (lf 17248985321))) (node (node (lf 117110136283283) (lf 13087703092) (lf 882796792335859750) (lf 117110136283283)) (node (lf 499763) (lf 8265105198911463276568) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 698134917183275016) (lf 1810635) (lf 1810635)) (node (lf 3211543) (lf 7674521149379438624776) (lf 3211543) (lf 3211543))) (node (node (lf 253979) (lf 1008905283517022260) (lf 1062977068562448452) (lf 253979)) (node (lf 1441187619047702584) (lf 94568603549726) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1892515) (lf 738675560972320788) (lf 1892515) (lf 1892515)) (node (lf 3391821) (lf 129751768039436) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11208351879) (lf 95668451541038) (lf 792716003695263766) (lf 11208351879)) (node (lf 103915728511141) (lf 864777999537930270) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044949476249747652) (lf 123158724870216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7047094321) (lf 1044925283906158628) (lf 7047094321) (lf 7047094321))) (node (node (lf 11745239183) (lf 107212853133340) (lf 135253084520516) (lf 11745239183)) (node (lf 31339638579237) (lf 7084261376612771282968) (lf 31339638579237) (lf 31339638579237)) (node (lf 117112149942421) (lf 1008905279020384308) (lf 117112149942421) (lf 117112149942421)) (node (lf 25502318652) (lf 1044943975603830854) (lf 25502318652) (lf 25502318652))) (node (node (lf 1237015) (lf 15033983072) (lf 7305793455477668479024) (lf 1237015)) (node (lf 1564827) (lf 98966515908636) (lf 1564827) (lf 1564827)) (node (lf 123160135106716) (lf 1130512367248523272) (lf 123160135106716) (lf 123160135106716)) (node (lf 3195173) (lf 1153011673687425032) (lf 3195173) (lf 3195173))) (node (node (lf 8117414155484147122316) (lf 123151745310774) (lf 1044949469739286608) (lf 8117414155484147122316)) (node (lf 680003) (lf 7895981169550786134046) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 1130538756333289492) (lf 16443580645) (lf 16443580645)) (node (lf 3293529) (lf 882783598196326414) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 1204363) (lf 3309929) (lf 9932832788) (lf 1204363)) (node (lf 1351717) (lf 1008916274136809539) (lf 1351717) (lf 1351717)) (node (lf 12027664485213765386246) (lf 1008893184392478750) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 16040927463) (lf 11007123492) (lf 16040927463) (lf 16040927463))) (node (node (lf 684626317392527492) (lf 734172511369134104) (lf 96768029491236) (lf 684626317392527492)) (node (lf 25841409253391) (lf 1144008873016803372) (lf 25841409253391) (lf 25841409253391)) (node (lf 16040730823) (lf 864785690750533676) (lf 16040730823) (lf 16040730823)) (node (lf 16443662549) (lf 1130537658029604902) (lf 16443662549) (lf 16443662549))) (node (node (lf 936828446616682632) (lf 783715955963707422) (lf 2097240) (lf 936828446616682632)) (node (lf 9002857885867424759972) (lf 9371720692151699734552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 1144019866924613686) (lf 135804116066455) (lf 135804116066455)) (node (lf 3187075) (lf 15838412827) (lf 3187075) (lf 3187075))) (node (node (lf 7895918115861830975622) (lf 878300895061114926) (lf 140749300236336) (lf 7895918115861830975622)) (node (lf 12953559221) (lf 9371729701549977747484) (lf 12953559221) (lf 12953559221)) (node (lf 1585320401457315920) (lf 828747552983023628) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424567) (lf 1153030365385375752) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 828743701202665492) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1144037459110920259) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 48933703852103) (lf 98967589650476) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040960235) (lf 16846028880) (lf 16040960235) (lf 16040960235))) (node (node (lf 3020005381) (lf 864780748853870616) (lf 135251071254566) (lf 3020005381)) (node (lf 8781505959783715651750) (lf 109960827043894) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223433) (lf 9371954890327439704108) (lf 6510223433) (lf 6510223433)) (node (lf 17114783975) (lf 1130538758212337712) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004465171) (lf 963877533244899358) (lf 129753378652196) (lf 29139004465171)) (node (lf 1515577) (lf 963853888912801816) (lf 1515577) (lf 1515577)) (node (lf 53332287234073) (lf 8265105220901695832128) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260681) (lf 1130538762373087342) (lf 3260681) (lf 3260681))) (node (node (lf 10330573028832560988180) (lf 1144009971319988270) (lf 891820484265033796) (lf 10330573028832560988180)) (node (lf 8523341871) (lf 8265006121918684200988) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 792718756098211854) (lf 942183) (lf 942183)) (node (lf 3195205) (lf 9395961868) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 107212585435160) (lf 10067050518) (lf 4764803079)) (node (lf 1417261) (lf 774704907478728732) (lf 1417261) (lf 1417261)) (node (lf 99135754527527676485877828) (lf 123157382692916) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523735087) (lf 2097403) (lf 8523735087) (lf 8523735087))) (node (node (lf 25840603750411) (lf 711654507528044572) (lf 12348751928) (lf 25840603750411)) (node (lf 97318457409680) (lf 6346382606463792283672) (lf 97318457409680) (lf 97318457409680)) (node (lf 16309182611) (lf 9371810776238875213870) (lf 16309182611) (lf 16309182611)) (node (lf 140753999134952) (lf 138001863344196) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 99516071190661) (lf 1597494) (lf 936839987864404006) (lf 99516071190661)) (node (lf 516139) (lf 6346391615862070296604) (lf 516139) (lf 516139)) (node (lf 1827019) (lf 10402988040) (lf 1827019) (lf 1827019)) (node (lf 3375389) (lf 91268592222216) (lf 3375389) (lf 3375389))) (node (node (lf 1269907) (lf 1144013269854871604) (lf 936857580050448454) (lf 1269907)) (node (lf 141300197744825) (lf 105563719991326) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990851) (lf 792718756500865044) (lf 1990851) (lf 1990851)) (node (lf 3539277) (lf 91268994875406) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13356032135) (lf 13087408182) (lf 7305739397988488773654) (lf 13356032135)) (node (lf 130304007577741) (lf 1144001176435408926) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 139652204838996) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1657385142991847472) (lf 1098968479434702884) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 96217938911367) (lf 900805692213452828) (lf 127556637229126) (lf 96217938911367)) (node (lf 64325255864357) (lf 8264852997332330070040) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 8265006135112823734324) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884563509310) (lf 1098987171132375110) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 47832447000599) (lf 810742501865848876) (lf 1062957276010676272) (lf 47832447000599)) (node (lf 2056371) (lf 116558702215196) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 137997836812296) (lf 6510338079) (lf 6510338079)) (node (lf 3162407) (lf 792708307113869320) (lf 3162407) (lf 3162407))) (node (node (lf 10551960982613777399822) (lf 139651063988278) (lf 1153049061915164752) (lf 10551960982613777399822)) (node (lf 1728707) (lf 783713200205316126) (lf 1728707) (lf 1728707)) (node (lf 15906676933) (lf 1130493676490096662) (lf 15906676933) (lf 15906676933)) (node (lf 3473755) (lf 9002947934765865107470) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p38023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcdc41953a58c32144421153a3a6ea017c9d0c81f273f022c3a0c8050e814e7603780a4a73718b40398432a7330104084935ca5f7083c97d483384224e4a3c1c7830e9b20cc3a65397802200340ce5395842208fc997808aa727184c0338240a7231e149c7c8230eb14e3626592fc864f1b040d04323864e0dac191538b83ae15f41e086ff246607f29c4c58f084a14829c3c571270b161c2d7528980fe4a229c1c1950b2614929c0c15d0aea140a9bfc5890b654df62e286b3102a20f4418529187964a4280bc041013e005c06a41a5834a405c0dc90de834b06dc0de901e8343069400c81a0a6f7085c0258230a5df0ecc2bf92ee8cab04bc0b546518ae216ba2e4c6550b9219429bcc8470f1f20ac3c75377897212c405a8106a6eb184431b537389ee15ba9b8c63f0cdd082e1b783690b1a082a9b7c0fb00514db6097819ea6d7171c2e4866ea6d31c642da53678ac212ca922d245054d20863d88820a6cb17fc93b471f8c2601ac31b871f10354d8e0978170a6c302bc083535f8b1e15ba9aec0af01a94c361b3930d107d4d3e0aa934e849f0864317824ea5d30f0c97445b78aa616da9adc5890b5e16de2ab84b088330fe42b884188413165c10445b58b6e154c2da53598ae64bf29abc8590f5f0d9c3de87aea6ab0cec9a9c8530f3f20e43cf535187f2180c20c857509fa0f729a7c57507b94a4e1e4929283eb076c0fa47078e0e0f0c337534d8b1a16ba9a5c0af01a54d260f081db01a5135e26b8694a68f086c12b8028a68b1c14337532380be4c8a9a1c32f04814d061e183e6a67f1ce438fc71f0f8a108299ec01b0bc94cee30e842187e6108299cc2af0e0e19ba99bc3f300d6108a416c779104620b299ac36f07020a12999c05102d94cc610c862b0bc94cbe9258738a65b1624259532b8c5601c4125532981121dde3bb9327907a1cea992d24b10354c8e1f984212643022498fc7c510761ce298ec25505794c6e76882fd1be94c6603684b2a62f13b498ac8450fcb20e43f253138cda041c2595311808e105a987c20f006e17b4114530d909e1e9a420c3b107a91cbe420872f1012168a985c38f07ad4c261c886f0a60f0fcc20e530590761f12981c32f18c908961078224a60301b403984b294af295c527818914894bfe1cb86f08d171bac34552fd8b1216ba345c68b0add4bee17e85ed0076089a3d0c5eb08a218da3bfc3490efe20ec3d052f9825e05b206dc599079a1c3a06bc0d7001e036a977d2ef0b454bde0eb83b902f607f297ac3c70dd21aec38a870c8feb0ec43fa52f387361bd2978c5a525df0f64976c80f10221ee2975c1dd04114b962c592e4a5d3095416982c2a5cf14e42cf52e58dd21c5c1f7c3c70e1d079e0ea85a309d2079a0bac4850dda1654330870f06ea19220b7c16f002205d21f6c217008a181418a823681530fbc1b483ec814f02a400680a6a5c701bc05352e180a2104a391c4dd0942148a390c00b0e461c8296fc5a525bb1c0496dd231100d4b66169926c8ebb20e43ae52d787961c4296ac5f908214b4e2fd863ca5a317b411252cf84320932966c4f509f215ba965c2190c4a092a964c3fb08d2188c21947f587220f623d1d2b30f451ca639487f50a854b1e09781a28e231ba438847a590461e92123c219048d4b161fc8418a5870fe410b805300514b062718542a57f17fc20852bd8bfe106295cd2b90c6d4aee24c849d0a3a15ba6e8cdd11b9e15ba95cd2b310394ade303805308291f0640287c0a56b1fcc959c83d0eed4ac609883868efb013c18d81708e5b1cb43be40b783c202da3f7c8230fe91dae3f7876aa55f128424f82c28e6f1dcc2d2873710254ab61b682c2a557007c0d3529ba5361daa954c65705854a9e374824f0c5618bc38852a58c5e0932951c219049d4a8609a819ca53f04bc0ce52278ae6489a94ec3a903e54a6e4278806a533059c0aa802882c305440b08028a52f3aac2508ea883e715d40f95295a5061692949c59703ba041410552918dd21654336870ea51f0864318824ea51b0e8c1f5527f83b649fa3a9c8230ea54a2e41e87bea51318c41265287900e1fa642787e8a50b1d84404478d90861e32941d23910114a063f487ef909e20fa3f6c8110fdd1cc639887eca4ff0e8c0fa527d8f8220143bd527b8a861efc41e87f28e171ba438552798f7e20f440e52778c7e193293ac8250cf949ce3cd88391089213612a82be90531cd44244825909a213c41247338e6620a2938c3990de949be918883ea4db0e841f3522f869648ba935c21b043a0e1a934c2550515499e0e5830903a1499692a83d6a4c71ed43b0c8430ec1498692a83d4a4bf0ff41ff856ea4bb134c28b4827904e1a0292dc13b0d2e140a92cc255074a0e1a92bc1d503cd495691c87b4a4a70e9c0ad83dca4a3058c0e9524f8c06105a926c775249720ec3bf5249a4520f6a923c85907aa1eee39b87baa48b1c0442a879790561e5a3c9c84f0f25490e0978028a4830774105523f89aa140a91ec67d24771bd4413c8272473210c42052378f6648d6427876aa467215c3b8c8110ee148c6427884ca45f0e7c1f3522d874a0a1a915c3d92453213442787b2a44f0ea40fa47358e6a1d9a0f9c1db02ba07ca1eec1db03e50f6e1ee835507b548960ea838f03cd488e0eb857f076607f2910c345075e0f6a90fc4850961) (ReplayFast.packedGroup 6 0x51d603781a2a82f018ca0b54738c2608faa38c629086551be37386890dc951960329464a85350a499d546d8bfe1052a35c55d0aca12caa34c0c50051519e38c80a8a8cb4cec30e82992851518e4289461a47249c2a2fc58d248151762b983a703e9516e38985b4a88715cc0f8478381ca1e0c11f543b8aba140aa14c7cf0f1208faa09d2fd0b1251129ebc4b5278f0ab49dbc62b25454eae2cb83cd24814e963a9800aa747165c92053958dae02a29c9c63108654b7e3118432a5a34bf42c4943aa54f497ca14484f87f24f5a421c05d272920f622493a2907718549e3483980d64eda41ac219254d20ae1cd826a904701b49c94817888a504a408c059282d203e30f863c900b0cbc96f480380ba4f22400c3f927551ffe1f993a48ffb083c96841fb83ae07ea0ffc1d703fd088e10782228453083c1144221841e0882113c20f044d07a60ea81e883cb07540f2420183ae08020fec1d703f9090e10882428477084411d442387e6108a11fc211047d08f6108823c8f7b1144a2147738f7a1dca3b4c7bd0ed11e6640887988fbb204440747b190221f723a1c7b10e851cae402872a8fef20143fb47cd900a1f323a7c8050e9d1f6e41587da8fa720ac3e9479b90721e6a3a8c8430ea11c9e4218726825b210c09647d790861f5a3d4c84f0f511e76427879c8ff7208c41a42eb907a0baa3a3c83d0e8d1c7641d871c8b8b205c2e24551900615423fcc7fd0aa11eae3ff85508f531fe42a84799900215423a8c7fb0aa10d9e3d583668e4f1ea41b342eb8f320baa096c7510259002e393800a8e4b1c94005471d8e3a002a395c72b00154fd60ed93f4a7c701949f154598ae64d329cdc3fb27354f7622393dca657086499544d78dd6135a99dc06b26754b861fc92e0a5b30f0c96c43ef8dd20fba95fc3f9257d4af61fc92bca5ab0fe496a545780f64b3a913c1db244d04e60ef81388d2b1bac34a425d84360972384c6e90e111c36374870c8e1f1ba43874249843209220f7c1db03dd07c60ed81f083ef076c0fb4237842e08da119c217046508d610b823488270fe420946498dda1922219c3fb08650bce10e82f289c30ffc2704231842e08c2103c1dd040d08360ee820c840b07741025455873a1bca20ac3f9082910461fc8410a8a701ec952540b8b2a502aa02c62d2809514603d93caa7cf01dc9f340db8dd2036a947c07f251d4ade1fc92b6849700a42ea824a883b18441f993b30839513e26a8520a89b063c014544b81ce00a2a19c4512865512603781c501494b8e0e292e28483184c108942f0481511e03882190556092a147c4870add0a26144836d051d51162ab84b6a727043c04f539180ce0844a04939127254ea622893a8a88700f49d4544181ee048aa1fc60f285e4e9aa1ec5532877155c25947ad8bfe4fb23b3c76706ce20443d6543980e2093610c862b049950de17a8170a86b01c495247898f621e2296bc59125ad50ce01e87a124f24ea2a18c071014950be9928636a85b0a4407252a584324a923f1c8430fc54ea61f885eb275150ae2858c749043017431b8821283950661f99418a8531a2c2b7813709c14dce2ca856e89f713ec9b9542784220a8c11f440987e21022a12c21104814fbe108861327dd4f1e10893e305464f1aa11c611267d508603d824ea83f1844210541d805e06e4045541b81fa00a2a0cc50d08454ebe10893aea82f184c9e45415816215baa09c5e926e95046320856ea81f17f4a06c63f0c9520864108742a81719b496b5409825206bc0c653fb838e4feaa03d32f010920663c485c50f622062256c4ad0add50161fd807d0a3e10ca9ebc05108294b7e02e93d6897315f496f44b5896a157c25c474990761d223d3c84f0f4e0d9a3acc75910461cfaa01c3a506494f2610893c8a8034f3404353b78a1a4eda3adc7b10eb54ffe2fa9276a79b1d0c3d887cf083f0fcc20f53b787e618749db832d27994ff602180a0a78701ac9e193cca513086494453d78c36023c34186b727ae1e22283c1c10149141628285550a0d4fae03593eaa7874f0c3c453fb8086029220bc3f9082d4ede9db8422a7f310849fbc0e50e9a1f229fac57503e14f162b2855f0a411efe3df883d00d64f129f9c36d05791d5641d8754a7e30cc435b53ef865a09029f6c3f9009a10529f5d3c1276e023a3f9c05f2685023e108808e8a8f1efc273883d0fe6151a9f4c31702dd08261049360a7cf0aac96553e58baa175c01453b7a76e1f329ddc3fb0bea013423284148f8b4eec3e253e38c2a10829f0c05f08414f7e35d85e4a7bb017c9e053db8b724c8a9ecc4650c794f5e3d88836902b20f440a85c4905f20ec41753c58f8e4cea9a1d3c5010d023e30d9342811b0234000808ea7ab070c96353d38c3a4c8a993c7610ed91ae625781248d6b4c9c3df45bf8d7216fc35a53d180664c429e7c2110c360cdc12053cd8422187412053cb8c4a4b3a9e4c299047d4f1e3e693b7047d4f163a193c38f621f3c99d53c187e618642858422a77f0ab496553bd879a16649754833903e18da3bfc77f10654eee41d8739011509f613e8273070d4ee694587c6a76f20143c353b58bb219ba9d9c63727634c1440d53af853608fa988c3f10bde1394204452987f6119c98845278a4e157429453ad89aa14929d5c6890c0617929d4c4e70811493e1fc924ea74f)) (q (ReplayFast.packedGroup 6 0xfa2b16c2d7245d58ae12982cd04d558a62c587130b61589e17496258d3649cab11d23925e558362b987130b165832b10c7e509e158062439600ac3f1a5ca2a561d876a1bfab0dc0f70579519e1a89466ac330e5cb0bc69b0de558563f68516ac27197c91e5611839a0104a77560f8752033c0f7814d02b2560c2ab809100524d1caf2810f016d583626585b2ac0b0334b02560b84aa0b5407b866d07960b0ab04c0f72825581e32f8700ac0b031c01456038e265752b00c0eb016d57fe2ff8416abfb1e6442455fb87aa57e692a86f4ab0f561c2475353867620969a986fe8cf3209433c55f78ae6489c1ee8049019205340145273872e49cc37955f58c061052af9c62b049157be1d495eeabe3136409c47e78ed21f9aaf7c5732b0557b61a883e6abcb033c0f795e5051557aeaf18284abd315ccae455e7878e1c541d0835107d1579614281592bc7180411b55e1873a1bd2acfc3a105a6567aaefc4d50a45577621685e4abb71a5c19055d9819e07baaebc3510151575626585b4a6ff132c9bf55d382760c8aae8c1630641573e2b8938cab9b197c93a557b8b9655eaae5c5730e3257262c485b0ab8f21243ee859eab8b03dc97455c3878e570638a83eaab7f01f494f5275a4ea1c02aded37904cd568e35782e92b45562e1e4958aab770f0437f923303fd56e60a09256a4e749cc18255b786f60a1aadac375050d56ce1e3871707d556c69379454ab5f152c24955ad82d20f72ad5c7ed0e0556a693786f2ab4f1e6442b55a58fca13b2ad1d3570e05568616b959f87860faaacec3c30585566e35786feab331c64ac4559785d21e9aacac2fb04d9564e2c385b0ab2354ac247558f87260304ac6c14703c9562e079945eab1315c42d847ed8fda215aac3c7b11091561642387db0925560e06781f4ab030a14abfc2590c9555f6028946caaf717643255579809e08c2836c57324fd3de62b981f49ea341b47bc806b00d23d427bcd06d1ef2019c7aa506d80b6017402f906ca63f0174223861d01164c7c21155778be65432abac1bb09ce00f493d8408aae717ec0228234a8ff11b4a3f5571aa460bfc3d1556f80b20212ab6c1b72a161ddc046527d807e548c93e9310909f17e4427524380ea490aab5c61d047d55a6994950caacf1d04046413182620bcaab2c5ed00621cec39c92b324961ff411394730f2f0e4c1298796aac700c49949544aac306f404647978c260174a39942505d20d9e1db82a70f2e0d9aaafc02f283a1ad49d454a189d65282a69c07729a555763098636aab702b411d955981c6060439055578f4e1e2c1355555805e114ca7a5553809608d2378c7a7107e1bc2119c605046555461f08386aa9f0bf411053d98bf24f62a9bc6072a6d55362f88303010a1ddc1135529809e54a2a1bc5f3286d552e09280d68d1b1a341795549809e181418d8236aa8f1fac28942b7809a104a159c2b7056555162f6950caa87181c02992c4aa8300b4991425d8c8e0972a9fc033011554f6016953b80b20222a9cc315046d54de0298416a9ab535411348338e8220caa9ac2a328e554ce23193ecaa6317cc112825f26b954be2fc846f27d952060289480aa5b00cc991552b8fb61eaa256c5f92a25129e25384aca75f185c9d755298bf6549e1898236aa470bfca9155178c2e00b4a8b552590961bdaa91c5f1044d5486237863caa3f188c31e47a38f460d22a6ad4d5029553b627394ecaa3b185c11f551b865a3192a8cc61700ba545e1518089265e08faa8ac6250491544e2328414aa2300b4a87c0590f8a4f8aa83c0632a0d543601b82650449542e01e82fd044d5426033832d2849541e056949aaa0b181411b54f9807e10eca7c8226a9af535c40e55038aa61492a80c3a524d153fe0c88138a9fb01c49e554fb8bf608d2a7cd2b3103a4dd29afc4d526bd53de2ae85ae8e5b00fc2f994f505fa1f0c3968226a9eb139c20454f38d521412a78c1c1013d53be03780a2a9db17cc112927d081153ae3038236a9d30e841f394e786ea0a2aa72d3570df9538e23a863ca9c3011c23880a2a9bf181c11a4729a832143439487caa9bb01bc0e2809ea5734bec2f692b8a9b7011c05154d98b1e1482a6bd2b3044d53563a98778a953011c23980a2a897184ca545437807e102411384e3286d50a630e806b053650a29b6c12f28964db2a69c2b9276d52e6a5c9306a83301a4a0c54d18b461d4440453f780ca4f8c14e93f6a99f214438042b385660e1aa66c1390051532e2b1856d096553262fa940ca7af01c49eb54c789fa4b12a62c41b0969530e2e8864aa9830f141f554bf8aba140280bc27f202d52f617a8352a9770f9417154b98fde1f2a121c78704854fbe03393eea96f09fc2e445478a8e1ef29c8c3370a1e4e42a5ac5710a0152ce2cd871aa96306d4198850f167d52be982933aa95b184421085eb276552ae2cc9240a95317ac31b54a78bd60902a52c1570271528e2f48636a94317bc204549f960e31d40be8be08e4b1c94072549d808e522aa4dc2990f05526603980a4a92f0e8c1ee5495878a0812a49c32d2785524605880d2a91f0bb409c548d8082028aa45c5f908291c963a68724a913157c2d75487855a4caaa42c4150826180c28154838b1a081aa40c4fd249d51fe03992dea8fb1664106547b9cde39c42b754798b2e081aa3bc5f50c79) (q (ReplayFast.packedGroup 6 0x17d4b6b82852642355c6ad96e91aea36141c083770c7a10d47158d592db64b3c15f4d5b9b0a07840ef92c307020ddc31286230c424f946b382bf009e0a6c6ad8d8b1aea35c42b1855b0ad235f4290850109ce142c6745321a6424a942b685632dc2188c25d56e1a6424a9472585f52dd25b82b75cd9b1d363a347158dbcadd311a431e53219c964c84b73c4352dcb17d4a61863ca7c300b40198da0a64312840f081df06de0e04b6b828525864a947188e370066017c9908e4f094238dc30a93e0adc738c421e8e36adc315b42b184baadbf5b7c16782cd15315b7e54a82d115495b7630a9322adb707840ee96d98992041ab6bc5c91c954fde16192a2a54b392c31f92a527ee55862fa864ca7f300c40168d98a7ef0c5c72353e98a1235b29dbc8930a5a2232952ce4b0c7e0dbc1c082851e2b180432543179c960e040ef836f03c20c5c78a92a526624b0c1429364a663127c99884550892376a998cd75087635c2952ce4b1e2a18fc18b838103be0dbc0f08f3d0bfe4b0c7a0c2850ca53cf679e845508b63b6279ecd79089a35c278ac3171c4e3cf422e8f149e7b389c3398d849b9f19cc77243179b9e389c18b8f158ce63c8a781c0591b913bfe3398efa9b9f357c7138f031b9e3c5477f84a5093e370c05680592a7a1ce49258749102203947468291276d3bfe6af8f031b9e3bfc78ac1e103be4b0c6d08f3b1e2a36b279dc6731c4d3c560198f149b9f3c0c7138d5f0ce6373c6cc8dad00623c5624f96af1b453c1e9b28da09b9f389c3398f031abe00b46e7849f1c9d3c0e71386771c79373eb57856d0ac6156c2b4947b2ac619cc02e80591df6373c7464eff805a5aba752c08900be38da74ec56d0ac612c2715c0ad27ed385e25781209b0f01949fc43179c4e077c0f083171b0e355c6b892c31ac6551433992b31b0a20740f081df2586358c2f693751dfd361e6c38e309bb7127c76a4d879c4e392c1c081df06de076c0f092c3050a361c6cc85ed0062376c40e881f25661d04113808d05ea06a40d981b91b2a364c02886549bb707840ef92c31b3217b433993750cee36b46d1849f1b4d361e2ff8d8703c2077c96185ff0ce649dc73d4d87aa8a558c339877b00be1d0433b864f1b0e18fc77d43179c4e0c5c7254d6d80be108a18bc3170e761d04945881f1d4a1e8218bcd6d1e0617ac18b928b103a19cc3d093750cee184c6c38da31df63a34a9e8dcfa9a6370a6c3cd871b4e3c44a9e84af1b8d361e24f84a11b5a54f46e74317806617ac3de84092622138c715808d011206a418b805d03b63a749f48dda862f076c0ee808d011206a40d9805f1b0e58f40b783171c2d361e9448de89adb3c0c6ab8d6d1b0e183c3098d8b254a359a6c3c0390bd6077c0ed8637286620746ad928b25661024988957709c6361c6b18317009e05ca781c5eb03be076c78186372866207440f928b25661d04ab08d571ab600e4abb84092622358c2718d87009e0c6c0b94f038c1a1844783873b1e06558477fcd750cee3bfa783d28b1d493c0eab08d849d4b184c308860f0c1a19dcb6b8ea51b0a35d477fc49f1af13a969e88eff1d4a3cec24f8f149d4b17f4752940d1e793a962fe86890d963d04752863f26613bfe7818eff1e0d5b5e1fd8d751e063c1c9e88eff8d963bfab6ac4c9024d5b4e1fc83fb08f51ffe3e287feada317ac2f68ea700a63992b67c60f0c6d5b3602f96c8ad97142c51456c9837a022a9f2c1df03c24f92b63c5d10ca55b16312863cad870cbc62b56c19c6e10ec72356bf88b612bc77b56bd808a387ab5dc4a11e215a5e2bf9696ad6307840ee96b08497086412556b9ad720a7414c8e9aad7315b42b1855b0ad236f414d8dd0ad6f3a2414c8dc0ad6b4cbc04456b387660f5ab58c111020d5abe3089322ad5b03040f456ab8bfe17f427f56a9a4ca1bd2b53c6ed0c8a15bab52c21b04320af2b51c575016a02bc2b7837103e95a860cc819b00515a7e2bd857d1a815a762c98195040d5a6e2c9819525d55a662b2855f0a495a5e0ff826fa536168a134c26f06b209a2b4ad231246a0f04b2681ff0cae037425d569389aa163c21293890a464e2e356817727155a462be857f18555a3e34d86f7262a134c29884f0ad1b0b34b45c65f234958e61e09638ad131654386568782b60c8ab3ac38d059659d2b42c5fd0c9a5a0e2ec86aa8913153c24484eead03163c21784baacff0f2c162c6c10b221c32160c2c506ea0b02b3ec58f03221492b3dc15d27e959161d39644acf31b04a055677ab8e4bcab3ac25304d559ce05c811eace357f437a566f82ee0374100566d82ba1402b35c19703a159a62b99252accf214c37f5665878e1c5cb2b5663817207bab30c4dd0271597e1e182deacbb010c051565b8e32564ab2cc3c307460d44b2c562f86a258bab2cc71907d1595e1cf834b07d1595603b8246aca70b341299651818209aab10d6211089593e32f964d87821614380564b8b1616c2b24c487016d591e1e182d707cd59160ad81eea4eb130c93a56438c0208d2aedc13b2bb558b61e1962cac830e64ac7869b2a4b1da4a9253b58ba64ed2b1fc5732719555e1299556ac7b01ec94f55cd859a5732b1dc39f07d158e69198200a553037495456378f4e1e2c133537f8ae64dfab1ac34d07d158ce2b89592ac631c5494844938926152c2cf562f8746) (ReplayFast.packedGroup 6 0x22439c93050c22108c1f987490e76083c75e8dbf1b3a380c05687210306038a75ec6111c96558ca968f069cdf3bdc7548ee10ffa39ba75cd3352d7a398477b84551daa4d9477f4e618892111c78d4d819b724f8c73d4d5bad7a3aa47598eb90c1a4c8a540cc3d27f22a04b5e8ea92d5e3aca540c0831ab64cd4041811d150130f6126808307020ddc03f8079057a545c99a8c3d02423af45418a81859a2a0261ec24d00fe545c1bb807907020af402b800d1c96127c6c58c3d1d2e39847428d9b1b023a226c5c46328d930f61268057187a3ae47988e7b1b5a3b946c0c4552ac530f69fc9335049a015cb8787870e82022476182a3187a5c546c084551b155c5675984551d4d5c3e30b93af047e0a8c6df56ed88c64ada761cdcd08aa37026d3cdc71c1e369c7488d97005a02b414c96ec9b2f54f46cb4ebd86ee093403c838100fe0af403e8e4b1d0a36fc7598d9d1c063aac016845b2a3254f475c87390c7e18a492593a71d7a19bc3828ec2aa2f093403c80832e1e3acca8b8eab2d62116cb8a55179b3a093403c8dbf00fe3a1402b97172a2e127c75c5717886a115495b8ea6a52b4a5437a5713a5061bd2b87c24d00f201fc041970f2ac25ae4b89971580f210a424f812115155c4eb5c845b093e5c4674882991b8d5c3e1bb824d00f20e0403f82bd0106356ab75d6eb1d095c361a781a0ae1710a423c570580965c12960c5ff07f239cc22e82190ada077c2b1855b0ad2078402896f3005251ec03d86111bfa06cc28694190f961fbc96092c4a85b50b4947570981ee047ab83c62528ed5c16300828104695c0e23b80a2ae031b3c29256ff8212043c12656fd808a590ab7dc5f52a3d5be60ef81e10bb6177401453018ada158c980564384f6590a35ac6b5283954e63029538a9ab17c418194d4addb5bb439c423b853206c4196956f265e08eab7bd24d04495bd61c0836f03b6078406980d700960a1a210c43d0841523608b948cade7077c0f0821900fe00a2b78c5f3007e4ca69948224addf011414647838546185c3c156ed84221d24925823f0476038c2e081810e395ba62c281fead7f110cb5f56e19d563c449d78e90ad8348dc1eb56bd9d66112475456b78f6a0f4ab58c56d0ac612da9d2c5f5101d052e9d2814aad1f201c2d04d598d82148218bc1b30a1a4c7a126ce4b062e09349d48d58a937184ca8353e580c6526a9d4c5ff008e11c420a4d59849a0c5c713838106de0ddc6ac821704320a144a693a904ca4f94b5884a5057d4f9610c8d9b06ee5a946c8829912a14ea60ed88e3042e03046cc4d59862e4f94021802b1ab2389cb5e8d971c62374caa2877b0f824ea472153e583c2077c0148d799af2392a961d6c11c6135e62ed85cd0c953566723824d062e392c2b683810ac60ddc2fa84750c7a187c3128623057e5ac425d424d9ab209346bc4da18cee389a6c2c02907f612ca6bccd851c4e35e478886731e1935e671383171ab2361410c92c31af212349f28ee49b1736ac1328e769b0b4f2c6ac4d819b0a36826b8c1452d1d35661c0836f06ee36041428d8b1ab20afc6b84d7588da18f26b8cc3d03b62dd40608d969ab335646ba8d709dc315b42b1855b0ad2368c132947a9b1735646ba8e3d1c4e5adc6c58ee11c4d5ade6b896b72daf3a5c3398e9aad6f0a6c33b8f309dc3388c14d8e4e9ae312bc71b4d5986de0e046c082851c7a0c5c7138ee11ae2501c1328d59091a5ada6acc0471ab155866e682991d2d501e73082991b7135c61c0836f1b020a147258d710b9e177432753db9cc2505c73b4d719c7a389c770837707020af41b78d81050a0c5c72592c31ae24f6c61e82651cd6113473b53db8ada158c9ed52c383be07841fc8047005135c6770837707020af46ba836f1b020a1418b81df03b607846b892c300514f6e9ff84b6a5874b0c6274ee187020dbc6c082851c7a389c725856d0ac612dc9ff8d798cee36aa6bac36f070236041428e3d062e389c7258d751dc235e2961c0991e8329740608a809dc3011c70f82651ab1362e725863f06de0e046c082852ac135d620d856d0ac619dc6ba8daa9b0b09947354d819c7a365c0f081df258635e62468e309ae30fec71b4d5983be07844a6894f0051355e20d8e9c862f392c71383171ab2355c6b885f5281a3a726bad3ff096135c66d58d811e1a3bdc02f8443005a077c0f0848d1dc24b0c73b93db2ad1355e9448d569acf359c76e844f1e11359e22984591db1358e14285c89aaf501c6ac8d8b1af2355c0ef81e12dae392c6ba8d630c7e17d41c0836f1e81358e6c58d671ab2355c6ba8e270702077c1b7837703c20afc6c2829b1ae24b0c23282851ac609946464d719af235c46ab56d7a58635c62468d709c2f17d41be85690c7e179436d86d50d29362e7138d751c9617d46c58d9b00ba5b5c70b93e101121ce492593af281a36b2b6dc089265e4ebab6bcd8b1ab2369c2278e171b41362e6c594079aea4c86311843526414f9633a8ed8a7b30174a0393aea64351dc7254d8b9c4e35646ba8e4b0bea385ca06802d1b160174044873924964ebc788848d1dc94a962468e889c2f35f46ba4d8b9d2219d474d4d7d8c464f626bacd59062e389c1c081df06de07846d58f0d0cea3cc42468ee125860a1473b82651c2e2a026adc11d1505356618b8e47254a389c725838106de)))) (q (q (ReplayFast.packedGroup 6 0x3bea11dc4fd1c4e25641268d8100ae007472580e30bea188cb79807d00f2544c9f08da71b26366c6ca8d910476367a6c9d2a51b42364c2468e069b4f093400d801d1c96385cb584da1891a3b126c9c23b091a37026c0c057003a3bbcb79807d00f2369a6abc63f0cde36e42f249599aae36049f093f92a86038c6c08d57005a00bc6c98da900be4fe4a948d9f037a023439c9305278236bc310873f0fde492c72584fd187a093420d8e2709c6150c2868d951b6601d403d89591b9d36066ab80311c3e5c147254c3d806200cc0ed81e11ace4f8461e8e6a9aaf017c27e80e31c96076c0f08dc71b42355c6b39349021a036412f828101121ce49828d812de237049f18ee49aaf36846ab4ddf9c625bc470f4ddb803a4cf26e3ce4b01c653246e34dd7815a55626e3c05f01121ce49258e2701c60e041bb8dc7058654546e7c41b2dd65ae4ab54dc780be022439c924b049a01dc72793af1c4536e62b1837706fa15a435d870d0dae1a524acc56d0ac6256408184b29acf11bca3644fd9c4e0034071838106ee359c3128da109fa4fda6d5cd99036e4e7c3bd44fd83b60034126804d009213f46d08e4b01c6359c6d58db901ae097c025802b1c86374c70f94ed1c6136e62b68563021a12c26d5c625086a51da6d0ce4b2992038a6b3cd6709fa392c07194c9001a09340268e891d1a10f401596dd1d35359e27e8e4b01c65b9ca64802b00ba022439c924b260a4ebc99d8efa89fb003412680e31c9636846ad805d0c46012c024804d0056004c00a8e4b0bea359c27e8dab1bae0224b78873904be492c9d793ff1be536ae0268d6700ba012c0158e4b01121cec39c928b24964ebc6d595551ce63c8cb78825f27fd36ae0258e4b0be6532473d44fd9ace01747258de51cd63b7427e941d27b2553439c8ee51dce492c31f85e50d123bac30d8803095e37026d0d2891c4536762f9956c9b3317cca854d979b2e29340a18a629b2f051c0a28a429ab7188c234947690234c8407144fd83723b72071c0831c96038c27e84350f5a5c5472384551e7a4cc46e744fd9c8e038c72581db03c213f46d08811005600cc0188d5b01b236646dc48119b4213f407188111b2e36ac1fd841b2de601346ed8ed89b2f038c27e881107f6365cb79804d1b9e3a9a6cbc0e309fa36844088e4b1b2e366478886731d55365e7538e891b3a01746cb80889b3317fca994d979d4e5ae46f448119b4213f40718e4b03b607846cc8d97001a015c03c8811093e036412f828101125bc473294071bd1204675588111d21365e6cc8da109fa365c6d5c49f1d2201746d5849f095e20466e396b51021365e6cc8da109fa0fec0718d971d0a01746f680491bbe557c7574ded83be076c0f0802901b2085c12f96f11cc9365e6ce96b91b2e01640448de98e72492ca3996d69b3b03746cbc6731b2d366607184fd07f65bcc0248da11b32377c6f68673093e37ca6ccc4fd07f65bcc071804b1b42020c0ed8d990e764acc6ce84af093e42943fe825f2a9536ae24f8eaa9b3b0e041bb8d9d05864a3a6cec41b01ba365c33992969b330224046805903723c0c2578f3b1b2f15b42b1855b0ad25aec6e84d5bae0a39aa27ec0e30106392c6ad8d971b3a00ac0198031005e36ac27e84bd03b6078406c82811cd611f43d644fd9c96076c0f08d9901b20a047358dd70bfe4b1427e8e73258239fc9ed9325102d36766ce8de90e763a926f4ce4b0ada076c2b1855b0ad2078495980d904be0a043fe96af28f53676725863f1b3a012c006825f019a37a495987fd1c3d37a66f487c7283e38da6f4c1e103ba017c02e80591d1a370c15c81069b3b012c024804d03ba367439d8089011a017c02d81a9272e382a6cece4b256636746f28e6b0bda089c32783030bfa3b9a6ced28b2d5e37a43de8ef29b2f392c0ed81e11d52017c6cb80890e761d04959881f1b3a0364b6893749b3b392c12f82810ffa39926cbc1db03c2365a6adc0e31ab63674b578efe9b9b097c06c4d9983b607846cc80d301b204346dcc28121493676725802b006219cc6ce4dab8ada076c2b1855b0ad2078461e947a9b3b076c0f08c3d1cf536660ed81e1187a36e26adc0e31c96076c0f08d5b1b2f00ac0188e65187b0a0406c40e3849a038c03b8d97187a5b5c7424c3d849a038c03b8d971c9630f46cc8dab1b9a00b46ce86731b593736309824d00ae022439c924b28e6373414d93231d51373630993231df536ae12680571d6636ac74b8f31005a5b6a6ccceb91b32398477b4d99889236626cbc0e3094a09340718077187a365c6e68ef71b563a5c01693d29b9b30f40718d971c9618fc6e6861126464f846fec5ff0c95373661e8ea90cee3bba6cbd6bf1e1a112477740e3987a093402b80e31b2e3bdc7548dc31b4602b46cc953d0e721d24072829d1df62a047254d99886a115495b8ed49b2f093402b8d9908921844aa086110892364499f8d969b7f18744014d999c963acc6e68dab1cc238ac79880e315031804a0649598c7e4d12071cc3d049a015c725838106ee077499a93f91d72022439d873925664c1473783f315020a4415e82c300f6038c7598e771b563734709820f2ad2099405687210b722f5c0c1842281c70fcc126805727f2022439c8749260a4cd430884231b7e36e46cc8dfd015a038c0c1818912b21c726dfc24d00ae) (q (ReplayFast.packedGroup 6 0x5152a99c78f0ec954b6115934aaa434d84006935caa2f15dc2b7551382a60594014550ba46e07eaa7dd26307b153e61918e619cc21412a55c3b10766302241ac83500ee52aaa7acb5703122bfa07cc0f9005153b60a78028a9bf2d04695817d183d531e1778694932f264c4cb85e4a5af1b0496b54ad890a1922a53c2ed005152861d2925924d60bbc2f2549f8d2e0c92a4ec565096151f615f9407058551ce026847ea7f30f749fc81f4a86f0ecc1d78c1ea83b012ca7d53e387624f8aa03c077259d4fe602480d4a7ef07d41ee804926b94f8e1d78cd2a7c309e419253df831207ea9edcf0706494f661c3926b04b217929e8d23707a54f2602692c4a777007c0d1539f80e2091a9c9c22b05114d261838386a67f57e41ed533d8b320f34388533582d207da998c31305114c961ed93218f6a4c0691c8efea58719a42f252c1860e0a3270bc5751c2d4a96afc87f4a52f0ebc9324f3d8f760f5a79dc17b03f53cc638d912c9e4757e41ec4f1b82ee0732739c3a71ce53c460c4858303f93c360b185049e1348e437a4f0786f60a32781c30b05193bfe1c886f49df70a24146825505c53bde3d887909de70e9c1ee4eef8b1e12da775c4250a4d3b9e1df95cc9dcb377cb074ee1807655326c8c43b1b213b760ed96a29db30e44b544ed580ba5b22762c4472d993b0e228955e9d7b17cca7c454788a2151a75cc451294d3ace21d94ac9d5f180c2084eab877e581a6f4c5751bd136de2bd8db68adb17c42b6442180be10826b8c3971ae13aa626e967c9d4f1354b364ea58b0a56ea74ec3952b713a6e01d954e9d2f17e4a904e9380ba54d2748c03d29e9076603193c8825b076409642eb842a0baa746c3992d59384e2c28e129c070eec7014daf8b2a36ba61ec07318793a2622993d09d0b00f4a504e7f838658f273dc39b0ded39de1d495829ce715d4ad64e6f878a517a735d26125fd39961d181f29be7165c6f949ab8c0626aa730c05329bd393e239949c9c8f01fc9c94e37878248d49188e369c7b0f14b4d4e378b0a384c0fe86ad02ee1492713c4c30b49388e1eb92632d59387e95b87ad0509385e1ee81f5015e4a6270ac16703ed384e1e086fe9c1f0e743b0923924ae576ca2a4e0b8286381e1ce92569c071604acd4e018b0a48d491881fd06621bfa6f9c3c9020a08326f6c57d0b4537a60b486a90a0537961d495f69bbf033cb224dd782f6488a6e8c57b0b450cce91887010dfa153419987a69b9f0e9c0f9414b815a00d40a54dcd8b0605f40fe4dc981ea047a6e3c2d907d5370e2bf85a50972201c32b923525d203740ff4dc18b2e36f607a92409b73168c96d86fe9b6f14b492e4db58b320f343864db3874a56dc18f4daf8cce1afc3844dad8ed2212c37a4da98e26162c36087089b4f01dc1274da38afe368639b81fe9b3f19842f24d9b873a07a26cac6bf27bd364e1e6947c9b2300cc2f5883d0c2217ac9ba8033103a206c9459305081214c46b64d8586b61eaa6c0c0310bda20f2629c05d28e530f6235948c95a34a2c959943693570144a63495988da5272408c03f0be610223c1c06f025e07040d1456d8606089a11dc32d0481038e0718d5f15a208ec1c0c06d2dfd08ee7258c3d086a20440398381080208ec96143819c9630f440880730ada158c1c08edd275212ca1c0ce4b187a2044038806f00e60e049d48d668703158c2b4852306ee0e0415e84351c9636043d687831dde2564707850d18a51e0e02b84351c9610fc22b8dc31b463a3477b80ad274a1e0c77d4811886a26ac0ef85630ab6078412688110f5a16bc6c083fb2de600a471e8e3106ee0e0415e844b1d5e37247498299098a26e26c0cd811de63bbc2258ed49b03360476e843f1db1360621c84371e11359e7188e43087238da61ecad1135630f41268811135615b40ef856303c236141bb82192d4a25447118db70532389a61ec3810ac60ddc2b481dd00e6024c038806f01220af42918c4f293e30f2568c9ab15a24d241264ad195a2158c2b4807300e20254036806f0a460ddc1c082bd03ba2a0c5238a6d151e05f461ecd911c052b4672583810ac60ddc2b48c3d049a01cc038806d00de0af42918d671506364c7598ea91c063abc6c0850d15a1364e61e824d06ee01c41c0806d057a2a0c6b380731c9655846c08a8a9b23380414c8db49b034b0c9d489590882115c7794d67987a0934725823ba74a01cc11d4c3d9356028c4d58811260126ae0068041049920ee035883a935304242594959ae223aaa408c117269113f601f85f3044908ee2b6856300da12ea071ce4b01c608ec21a85f5101e204474e8e4b09fa08ec40880e31ace5b8a408c8110477389c27e8e4b01c60e040ef81db06ee078411d8d67187a25641fd96f308d2128415e849f2d7226ac014805700fa26a406c825f0502377a4d4c37707020af4b5c89a9135a022439d873924961d246c0970f1b3636f47008dd7199936062b685630ab615a46d68e9b1ba2556c70a423b847625664ac8e36847713f411d96f901c6392c6abc5f50c9508ee11d80e31c964eec1fd84fd2de6389c1c0837700ae01e415e8d572e0a36026abc01b0c460fec2fa8d569b03360433a8ed92dc200ccb5a4d8183b6078473d8ee51b9a5bc211dc23b1c4e256412680571c96038c2fa8da3005a022439c924b299601dc74693af281a) (ReplayFast.packedGroup 6 0x6249aa57f1832e01b40e857db82f65f6a70ac5750752034470a578786a643a2b2fc3bb2f0d1bc60a097f087d3597c1f442638726098c17f82f70de10c161c58304b00b013c14248198b1e38da11ec211103208f2c01ccc70682334ac00c6bd09b61482baad36f2eaa00a2bffc40309d95ff61dc83c11a5d5fee12983930e4d53061d194c086770ba41a1833aaf63163cbd88eeea7a30d049e857c7af8e495a540ca8105090086010801b020d5fe636093acab2f0edcacb57f7ae361ed2349c69309ba0bcabe7c2d307865f3abd0c3c12f4151162a994448d2b137c34a56a587920414b5252a9a46a48c495452738d36051493957f5899e12cabc3c5812f0d5fce212847cafbb495ca2a813b2fb95fc60a28bccaf97515435697caafdf0e5c37a4829af8620a4b0c57ed868e5d6474e55ed878a57b2bf5c04101a55fa62e3866eafcf05fc9aa57e5a46a48c4b74964d01ba5f92421c4470c3a210a6a9c5831aa55f9632b82c6afc7036c15893aaafc3188c2f256ada4623aaaa99d62b2a665ab2bafd75f19a60eec67957df8e2a1c32beec697247d5f6e1dc879d246a0ce40fd97c98472037415e42b5873a5f22059c2b50165568e1db865f0b02568a9aac3bb0d5e4d5470157d987660f62bebc2850c025f42beac25524d20a1c02597d38bf608dabe8c045046d5f3e12a971b10a21db495457cd83fa143c37f57cb8d2e1b82be4c7612472495c1809454a80f1894a0357c786065152be2c6a50dcd5f0e1ca814724ad58960a39624af831ed4bdfc3af07ad4aa61e092a8af7b010c0b54f1187723c42bddc6210d9153ae02994eaaf73212439a8e9caf6f1a942f25525873a54946cd550585160a1c0259504af6b11ac29157b38096012418e5773aee61eca961c66325855ec625d8425099d09ae1c6826aaf5f190425d57ad801a05b2bd5c017001a0352bd4c585078207f2bd3c3c11c015ba61e096e88c0b1814022831caf4b056caa99644af470d14afd57a187ae48dcb7c579f905a31babced64d1e133c24428579b8b9244b2bccc5371a7d574e34b95d2af2f17ec2fb8322af2b1094b795793907e4bcab79c58f2de55e460bf817b186d5e3e32b80dd05815e3603d82c0af171ccc33d5789890a4d7a302c31d0c0a08d2bc3c6af0e051996332866b0bc90b0e91882c30cae5932161c3b903ae48d491896e9066a03743d3825105855e1612e807b05790cd61dd85851c260cd40fe574d8092012c191425dae9a0b0a059c0b304b95e0e26e856ead9b165c92f96ccaf030e341ec577f87224a92aeec4b7096a1214aee577d8b021abc701853109a605fcb0a41698d5215d40b455538c0a554c18e4605863a1814190577b8b92433abbcc6ad0a555b462cb96d0aeef0e6c13593790ded05a60b4923eaeeb14f420184ed0a9e123abb9d2311c255dc6a99826aab070efc3c99582aedf0ed41ec576d80ea0672bb5c3b70f4d5da61e397678e2a595abb2c71b21ad5d8e92a9454aec30f14920575f876e0efc697575d877a0efc61d575b82ee06fabacd26307ad5d5e2679112aeab064ca3c5753871e5d460a19256848b59243358029048a0b1ab90c21f2e415d3e13c831cae9b19ac96782bcae330e941159718ae970f141f457498c5619baba3c55f2e8b032405b5743a6de51e2ba0c4db0d7a1a84a63573f8cda0b1ab9ec0db0da64cf2ae6c3c10b0a5734b26570f87825c3ab9dc4af0a4d5ce620191c4ae6f06bc7a65735a5d601d49205733874a059406881eeae6320fc858d2311c053f868588fe105464342b97c041013d5cb62a9855709750ca61ce883f0de90a7e194829eae571094b94c58f09615c9e1bd8284ae4b0104050549d8b1e5272b91c8511c055c8609d831cae3f13842b74daf89d2052a6cfc5951b5e367c38754e58b060f0470181892b990a7e1db832f053e5392b8ec13b039d5ae62cb92eb2d724902b8dc39d1e115c660208284ae2f1ab4381571580f64f1ab87c255057a213406e86572e1e5ba26d9c22d1b6550e6161943905795c4603892cea46748cc755570fa4665932a50c3cb29415bfe2c08eaaa4bb14c492e433b82f60cea99ac57526695baeaf996eaadf3161497b56f3a8d6148ab75d28f2caa12d2b73c3af068a0f5aa4fc13b293d5b8eb7081a2905b2c341a28c668d3b20b434e56e185da04bc18e56db85da0c7ab6bc6ad1c255b461b982ed2d9b4dbc92056c982ee3baab5fc19503995af6354816306455aee31386c89e0f0e94783831ca94319a433194a0ad73063c9b7549da93a148a324c4850cc21922b5ac0db0b320f3492096b1894a444ab57c42508f15aa634b9540906b0f342cc8834ad470dd4146567d8aaa148ab1ec06d00ea072ab07c3d90f6a48e43795607884a12d2afbd2890a4d57c60cb842b0a4d576e2018496ab9b48cc0fe55bb843a529aab6c3b52ad94aa6b2692a92dd137ce0ca8df2ab7320a46cd55b787220ed479155ad8dda09641c3559b874a08b4353831eab070ccc152556d907e212c79ece011e7951360c9944caad701b4051556984a6099aab0c76d2abf1d8492b555b87223c8aaacd4fb24ad553e11686a7064555360c795f0a6df04049b754ef83a653bc0e6554b89aa4e02a0dc103283549660ef82ed24b154d61ce953524ad03fe31d86a70dc503e607f80f8aa8308ac0af8322aa7b087c18e55359052))) (q (ReplayFast.packedGroup 6 0x222a0ec27928394cde30e9336b1e31b4436a90e89f6f3edc22991daa07b0c0c81e58ef807e08a2c76c3cd25d563aeb8d8850aab30e44aac58e98a5a37426d6c3911b59639e3b08e06b12715f4c49961cb1cb046c05158e38ae213fac70c13b0a09637e2bf85a525b6384ac6ec3a31bb55d2eba580a907420b7ac6dd6372cb9636636885f52259635e08d80a8af5b0064bd64e6b87160b4473558d582f60ee413758d38ae248fa960c3a506f64b02b55c00f001a026cc135411ad56192c3769410a64f381c99381fcafcf0ba4bf358d1898e4bf2bc0c2d12f01633e1c882d12bf25e02c66c2d107a9632e1a083d4a6af094c9ab8eaab193586434d9620b18f01dc965420187820802c40d881096959b62ba966c9d8b00c476253df87724f7aaa6c3a32e951a560a8954c8adb00ec2b642f185e21a526e1c3c11b8554c601f953086670eec1995671872259c2b4ac5852d2957961d495e4a6db01d49b658c5b18a34c429d8b44b18b14fc29c8b46b1630e3cc584db38bee36cac61c3b5077e313296ec57d25ba168ac60c3b507620ebc66a58bf9f1e11347d458bda9020c72730c1630d523984b5e58bb8afa15fc5f458b99832380c6155713ae26168ac59d8b3143a14b450d58b782be08ac18e56bd869e5af2c5ac017001a0362c59c5330a7228a2c58d75903d153fe0a794feb15f15f42bf857b187162b630192c4b15715f42bf8a7eb1530ecc6e6530b87664c2ac53d2f315312aae5558a70b14b163c25d58a38ac215ac25b58a18b1e148ac18c55d3061627e03e8432b0a7614c2d246318c621792c40ceef0865294ec408a52b13b514c29053dba7b6104ac4dc57d25e162661c792f0b12f171c21958958732495ac49d83f10ad62461b98369063d623e0ad81d2b11b007c00880d4826704cc0b65885842e6212a96c3a5050e54b4145588b8a161072c44c5610ad612c29a0c39f26814cd61d39334a94b1364a5244d785de135ac16c4552389388e1cc8e2286370e9413c831a94a760b4529431b863607bac43c38f03d1621610d8286b1075014371576f87225dbac40c53f0a722952c3fc53f184561f602f8eb2b0f7294429d8ac8b06b0e9ca8995bb306953fe26e94fe8eb31d640c558799d1a61de3b4884b25e561d69798a6eb0e74adc20892e10c060c8ac38c5f70bf60c7a412d86708250cf61dd8825067961bec378b470a6a34e2c37c53b0a5a2d22c36c3b52c1d61ae54f8aaf05962b329edc05327b561a6522853b14f536e62be8db8b0cf0e9c0b2804d03dd5c7e176837f05de5c7ac32c3a72b760c8418f82172a25618e1c896b2b0c30ef4137585f882a004c2f254a585da5292a7fc2ed29fd5b1e2e396c6b0bb068409c4aab95463c4455546a3a56e617218ac3130629135e35184d6b0bb140418d84feb0b7165499e83cd280a4baa9ecc3a527b161660208122a9db0124a765857a3be47dc2248fa0a79317fc9e456f5808653b4052424dadea0932c2ac1c7038a5332c29d29b03f909be2bf826f03f94d26022956a861b0c349a4585183960c4c0e8584f80ce08eac26c15f029e4dba9edc3a5009a01449ed584b8866174c270584985da053c09c5847832a148ac22c5ff0ca5610e26a935f0932148a18ad2b7062a1412c20c3a703b6529e93594a7070d42f614e8299217960fe3ee85a4b07b1a5cb07c3912c1d60ee1de83b9199560e653782cb14e160de2bf81fe9b4315fc1d98da0b06b07dc01498338aaa04e2c18c565097560be1a28a86b05b14ec567582b8af6144abdbc39b19154eee00b93baaf1715d473b575faf864c9c78856ad81ea5a72b1bc019001a05ca34fc69f2f6d558674692632f0154ceb56962aa98303d49d552ff818254ca6e3cc5f25fe2a441e38dc7251a0b642e483c70e060b14b1781a129be426a6e3d2ff078e2a446e392ff25222a443818be71706319c62494c118a9371e1d08dc6a5ff4bfc62f54cfaf16215297fcc852ac20e8c97f982b15214bfeab083a315221c0cad0975f299d099e13392ff2c6d5ab6b56878aa99f2f9c6338c4918aa075ca674f09872e3c22c15c0cf05b207bc9468375050a604e145804f2bc5558662f8c851706604c54887032bae319c5f38395161a0504ab096f8b0273214548870305b20b5cbaf981317ce312462a8c67299f161432f82e92ff6533ac14c5c923514bfe3c782f9108e4bfac13c16103a509a60608268a9830b34129839503ae0edc17487a72c6e1d7c41f97c68d231a44a604dbd9e123aaa3cac65f20c91c0e2cb83c51b790a9632f858503ae0ba41dd82cd2ff6094c428876d0f2a1c0c0fe8337054938de26a8e36b04b5ee49385823ac462144b2657918bfa5a0eb41864aa9eb0ba4bfd54dfa9ea537a753c5751d4d36ae0198daa9bb715d40fa40218042376c2f24107820e5db2a7ad79129e960866338c5f068231bac0fc5750a016076068981b82b207bac0cc3cd058a068a348cdb507465d2c1e6859925d65cd49d580db03b61ba43488387016609f40f782c527a9041e00f8019020d376e6ed8023020d605e25784a508ed605630186aa87df165424f83ee8d2304d4179c69105e50d9e1298366ab1b0e54ac6581383aa075c5b758118aaa4e22c07c5fd0d55603620191cca48f491c701580b87220d04b0c9809a4aa2102ba7c15b2e9e5912ae8c6a92ba1568e12995a2b00f) (q (ReplayFast.packedGroup 6 0x19cc75b4901910e2402cbbc6ab0dcd65d682d905ea33b46748c3596d910e23f2cb5c34b26814c761e1931cb2c765b4cb1844532d5658e1fc996307f643aacb1d96d087211441fd996321fd65ce2b985b0b2e3154c1ee596f8e36447acb6c5cd086a175431e83f921de65b421d9114b2db0fec87e493f82f605fc49f595987f60ffca6c4d598b223562c29d0ef21fa10f47b556cb8afe0ee4c2954b18c9644a2514c5db0b9a35e43258865296228a42ba85530b9a177c35586cb112e445c1ff83fb0a420fe4b65853b0a5a23440ad90f3328f139c81156cb87f65b2c8804a298bb617346bc864b145128ce27291289453445c2ba855310ca0fec1fc90f3220244a42728a2d2d961ab4519857b0afa28a2519ce27322a201c1aa839124621bfc504871514655b2e1fd83ff0a425b2c89554b18bb6173432585530baa0fec013801d07f20ffc26485b7287a659c07b847908ee19bc04e87050a421b740cf91172256438ca5890629af3221c4724d6787924902432c8870bb617341fd83f91ace35e4ca385730c9611e4879910b091a3f0443281092879651e6b392fc9af316a49ac89009acf131c2d488871af224042b983fd07fe359c2c4856e9acf176c2e6864b1c9916a61fd83f932b2651c6b385a8b28f0fec71c843b32c639222d4d96d0b520feccb199468b530ff41ff85a90b5615bacb6d95932d30fec8828439223d6566cac83fb07f243ac21f90ee910f221c1fd83f932c665a487590f1088a43bacb4c88732d210eccb5d9630bb617343259120b2d3221c1fd996321fe114487e5963886a17542e6863cb1c7657470350478426085439348cd859e1fd2446d5872bc1221e443996332d265acc71888d145a656c44b88cd145a078c1fd8027002a0fe423c809d11aa05b40a19046919b65ac44688970992221a446d963110e2234266910732da638c0f18027002a221c44683fb07f2133423c809d02da65a4cb1801d32b623342d7934d203a161c0d7819f20b965b6c7181e3004e0054443888d07f60fe42668479013a05b423b996932c665bccad88cd0b6a40740dd86dd21b92236c71996932c665b4cb7995b111965be88385ab223d65b6cb4996d32b63914721858924bd65b644698e3b1c665ac44b9963110e176c2e684c90c96442a6acc3fb07fe3562514c3fb07fe28a46ac8a32b2d76584cb188870b4a15f42bd857f0af20fec1ff996b32ce224c29086c11139659e2649966b2d70fec1ff893f1ab2252acb4d963110e6564cb584c9112e0e74c8a86f50a96561acacd96932b20fe42d485ab1c6638c492f596bb2c665a61fc90ecb2cf0fec1fe859701ea12ca1f5c39f07d565961da83d6b2c7176c2e6864b32ca0fe48795961ae3620229dbd961145214ec9db88d0b2c314b429a88cd276f02749db4887910e6584510839d32c66452cb2c48d2b71658e2bf857d126e53045125961b1c6286c2ed85cd07f2192c88b995b21e5638e1fc83ff0ae2638c280995f8d2e04eca9a58e387f20ffcc71595d8ed2212caf055b9ab725782cadc4e509ce54d2cacc3f921f151ce0209472b2af1a24a1086c90d964a428ced19d0a2241dacaac1172e5d654e0a2814116fd654603893fab29f016422d8088a36f016c8db532980be00c499451b7806206c404541b7a09606dc8db47ff80b61ffaca6c58d0b61652e1d18e16b28f651c88a9107088243f282dd94b20b6143c881594b8a1a142c83350f5a1ea40642729024a1eb13a427390f4b2931404afa8502b28f651c884844521f5651e22b843f21fd13e62fe841109f213d4a08864b0b9216a432184cf0b2a1c6c16c83a11c3d5fa631f97e90c95651601f8408a4cb0e7493295e0b1473be4285912a9e7f16bc38d4efd9dfa3cfc2858f24a9e3119c95b53198ad6158498c4f159e2a3932155c2ab31454c4676486210c4a3c149818e8ea4f301bca7847a1a62249e43d052af87060de4957928ea6cf15ac9b3594380ca507aca0c07129ba044408d825d273d1ca60da8728b27f14243c1593d86aa1bd2c9dc611084164e602f802f036e022a3dfc7bf1d0931ce639869b18b55d2637686e9055a5d2278ac6ed1e29549e0279526b26f046c053593598f2197c6275933888e3912c98d48d022202da78ecef51e3a1104c8d46318dda1bac1fd8630b25f1bac374862f0d9164b66bd84571afd05e60bc8720ac731614b1c57e18dda1bac1fd97e08097012c13c992b82164d72a9fc4552a7d64a678e84491afd649ec938d7f1dea10f476f5927b24e35cc2238ed6b24f10e42298d76b24b649476f844d1e15649622884571db5648e3618520b243648421d84451dbd648677a84511dad647e9d48f36b23b4cec7824ef19df24ea47784ecb9d9e4ea4765591b9e424ea478559198c3a076492684fcb22f180cc69591589864a52c89c5eb08764dd21acc3a303dd0c2e1858130854f0ec416783d906b20a9ac88c65f0971643e1d9857f25e164361cd9294a9431ba4a50590b8afe4a52c84c7b50f72079e3b092390fba079ca2a5767879a5d9abefc3c72fbd641e2c683c525d5640601d85f10451141e03780430a0d63fec7f99011f3d64163bb9522b2076364310863cb203470c22991ecb1ff63fc7d7843d23a963fe21c84471f2963f621a8414b1f7256c4b0834112a963e603680a0b1ef00c404458f5836614342a158f380ba) (ReplayFast.packedGroup 6 0x414a4eacf9513aa3e7a516c0f31acd27ce2468fc08b671c4c2d949eb87665e024eac43b1f65273616c83a12b6524fe78a8286925b0274092490987324bfa454c57d0afe252a44ec3a32c8e1b74ad0486b85a64c72251c8d510ca06dc32b85db0baa19bc435889d0986076c2e6864b221644b472684a311512276949891890d7176c2ea88d50cde4a4c43281b70cae246448484c30bb6175433792930cae227425c83c110d5246643281b732c6289449b83c1098612e2484c5d50bb6235433780f710ca06dc1fd801d002a0ff401184c90966163c48c812301b2095448483c304b924662ea85db11aa19bc07b83fb099221940db83fd0966163c16b890891d30e8c1f348d590ca06dc0f6c1ed079a166497588e51ab2009c00e81a2914b1aa4c70487f81e64eaa42fd30110110e06c5492372d650cee4038e2683db239419d885f114a23940f68027003a067446a85950dd20fec1fe83f932c621fc264847909660e04454ca2924bd21fe4f5893710fe287242fc8e5115200744728027033a217c46ac3fb07fe1644360852a914b230c45288d18afe22ee1c89914912748dc3fa485f91ca217a43fc53531a9217e42f8027003a067c834485f927e27cc0be892c8f3f6434474433b803a23940138715078e0b140cf833b114a24b449f906886771c5494883c7058a23943cf833b077223523cfc8d111760624834433b8afe1654bef86ad0e2a0f1c162885f0ede48d43cf8807139a0cec29a85a2867727cc19d89d490bf4bdc6e689f283db239448c857f145a07b41e38715058a217c43f889325ee48d429a968e83db28b498985950dd265b40ed81ed24bd28b625e8a2ca6272464976c39132154a6e1c7990e9e1b0e44c874de987f265a487c4909910e65b44848a418722257a51bc72f1dfd28461e38a1091db221c4764a2d8b2a0fec00e83fd00464c4c25848e1910e2382508c7152c5d27e63ed880c93b76064c7648978a6a225cc5449a3a5da0f5a4cbd461101125160a389a8921b0f3416248d5877a268a44bd29b0b411f9e3548f0c89e35f0c3f384f0846b1a6c81241b7836e176c2ea85cd0bbe221c486823507220e5c1cd8a1113b6225c4cb80cf05b2192c811933129d108d62ed85cd112e08d432586f5225a20fc38a923107f60ff452089f91c0628dc381858f2d2a251211aca111bd228b411a88d5068e57e444b8887121a176c2ea85cd0bbe0f6c168978b132d28b617a85db0b9a177c51686ab0d3652c26f4c8970dea276c6f488d51422212c3dd8a0913f137a6443890d036e176c2e6815b1bbe19348114a2182f640324d4d0f5203d25deaf0926f2c9906de4bb801d11ca06dc00a809e92ef26a44bb890c935306dc510813b11ca2354516814513b60e9c1fd801d07fa3bcc0f7855332aa26a2510c13b1bd106de47288d502760fec1fc9963144211ec4bb890d1bd228b40a289db036e176c2e683f90c963e4c2738faa9bd30fe41ff981e836f239446a81b912ee24341ff8de9145a06dc2ed85cd07f2192c90684eb23a106de47288d5037204ec2ed85cd0db6192c0db497791ca235409d83f912ee050428286a913b55afe1e6969aacdb1bd442387db092d58ee86d8f63089243829b9c43d1ed949861cb92612c314a162c998469af302740e94a33a4c6495a504c3912dcd27461e29634939b0d34b1d49c9a50a169a4bbca2d0286235247ec3bf25b923962e685df07f20ffc11a88e505ea25dc4e4888711fa59b450486ab0d3644d24e4c23510ca25dc0f6888711fa076c1fe83ff0e361ba49b9497790ca25dc4e483c70e2a58bc6bc4913910e244a4e4c97b11ca25ae1cb88f18afa6452472d96311ca2404cb1823511ca280c4e68e6502b6286c2ed85cd07f2192c8799947222d239611a888711e235e444388e50b9a177c1fc83ff2cda25ac35589d10bb617341fc864b21e628cc88b496b86a2494c0ad8a2903a658bcaeb809d06e60f0cba782de91e307b44e4925311f923961d1839f11e108d611a839110ca25ac4ed88e512be27524b5c96b1af15a1e40493b7a47258624b5d2db11ca0fe41ff966d12e225ac2bd96192506658cb5f83fb07f2168c2d284bd276e11e211ac2351af14ede9db98b2846b0d3c1ff8de932f2656434b80152d0e173411a597990ca658c5108957112d6566472930910921f744b898e912d5623e29685a2ad7f2874c598dd092bf15ecc8a48e592be356496d88e512f54b6e432897692af0274c4748e591ca4b6c1a08956a5b715f41c892da91ef1c6c37048e58722221c47b93090d2e0d3c2e6801511ca5a1c11ac2351bbe21c247bcd59107e212c3dd995911ee25ec1d7923107f60ffc2be8e012c3a1ab429093830aa6494c47048f7a46248d41fd8d59069e23dc4ff815b0afa5874b5f86ad125a149c0bb9222b2b35efc1eb83b513fd4b6ebdf87b32462587435699589e3f15f4b0e49e7a5b6167a0f6c86514220fe41ff81ed13ce283429685351412230cb36996c93cf21942a98a1103da176c2e6864b07f60fe41ff8d590a421c6c50b86ad13ce476c2be83bb0dfe214491c86ef2bc2139447e8575141107b6cbc88651422176c2e683f90c96474478f920f0e363564506857b0b3e201c40492390dde578447e85751412134c27587a92096122c0f68fd6b2f321942618a108ac7158c2d84f35894a16d275bcf2f1e6a))))) (q (q (q (ReplayFast.packedGroup 6 0x39146fd93911ba9089622e844900623bd424f8f25044a3a4c2508dca844b1e04959822504be172479049018dda35fc2288d731bfa360a432c6130c6e206c40f924b0e82205472c8d61274e64dc0e28dfa902b0174c7b47979cbe1ba415586d30db221c41078609109a1e5c7128e591ca65d243418e510c1e5b3c4b28c79102a20723cbc7971d2a2194c9492891de91e5e222845108ba1e5c43292891aed2196038993702360714a70886532411e5e7478e8b1ad201cc02398e48c131b6447042ab91da397c426860905561e5c71f86711ca123b64268e48902b196440a48e5aff61ed23cbc8e51d6a3ab43cb84571d611e5e4728ead1d6a3c5473385ed1d0e184c32b86d90da618dc75d8ebf103a206c959924b0ada4e9c6f08e050a0e207c3a0881b249620749598eb51e2a399c2f68e871aaa35ac0188c53329e1ff43cb822691cb15842ac86e907ca3cfa470cf150bda17a474048dbaaba18dc3078ea091ab64b422d845d1e150aae30482ab2e9238a2155c6091c526224155928e918f39443398e48912f15642b3948490cb15842b394350a4a391a304c84d0c12219479788650cee3c3a432c2c910ca1bb4c2248659e2a0e0c1b882850f5a24fa304c84d1c921824164867710ca19cc78948659db621946bd88971187097c2e448979e2a429401f86ed0ffa1dec32587c10bfa3c5c7448f0a90cb225c37688651153173c32548979e2a0e0c1b88d6290cb225c1c1837910ca22a49b39289057922a600a804106fe159c08480af30aa028244bc073263121c678a8e2090cb1ba4bf446099dc6213472f8f0f1e5e113436c80151e5e3c5437686eb0c123cdc432860b0c26179410c8e9890cb3c5473c803f0f423c82426c6dd1cbd1e5614886e93269178e08b97248bbf0bfc62d45db808601bc0e080a08bab0d1c1c045cd89aa13fa2d4c37b06da0c72258d8d90c79128e00a80cb28d1117e22f84a318fa14d463d44a38a7614c4640445f96122c342968b0a87fb61bc1fe40039b0e000c99143ffa3f23f5c24691d087fb34ec69f853116950fee264847e87f319cc22f41ed897a60fa0dbc7e50fb100564728014833f144487e4015802a21c2013c38b068e0f5a00ec5931459005601381b703da007400a871b1bd1009e2d4801d803a4b6a011c58b0e11007600a801d1406659c00a81ed142e24cc1e088c309460fec1fe84c92e5612d450680dd0a6a5a5a00ec1ed07f60ff401188a907f2231c5128937003a12f47138897100e28742c79694803b24dc46384a307f6009c00e83fd096212d42c780f7033e28744d7817d0f290fe625183fb07f213242db43f983da166c1ff8e7707f10ffe1fd84a3099212d407b80dd11521752011c59700450fe62ed85cd0ca60054798402383ba07b42518a2d32ce28944d783b51202197c72892dd24be15d41ff4021871e659200ac3f9002a0b6443281b70946008446a88a9004621342ef85e29163037448c45e392a617522efc3f90bbe005416c85db0b9a033c325835129d1177e2ef8865036e008446a88a90b4a201c918801507f2128c2f1894b1d56571449145e38bbe21940db802111aa22a42d28807246248d425183fb07fa22c42f183bd1d5607f40ff88db02fa0374c528a3a9163177c43281b70042235445485a5100e48d41fc8dc311b64bdc4ff45e3a46a0fec1fe89c111620f04b4a8dcd0b1e26da2efc3f9002a128c25e83fb0b6e39dc00a83fb094612f425a80f701ba0ff425885950af200842eac8e1122623b491996e880431c0c00ac01510ca06dc26188d51152128c2ed85d50b9a0fec1fe85df0bc6008425a97b1099e169421a8807101248c491c97ef133e0d344728015004e00740cf85db0b9a178c32585d507f60074951910120c642eca4990e2933f21944cf81b68bc70fe425185d5003a4b3c426401590ca128c1fd83fd0b2e12c426783c503ba178c2ed85cd004e0054325912d1c9a28a4b66499f933e27844c5c57d1d55092e1df991080470fe425185d500460f0c169825528f9008e013801d002a008c125484d87860b4c4264971a17e44bc1518fe692a7037425188ed123342f47f04887819e0a123cfc17b2d950fe61fc879e8c9f0e64ba843ffb2c6286a1fcc865036e07b432784bd07f20ffc16f9293110d0ffe43281b703da193c25e82d712a50fe643281b703da193c25e84a307f60ff41fc84cf0e060ffc25d80f712310ffe0db857913150fe61d1864f07f2132475b43f987f20e8c472864f004e007400a8023246e0d640b8834d26820f9c1e296d887f3193c79c857524fe045c08c81db12e2497c1fc83ff25fe13fcb6986db27294bfe43281b70af2193c25e898b8b4a202491c996313153ce62ba83a300464fe24a7c3c11b991e7e46a864f097a21940db89130afa1e7a443c94f317664321f4c3e901511e7e443879e9d6f128c1fd80232e5a4fe24bdc3bf26ad2466cb18919144a197c4d74953929e25ec4a9857d1dcd1c2e1e3870a9d6703dc160498ba5e6262a327c5db0b9a193c8858865098606da4b8c4a307f662242b084a307f60ff425d88650bb617343268971094617541fd83f91d6e3be47718f2f0226133cb6994471d6601ac74c49718bb61734326856107f60ffc79c8f210da21484c518970a46f0054011810d01a924fe1c1893e9acf14b42cf4a1b943614ec4634d598d36) (ReplayFast.packedGroup 6 0x1b8a3e0c0150446177c30485670ad63c542b0855928f61e143ca84f904321bb43758e830c5e17942f3841c8f0b3c54284850b325e3a0a304c225048213e478a837106fe1e14a40831d18b600543ca85ed044a088c27c86eb0dda086412087850c061794a40862f0bbe1824c458ec905fa37aa304c6091da51e1600a8795044a088c12082190c6a1bb437587850bfe179431786e28f0b08943ca85ed044613e431a8ecf1df23cdc308937505fe207440d92b3260a1b8c113800108461424c9745df848213e43ca82251e2a0dc41bf8e751d9a17b43c28ef526ea207495992fb1bde52042ef47859e2a39d4112824109f2088c10c837106fe18c430185de848313e41118795044a1e1476f92891e2a39d42f686eb1dea3af49ba82f510ca2074945994509c60904355478589f21e541128e5f0f0a21c42f687c11d8e3b5c3089375103a206c40f92b3260a1d0497d94191d8a379c70485071ae51f0671685ed24fa1f0444b8d911e02201401f85ed0dd64a2c9599945044e138c17a86ab0bfa3be244bc5ed0dd635dc6c48ebd26ea0bd440e928b328a138c35585fd1b051f063e08e38900b2074b6786cb1e091f06396927d0bda184475e937505ea207440d928b260a6514a0c84e30f821e2c6fd47c18dd637d435585fd1be11e2e09781c100862b423c2d289044513e6111879509f24a24c9044f98f2a088c10c84f90f0a18c42ff8f208f0b18d477a8f1d325113e622e844508ae4a247788d76848317f479042238f2a089472f83850446090446a878b0f821e144028d7f1b1211446b984f91b0520161c2845d08aa3c9c76f84f91e411f06766845d1add1e2e6b4845d1d291e1678a837f06e21a5c18f87851aca35fc17f8445100a35dca028d5d065a315a3c2cf1506fe0dc434b831f08ba112473a8ef500622194a9188db0eea501492593ef1c211dfe2be883f109248c43ee87010ce21692120c795044a3c541118e5f1c5a1dfc73a8e950f824c0c120477f9e2a35847128e21037a360498185ed1c723964a0288ec84770d04bdf42238f2a089472f82230476141c72286cb0efe3a846ee860f28663a2c02388968eff38b411d850710e239146ea86130bda4bec0dd82fd28661de495987a5103a0d24aae832f08ae1b2c78c8eed06674ea489542418d963caa11dce451c4a38b46fd832d00ce3ae471980472902225a111c795044a3c5447082231cd239d473182410602141c6ff832d00ce3ae411d8e6d08ae42949d48e7884833c547348e631cea09046ff81b5065a1dfa120cf151d0239d41bf8371063e18d42b585610ab2159c28385031bb213a468184450dc65014a3d4223844a1e5431a87851226141c18082410dc650141118e9f09d23772120c5590ace0dfc283850306023c541b8831f0c6a340cc41890084471e5430982250f0a238478a837f06e20c7c37489012aba342440e881b2566492c1138223006e0e6c000823f048258ac129865f06661e2a480c9013241244e31a88650dc6501477a8ebd1dbe2406023939d0382225a3c2c2250f2a38b43c288e111db3894c278dfa8f0b240425e8e4508a21e147658ec68f0b38946fd8613036a0cb4a8487850f4a0d2447682ff323d2406c928047324a51b479084571e1d1e561128e5f1c921b5c3ca8843908621c2432cecd05fe3c9a421c8651c591e5672487951c9e0dfc7248e5f0f2a1b4411286d729fa3c541b8831f0ab2159c27f8c5d06fe3c541b8831f1086236c2728ed11d3e5b0c7a148db9d9a3a54b618f2a90873b1c74596c31dd91e567248e5f044a3c541b8837f0f2a35bc6b299030dae0c7c6c482ff100a5c1c6c148059b1a35bcb618d688f2b392472f82250f291f0678a837f06e2177e18f8ecd0bbe3c9a3cacf151c42640c01887c10bf235f4407863d0f2a64cc71c47958c4a159c2b085210dd231e49888c7518ca1abc77e8f2b1da63a843ca81bd10851f063768d570ace1b5c2ac84ff1e2a0dfc1b8831f3206236c729803105fe548c6398c5d0ef6649c3e08f211d1214bc776880525123a2a476cec705fe3ba246dc5670ab213fc7688c731d9a3b1c2298d6e918f0d14bd0486585fe394a180cf1510ca39a474083011bb1219698d82ff0606378a426cbc91a1220a46a34797905230b2304cf151d060bf46fb42bf8c061b8a155d65d0399089647682250f2e0aac15f845d10ca127c3398f24857f397c36c88e10da6182411287970556236c40f8741057e127c48042bf85923c541c183790dd20afcc9a8e25102a39f23cbc225055621343cb849f118d1e5e15589130f2e648425e93a91df21114c8d99209227089430482ab1cbe1b6436988e111b6206c9828913323a3a82489c5670ac2148448985670ac2148478a88db103a206c959924b123239c47479545282e4e9c6d28dc51c1a045c020806d038a028248cd42b295e3a52489cd77285635fa480cf151c42396471c8e450bda4f749d896ce8c13089472f82ab0c121b4c16492af1ac221942b085670a4231d47228e3900be3c546c8850b0a1a3a0c7768e192ac6515c6d885c727d91e5e3cb8d7690cb11742248ef48f2f11146bf46098da665443048e591c8a3754719860f286508961128e288c130054ca8807104320e0c2b5837906fe159c02394e1328264c4a6642259cbe0aac43886090da61e5c4328225120264dc0e281c71cb2)) (q (ReplayFast.packedGroup 6 0x218626393688ca71624acc423583f61c64436937f03f621b47318013004a05ac3298235114d194e2ea85cf002615c4acc855d082a140211ac025002605ac11a45d5899a4da211ac5cf0bc21aac4b3895532a608d20fdce6303f62204ae788bf138a173c00980250bc21aac0b88e75140907ee73185dd0b9e004c01285e1042e07ec2b988610baa1aac0b883dd0752194c81190ab060644a22eac86103f615cc1c88e632c5221e442d889910ce0d1cb5985d50f6621dc4474879ac7e07ea43bc5871c6d21860fd857310ed07ee73185cf002600942f0816b1d021aac44f886110f223bc4e781432ea607ec3b0958b1cf21ed44ce89dd059e5dba43cc879028a0504481487980360094812869b1ab21c4c4ed819d13da288449c486190f22184444814104693a0673185712c52573c43c885b10c235ec44c426b908e212c3c787bb04d60d7c1ea4e7d880659b2433c57310ce21de9c6887890cf15ccb1483470ae64e3444c8867076a21da73cc71313b539d60a2823486030c04c2948c98ae6634244fce63113e23224edc01b004a16344ed4e71afde2712712c3411c4939b62ee85cf1cd30ea4733c64b3109398e4368e691cc6399c1a889609cd3398c43689610e320d44c6b93689ccf074c9c68013004a15c42b981729cc7398c73389152b1657543898e692b1663041c883d1264263ec1ea4e69859e2542733ce6310ce21ec1d78879068221de1c8932107aa0b2416796a510ed398e99083912d660f44c7d4e538ae258a2728c419271938ce2b884d52e0248fa712d71b2f8135664818d7b145d243e389890c91e70ecc1da894691bb0ba4b1243d39c6658620fdc89f03f61c4c1e98829138a27745198e2513850f4e47788f911ba243c1c583472f4223ca0fdc89f0b9e178427186ab004a004c0b581fb1ab223ba0fdc2190036009472889c5124a0e3cba983b30ebe1d8491a87b5138606740bd8e252df2403c0fd83d313ba0a64948899c9ca31a6c2e785e109c61aac829489f916620a444f4e498b12131c2d64e45875e499271fc7272d6d38e629085230d5a05dc9a94e3390961eec0134e2d88ce1482714c5912ff138967128343068222fa712c8b3068a2712710c013004a087410b831f063a1aa40b647a385fa4bec0dd87a29c335f943d94e179e9e06d47b54e11a15609948674e0d80ea01f4a1e4e098afe6452702c017001a034a6ffd6c103f937f63f392b72d7937eeacc86aa9bef153c2774df587620b2cab04da58e26162c6bfc6c11afe58a42da85551b4937c60be853504dd37be07a94789bd70f2407982049bd30eccaad4d77879235da6f3c5732c5137960bb81fa9bc75bcc25a81770cae57322d9c58b0b65210616588409bc3588c4044dcb874615cc7bc8dcb07b937769209735112d1b1e26e81990a49007e00f801914351b1636386c50bc9376629a8dd09bab16242938525093e15542d64dcbb20e31ec7374dc58afa370e39796189b771094c504db984aa032407e96489b630d3c0e64da5893e14826cfc58b0e2e0f1c3864a33871e28cc0104d958ec248e4bee4d918276639a6c6c403091d362691a92229b0f13549c44d7f8b221c226bdc3b507165fb26bbc58d28be00549754d73898e16d26b7c7612472381c92d86f29adb0ed46dc4d6b8ae6592a278c14709e1199e33386610bc935a6018805d2dee50926b2d5230d061dd441786b69ac70cc419691529ac341ec197906a9abb165497a4d57813602540144d55a8d64e22681c039081131ee0578049002931ce9208c5d86d207d262bc39f2c8d1d5e31f86290bc91a2e34592cd0d550cae02c802d01090bae1da85812b56146a095c12b06560bac3ab818c8297381c0a58d9a961349545044ad189a615ec28a437f86fe0dc478a831d0d5528eea1d9588802b00549214a29802a652a512c0152d55287600a985e94370054c324a17802a4f62506c0152b75280e00a983493ff0054c2649e1802a609a4e0c015294d26de00a9840935f0054a76499f802a5bd24a9c0152a251a7e00a869e92970054baa4937802a5132499c0152e85199600a8664924700549614245802a091248cc0152bb9244e00a8d9e92030054b5c48ed802a5b42470c0152835236e00a936e81f3005407c48d5802a528244bc0151c2d21c600a8d9490cb00546f24843802a5a820b0c01502c120ce00a9298900b0054b024801802a3b923ffc01526d91f0600a93468bcb00542f24029802a00a23cac61300ba17b40188795284a1f04045834329ae55723e0c5ed10651e5630985ed285d1e1613f992a8eb3016c0d581290eb2108a35ac033087a1ffa318c05d2aca2052304c1112ad5177e0238467082913e635a955486030c047b384391ec90c06229844721d509062be9712844b011c2094223844a09041118219060218c43018f1506fe0dc418f84f918b6086431886031085108e018805b01150c0600a85df048213e411182190f2a18d41128f150dda15ac37585610ab2159c304947b0c221e143e082f5100a18bc2f288010bce0c049ba805110364c14a0c8d6d084637fc6b2805700ca508409781c11b7603e494f48058ace15ac78a85610ab251ec3c28e690dd61b8c30194810d56376427181bb2972150a3e0c2230bbe18242b3856b1e2a15842ac947b0f0a08943ca824109f218d41b8837f0f821ab42908d05317a) (q (ReplayFast.packedGroup 6 0x1936326912c916717742e78e66916324a4c1b89f4915f0ba4c0348ab91623f847f2829b1fbd22a61d993d11e21226616792492c9d0c161a082e9060921ee1da989a90cf20247134727884a3552387c58b0e1d178697e81952d3a128429341fb8bba175c99c83e106d20b2410d821703f6009414680cf0232504c2f0830f92c22454471830f12e517861e6871a8633197cae643118a5a09ba187c4c3253507ee1b4810b0436085c012828c82db533cb2640258bba22a200dd73b2679004e47183d103f6004c17a88670bc1004e152831911c61c9c356801b116e0ebc19f838f00260094457892502da1a5c187401b8e4e1ab4152831911c60f440fd833f00260094457816d061e1a5c18886d92a6a226400d887a8e4f1c9c15283191156238a00dc587003600944878709033a3752455c3d103f60cfc1c78013004a22bc0b6830f0d2e0c4436c89251e8a3d1c1d6926a861f0f440fd821d042e0c941b488ab07a20c3c0fd48af87a207ec2c3838f003615c426a86a9247e3654292813b253e1ed4519890f2f7e27ea393c2a50632238c1e881fb0d821b3c187c33f0e4e25e419f83b51132008448f83a5061e1ed4c69923924e22632393c8b711ae0ebc44c83a50e4d0a9618c88e307a207ec1a782a52d360da447942a586320f440fd834f11c60f440fd8587054a1c4c6bf42a591660f444798369074a0a9410b898512d922ae38982c48bc325544a683a511e5158e1d998ce8703087410b940286330e042c588e307a2004c012821d042e07ec38989830bc21c3418c8563067e1b3cac4816d064a0e94459838f0e4e633c457891a8ac70e04389858b13060c6445995d50ac51c9ec6788aa8ac70f440fd8e21074a004c01282170e4e56240b6983d06450c661c0871311c6260c2f080250036069c374856307a207ec1a785d70b9e16d40e881cd0632538c3734563a4d6156c2b145e187a207ec1b485e1069e23ca2f0c36907a207ec389858b0026009410e82171c4216d42f086cf064a56240b645e18e26162c2ee85d70b9e004c00d85e10e12132c263849f01422874180896293070e0438980db1e6a4eaa1c0c3811306229e453834512b50a9610c821b05920a94b0d8726930b61b4bb786970f6a36441914983930625e24b6d8cf12da23ca4c1c8e307020cfc4c18984933303d44c9c4cb282526161e881fb042e261434b83230276638a4c2c3d103f623cc1d2986d28aa212439a8d9b059217742e782170c9a1c9c152958b1c22246a4c1c3b5067e0f440fd801b004a07e40d381cd067e23cc1b485850432086c09d8e070ebe48c470097e51d562682479c21d042e0c7ccaf831c8703238c479838092db0e944cc48f387a207ec1a783d103f6085c4798e4513f523ce1da838f130522661da898490f7087410b813b02860c943548a2e8703009400d81a311c60e3c4b6887b132623cc4bc83d70f6648c470188b7070224a243dc899076a0e3c1eb87b32462380c43d49938b1a0f440fd88e32b164bacc60836912f226161c7821d042e2494a4f8a3293072494ae98a3292ff1ab49c4497d8d82361a4bdc3412bf5259e1a08391252e1bca4a3d07d066e46aa4a0ce111f810f4e1d783b1116621e44d0435d87a60d74939493985d249ca492d76307ad247e1c797592ea5240eb74978f2c9923be7d790950356413245fc1770a2922ce1d983af125116b62c385ac915f5acc3da87612ea626341d98e22913f0a8c14e914c90f3086410d83c910f122062be870090ef094c32f958290e714ec2d1472791020b4443947078afe0f7e1cd9914854b0a944be82d113490a9616682cf130908d611a8877078625341668950846b21dc1e2823506d2087410b834d063e0c74152895b04320a5c36580a8854b04ec34b801b004a06740ad953511c50a5e14b82a51ac241ca152c3371ac6452a14bd1731ac641ea11ac23510ee0f0c1e383c5075a256c152899912fe246c4be839705d2075c2c286f307be20fc91887a7052e1c02152c877078e25e443b83c312a2256c43b83c5122a0a944aa43df90ee0f0c1e385dd0bae19bc2ee85cf0c9a5a2a11ac23510ee0f0c1e383ad07be1c1c0eb857f113e27744cc89fb137a0e5c12982e90e4e1db4aeb92f711ad227e38383df10ee227caeb83c313420f1400d8025033a22bc0bd9068913f08d4383857f1d561c1c1ef88570ee2227c4e195d72df222ca44fc8512472227c9798982913f215c3b8885103ae21dc1d682e92ff6575cb7c88aa8e0f0f7c11a887707860f1c1e283ad0432246c49289471252247c1cd857d05d2094cbc992310f4e1c04760829b1d450f7e43b83c3078e0f142ee85d70b9e1c1c32683df1236251cb46891e87bf21dc11a83c3078e15fc1ef899912fe25f4447c3971b790f7e2ee85cf0c9a175c43b8707046a0f0c1e383df13ba5a344ce43df873615fc0eb869710ee0f0c1e383ad0d36223c1ef89b113da0ba44bd488f873627ec4de82e925e6094c98643df8bba173c32685d710ee1c1c1e183df2d1a26821efc57f03ae21dc1ef83c3075a175c2e7888f25e620fc91886ff1c061ab44d984d5271218f43714235846a21dc1e183c7078a264c51e894113ea26e415289d6911f0ba41cb897a8ecf1d9cac7487790ee17742e7864d1c9922261a683e690ef038c43b926a90f303cc15e4877929a0e8c433d87911c5) (ReplayFast.packedGroup 6 0x43540429103062e42fc044873d93da42b218bc9591ee2016425689ed009a42b47e18265015a50b4056802f0e961d343a392b30e7a030c1108141065502160ec90d5204e0c5c888952f08de3f0c72792b71ee242b4042911c862f01dc7f380650bf2409c18b880f083610d42398f71223a00bc9e981b9217e021c39c9305083e1826a28905a862f01dc25e94c483b307647278f7083b3447403b9027005e06e40ec8fe70bf20c5ca97846f101e35f47e1912f2206111ca8843179fce444422c882300b2021c39c93052676543c85f93bf225d0766813911d037200bc03b8fe700b20764833807d00f6440c30490be83b3409c88e81b9005e01dc04181770396020c88e81d90102188c2328b071d2e116488841d99fce016403f910320b6111ca004077a04e076403a806d00f201dc8338f71220642fc017831683b344743bd90ad13da076488149ed80a612b20ecc77b215a07647b893cb217e409c0dc802f00ba1826223934283b34f2c85f805312b211cc0ec860922064354888843f12b2440c23985f92852203c897477ba04e1dec85f93e721aa27b4888952f094211bc7e19103223a02147b880470c110216132803b0372017c770808522661cec9598e9b0db6439a4f6d11d204e1dec85f89ed13ea27eca6d8f7093f7116454549f5a04e00ec21a847308ca3dc488196dd29a644ba4f6c0f7318d1dee3bd8823a20611943f9d6fb22551dee04490d503b23dc401d877b143a1fca3bdc1b9223918c62219322862f0c5c88e42b1825253520ecc06d021e52a206ac0dd0112395406a8f7108b619c431840d581124354087804703b219c489782b11046447488184410112435406a90e7297644da06ac61310724ae406a41d9808e022486a810f00da27d206ad0270382419a044c1d9220602247b880d521ee256451e91248eeb19dc8884749808e27ea11fc673225d035606a823f2221035606a8fe703b2440c33a84af225d08fe06a8fe703b2128488140d581123dc411f8fc30082018c14c81d9220601cc06a91110cee44943bd8ad109fa1dd43a480e5015644ac89b82a50bea1b5c3ab82f100511dee8888675225d03560448f71047e3f0c020806303b2440c24f8117225e185c9d78781256613f412f80d501564f9211fc06303b2440cabb8775249612349d7823e811307648818031011243dc4f6844f222212843bd8fe693db28f4892808921ee01744f696f1225e2b4612f93ff225528f60ec91030e3f19cc33b823f947a44ba044c05d03b2440c11f912501124ebca0b912f095e3f9a044c78124964acc0449545086a3f0c3d6912a847f00c402e81d92206119438f8ad11fce0a64a9d873b0e724acc925823f225616e43d6950d1f852b460ec9103095e27b4897471fa23a116438f91108ef70a640ec91030ef613f4895825f18a644949ff8ad1225e444422789ec98a7017422a8c5324960222568c1d91ab6440a3bdc05d0eea1dec9258741275e54ec897844f147b127c888471f83b2440c2508fe72a5e3f0c38f8a2f893e44ba38fc6172a0d07660ec871f1ee22876223911c8e3f076438f90f70872447238fce4f0e3d0cce252912e83b32b447b88a3d2222076419990f683b31c7c5688f71147a444423a81d90836287451792e321cd2b4601893d29187230c895471fa24a1c7c222911c811300c439c80888e3f17b438f4a3d947a19dc8924a3da8ca3f9c0368a3d1f860104a5781090eea54c4a5490f6947b50a4897848d21ee11cc9d2912a83b3187408b81111f863f9c132803703b264643c090f72566393c3fe9124945f2884813872d8e5a4472510c78b0f8e64fc99b4a1da23a2816293905b18e927ee03989f588ce028a4f6c815265e26824eed6fd2255276ea4389d78ce244ba4e8c611322650cc40d9027260a2674a0c9066939f6364be249c5840e08142a98c5c9387004400681a2937b0e6c168933e93730e84ad049b3a6021db2375cddf2bc90dfe375837e936314b456849a5873e2742317c62f32ad268e1a197e692530b3449445ad8ae216b24d0c05d275d267602192788d8f164c363401f8022007a2e6c5710b99263622099428be717ccc77498586066402100c585040124fe2fd97d08baf0dc449f429f85460a7a122c5d70489260e1c995a292e70e54be349198b1e24624b6d2bf27b5258e1be971e92530e6cab448259ce62092492c5f51b650c3678a830c91db0d3cae8421d843a23b248dc4d51b75243e3d9802691f30f1c38a82c49167268c2d148b18f360c1242dc3691b810a964a6885b0549229e10d821d0dd20f1c1c342a5854a253410d821705920094c428289245a0e241d488a7059262141d48217043622c2453c9550172238c45383b13162075405c8219042e366c3af87691096515417c82ff0f4e0a4c84e48a791c6246c4d042a5854a229c4b048b191f20a2491680b91b361da44258e70914f253442dc2c907a70e8445942a5929a0a9445383d30436085c16495e110921cd46cd80b9050a0e944aa8e9d10b5229e2ee85cf059239a447143d38436085c164888711c60b241c788a7121e21e448a42a5929a0b2443682a5042e086c44388e2854b0b2410b821b10da221c43c82192e3622cc152876d06d20e9415e895501ba246c1e988b092370e3c712490fafee5aca443c3a9110d23ce1c888d7859e4a9245bc2cf2ab5)))) (q (q (ReplayFast.packedGroup 6 0x1dc9f38fe700b2021c39d873f25164acc3f7833321ce366485692d3086a11a488e910309ce63d4a8790672e2a44ba043c003010e43da03bc08d29fa3dc400190f7005a409c01e80771fce016423187c30e86021e04384ad88a64472231c077011a53f47b8802d204e189400190f7225651dc199843521ce074c6ce8a47215a5c1408e407784060234a7e8f71000643dc0169027007a1284881843d00be021c39d928b1d0a01da101d407222253f41018463005a023409281d3148d118e0169027000643dca7e8f712222113c10190e71b3a42b418bd41d0029080ea7e8f7128a2419c02d800321ee113c046802d204e00f4043873b25163a14101408da9fa3dc4016902703565144833402d8c4a00b4b888f70805b00b4888800321ee0234856848d062d0236a289067005a4444046842381aa439a046c00321ee113c019842300ed00b6016808d08d2182488e4423b20a46da199c00321ee1b6c88e8e892265080e36d9132805b00b406ac6dd226d00b6016808d8c4a51dc895402d805a440c03f93ca80ef44cc017c6d7226d00b6a7e8f7100be10d4873800321ee447420f87c70f9e4a2c3a18e891d8a44ccaa490ac802b12347e14003802a3dc40018e4f2249000e00a8f7100ee11c4888802d005e19dc86a800327ae42fa001c07700061f3440f808c816b10d4aae402f805e42b400a8f7100ee11c4888867721aa03544ed90be800700547b8807708e2444488e8435005a440c3088003283226348338fe7133a043c0bc4053a6ea440a017c077002a3dc423891110cee00ba016c0151ee225642338077224900560299125066642b400a89ed220500560018053224a0ccc856952921ce395c028842320ce514485f812f223a06f410b8e5908c63f9c03a8c7b002a3f0c05a802d263e14240d3820309f6550a231c333215a014c89280030846419ca2890bf0c3a4474223952921ce06f441d912f0c3e118c86a941d1d2e3f0c888802d0c61118e6df95670f0d108e0018053224a447419990ad2a52439c0de808302ee0744211852720b62c2a211c053224a1cf4199c0310006014c89285f900a212b420a910308de444419990bf0c3a18c2199c00300a6449488e8051095a440c2fc8415086a5144833905b0366017c9e6842280a7000c03b843500a642fc19991030c2226ac899911d08c642b46c08817037a06cc40d90e720ce4c1403d93e927a9118e0018077223a014c85f83332206184421a86070c16549caa1807b21ce138c394906680a7118c029408d886a000c4d591330bd25572029c077086a014c40a90ac80a702340298002811b01dc8738463086a02340de911c88c7184c03b843508c6000a390ced522390cce03f833283b30764856460b8666000c303952721ce4474881861100ee10d400181bd011a118e3a089ab103e528c899433380ee118c88889d700ee118c88893c702f319dc86a407780ee0cfc31a800329021b8a03bc00321ce01dc02990ac80ef439c19990bf00ee3dc4305800300a244740bc9067251239fca2b807b0b8e4f5420b859309ee648a305c1a91b021c82199c0771ee200c40019481226617a402e83330352447422e93a12ab90cce04490d500ee3dc40188003290244cc2f48635223a1174aae881d0dbe4acc1f294bd044d05e622e81b3160d01de107800300a26544a2493fb038e42fc833805700da01cc05380891fce440c86a83f3326e04548888fc3088226340568037160e1f1c0bc93c280a7181ca93402fa1aa014cb21912a8007000c86a8077224a409c88e83331ee2117401791030c16439c315874b215a014ca9c9289226642fc2f488208e9701dc892800321aa00bc881862b223a0ccc7b8845d204e17b43a58821217d1d2e0178721a512440a315c6130c55182e017910300ee449488e83331ee2117400190d5204e182c8568795257218ae85f860d225e0ab4947460b80ee4494017910300064354895827b2dda44443389365225d00be813911d06663dc403b912508ba017c01790e7284664e2017c077224a409c88e83331ee206e4017860b215a014ca9c91330bd220f2305c1b91b010cce88e8333215a18ac8818077224a184430585ed204e4ae487393b300ee4494308804700064354a0c906728925374238810f222226347f3462ba23a0ccc856902700ee449400190d5008e182c233862b21ce0bf462d86e30d4e177a315c073014604547e1810f1fce02b42f6803b041e5124833812900c225943909289103a557485f460b808e000c86a8077224a10d422284572206444403998e48667000c4ee90d4847f4cec85f400380063f9c03b9125010b19dc88886730665000e03b9125010a000c7b884710ee9000e0428435000642b403b9125204e00eca9d873b22564acc2ff87fd04be49dc11f4085800642b403b9125010a3dc402c912b0f5a3f0cab186770ce61124888912f093e440a042c04728da44aa001d027000600d418b400380063dc4042807125124b3c881862b225e4adc21a8e2b062f3f0c0ecd705225502160018f7100ee449485f94170f0e1f34a789103131a444423892b68007181c0298077224a409c04281ab20ce000c85f94170f0e1d04c7e98f280074a2403d8247259e440c148860b0892000a042d2b7010a440c2318774810b4adc21a956f0e724c1402c941e80ef409c03b8fe703b2) (q (ReplayFast.packedGroup 6 0x17f432082b08027004c01e470f802631ea362c0131aad1a7e00987568ccf004c333466580261b12326c0131aed18c60098ddc8c57004c6e544a38026128a308c013145118360098a248c17004cbf046098026280a303c01313fd17ee00989e08bdf004c4d745eb8026267a2f4c01312a51796009869e8bbb004c4a545cf802624da2dcc0131265141e009866489fb004c49144f980262462256c0131225118e00989008847004c47044098026236a07cc01301f10fb6009889687c7004c43843d38026210a0b0c01302c10e0600988048667004c400431780262192187c0130ffd0ac600985e48053004c014406780ce4f3a152c1ef03e20da411fc55325d508d6274803b056108663bb856c842f0efc92241fb898a6432009c23512c2004c1d7895a802708d44b08013042e07ecaad402589866442009c9150026009410c8960804b0ecc012421784be0a94aad40258722004c10b98cf129a0a94736909f07b2238c01287b4846b004c10cc3d3046907ee4a6896100260b2c436887912a103561c588a8804b48e43b092711c0e25cca2a894d0276255434b83808027004c01280d512c1076607a8c7281ab21b42ee85cf11e6254416a864c804b004c43685dd0b9e0b64326401390da0094009870305ae0b641f1894d122a25441cd86f51c9620fc45392312c9e25e2009c86d0026086437481d903f603520ecc86d002608640ec82dc802721b411f80f512c2004c9d5871a847f0b2411f41d981ee076211fc96100260c3a10dd10b13e643ca10cd63f0e35080e1cd95bd25e5076610c821b07965cfa0bcd22102f6542a06ac1db075249aa046d5c72c3102260bb9778810f0f2c3874085872257ea02ec1b503623daa01ec69f0079014e26a858f085a648a01fc391118d00f62ba8833247d00ce944989c805f08ac506402d8252018438e401580c202b43924003800643dc00a9125005a114488e402d800643dc01990d5005a4444246912b296e3f0a016c02f1ee2000c87b8015224a17ac01687390e824c1440f993b007900b60178f71005a0054892800321ee00fc2508425085244747f380591d8654fc81381a903664b1c833403f800643dc0178f71002a02248924039b2e24baa019c015224a19cc8978015000600bc016847f093e11ea017c02f21aa00b400a912500661844881846b0ee900ce01790d5000643dc00a91250bd600cc3398677225e444424f8053000643dc00a91250bd62074945840909c6206c982802d08d6447488187a11d225064899902720ce07043c5812f0efa42b2019c00321ee00e47e1803f03b100be89596fd215a00bc8979487217e00548928613000643dc01f940f22661e8488e402f802a449400190f7005a19c4888811b08d644744e89102805b000c87b8015224a17ac0469103005a18dc042862b005d00b60469103000643dc0168f7100660054892881f0e820174043911080bb000c87b802d1ee200cc40f8741011a0174881408d800643dc0168f71002a61f48924089b0fa440a043d94f1fce12bc4eb4085800643dc00a91250bd64dd401ec637007a440a02ec4a12a763f9a01ec015224a1834517402da23a0054892802d2206184400190f7140a141ca199026805b00b494490be805b00b4856912b2dfa435401e910300ba51947f3405da2560054892802d215a5bf404290d4807b00b4856912b2dfa435400a871f224900be0bc9110805b0054892802f103a00b2017c00321ee00fc00a91252566230c3fe402d8006512c87b4015800643dc01690bf007a3dc401790ad01124354043902700ba071c04680a7326e045400a9110811b00b485f802f215a022486a803d1ee2021c813805d038e000c87b8475222244ac2468fc3022a405a02ec087204e00bc856805d007a3dc401690bf000643dc873911d011a11b488188391442419a046c02d217e439c043902700ba00f47b885072a36419a043c02f215a017400190f701aa1cb4873402fa23a00f47b88077220655cc10b805d005a42fc00190f7005e409ca949549010e44cc28485270bde139499b806f025e26743e38805251608fa017c02f00ba000c87b808d21ce44cc2f795750a12080a046c03d1ee201dc881805d005a42fc00190f707da023211fcd031f85080e01e8f71005a42fc03b910300ba000c87b8087204e00bc046c7bf2265021e873802d217e00f47b880772206187402e800321ee552489984e50e521e0c83340778bf6188c6ba405d800643dc88e8439220610d43f9403d884600b485f800321ee00cc01e805d0f0e1d04390403d807a42b400190f7086a10f4881862325a5017601690bf000643dc019805d010e1f0a02ec02d217e017400190f700ee02347f3803d215a447474491332a92409c27c85b9100644ac86a827b27fd01de03b9103007a42b401690bf000643dc25084af222244bc4d0831721a901de01690bf000643dc01980770f9e021e3a1872080ef00b411f403d805a42fc02e800321ee00cc01e8dab204e01dc39d873925664c1427e952304be021c888820309424cec8814203a26617dc12f924b005a023493b912a811b42fc89789712a39021e00190f7005a42fc04490d5006612347e1912b00924ffc3c2912f2a323f9a03bc02d217e000c87b803d00661c8201ec003095a43da016c203011a53f47b8800321ee00b4813803d0c4a) (ReplayFast.packedGroup 6 0x4b940ea894b144e4da425e89530b0624ec2528e6e8e2f1c5c6b54113822607643cc8a0711f6076446d89310b12075c4a581d91416160432884bd12a5236e0ec8e73138e516425e88db129a230246dc94b03b2282c4d189e48f331c64af481130ca624123b7c94b0b021614483862b1279044e4a58933022615e42c09599144d044e08989330ede0d44329893b07821c640ea83f707ea1d443cc885110925f2c37f4113926639bc2c6876f26d2519cacc811311151dbe49981d5129616f43298a271432232c46d85810ede24ecc83817710791dbe2c083c10ede3732499c1d9140e07642b8893292ab160441e4951892206dc277494b929607644a889310b7a28042608955271a132cb568571220e230429e8a0692ab07644a5888292a325440ec85bd129628040eb85850982254e1f883f707ea56424a8c1d9129628544a587ff83b216f450096290ae61ffc47d494d90e2248c47d929d130d252e2c3894b0e3265ca4a5c3f10b7a252c38c911f21f258cc96a8413224e011c22e8f72929724dc2de887111fd24de25e93688fbf1f7c3b48e8c92674e34441492387e20fd4ac392f2923307540eb891590c623ec38188de907b0fdc1f9883c92274eac257985a9203241c35788f491cf1544471c50f1c252386111856e91b7236c29e8537144d236e465852f119d231e25e92fc8c9b0ea491380c907ba034432648c387e20fdcb0c869b262d21be3bd95469037104c208800d312d07660ec81d7103621bc436488587e20fdc1fa852f091e06dc276486d87e20fd4436486f90de07641d985bd09822214af798cf131121be2de81d910de244443188c3059e0b44475960b11cd230e6f481d8910b13044424873829a17720ecc8c30b1a21cc2de83f107ea0e4437a88470fb6123c24a84c1017223fc442857303b1230e2de83f107ea24d4260886c90e70e3c2de887310e2130449a8a23110a0ed4ac589ad059e3c8a439c8710b7a130449a94c1110921c61f883f5111921be1d998cf03ae0fdc1fa96712ab61614167886f0fff0fc41fa87fe90df26b44428a232c1626223ffc4c1111916f61fb83f50b7a1ffc43784cd10e621c44a485b507221bd442487350b124e3432885550ae624ec46f975303aa228cb38809d0b0224f4454c42527121b4423e487190e221bc2c68a2d10e61ffc6e083ad1332195c45388b7137d229e2c08701112f4c04428487190de163451688730ffe225c26680f510e1225e51c89b510f30ed445b487390de1334a2d4871884a4b42436c3912b0e1bd2432c5553141210e2aa8dba8fff21843ff483d8ef61fac28a4839a5e620ce42387db0929208e6e088628fff16f44418931099a1ffca2c88fa8fff220c2de89311066230426685b513ca078c38988230ffe20fc9188e032d5a282a419c1e3110613342de89310b1a1944503958b134e20cc50a83bf107214c49a68a0b0aaa1ffc41f865f246225fc37e4839910613342de89310b1a1944503814303c60fc41fb84ef0fca21143ff4833910616f4a608930900b54ac24847738b06075c1fb83f50a621d44419451b87ee0fcc357851a8aa3075c1fb83f50aa21dcc0fe45bd8b7a35ca3e1c425278a5caa3b7c76f0e621f0a2dec7190b7a1c4c40285851192244450a83b324ca0d144fe48058e3216f438988051072232447d483983ae0fdc1fa87a90ea21d7c3b68e0725ee20e241dd7a903fa0ecc50a483990725ea44fe483987e20fcc0d781ab21de43f42338f6a90671fac3e1481d8ae616ba31bc6c1271116f62de85890c6d20461f883f707ea1c163d487d5092918de31b84cd0e0a075c1fb83f50b5e15cc3d4883f26d21ffeaf088fa8e0b13342da85790b0616bc2aa85570e0a13342c29369142918de26398d10b6a15542ab85730c6e16142c1889b0e0b131c38b8705141518de0eb83f707ea1ea441f95e110c516f62de8d728b8702740e545c18766170c2e088510eda1ed470981fd27e25aca2dec7ff03ae10d42cd88110e2615143fb881f103a63442aa84350b8216f41f9842527121b4431b90fe8e0b5cac3829388902363442b98589098e19440eb83f707ea160c3d4875f107e4c244088713146224442748e0690230fd40eb83f70b061d443b6885107665f323ffc7ff1021205604e811e9023131c408881526d2282a40ac4251029208e50a85d5113520561f990fc90230fcc40888149043075c1fb83f50b0a378c3a880dd0eda5ba240eca3910371614401481583ae0fdc1fa911f0e2628e42c296709023109487e480583ae200e1fb83f52ce120062128de28fff160c0eb83f707e60fd43fc87310a2a06244ae47f3ab4a1fe23e1c3f707e605f428a47bf8b26577a3d0c3371ad11e561da8253071a38fa3c5c78b23b210f48f8478b88aa11248e147859aa22f544148d148027014c2ba81db084a004a3bec0530b1e15d40ed84d50a424e24009c42f04464d7c242848700251dee1fa83f70ea11dde1ce92948eeb14ecb0c98c9109215243ee88728eaf01e496f474b829a128a035c06b08724f049dc88108e7f0e34c66473d8afa15fc61a473ba9f607a239cce0b0a762722396c25b016d1ca6014816b02e203246ed4725875207d2390c255058d1c2e38a870a80471c4c011471f8c7e5eba2f1c117008201b49a583170bc51a7631098d929c5089e181869d044d1c76084972e807b))) (q (ReplayFast.packedGroup 6 0xfc41f98653146a21b425e84c1143e18dc212856509b65ca48df91e90bfe199a329c4c310d912560db81051472226c0898a3f07e20fdc1fa8653142a1c0c4a481d70afe1eac3fc87db0fca125493f83590aea04ec2778a30892b0fc41fa80b90929194e0898a3f040a252400e98c113fa194c51888c313be1a5446c83451db11a560ca815b1b61194e4fe801d137e0e440b4978b13be266c1a08515a5e60b2cc0445138b260762276c1d70afe5342153c4dd0332054ca4741058226242c082857d07ee0fd415384ed0ffe237a276c1f912290a9e089890b020a15f440288df036e241c1fb83f51ada53443b982a711420d1447a42a7832a37e419888f4820b244408288df0226242c102c57f10090416089890b0986081447d83cd036e241c2c881131216169c40388130f261eec9d580dd020a23ac15386570d821c42102c1f907a224520dbc1b70226242c2bd8805036e237c10281b7079a208a102c1b71222144c47a41b7836e081427685150af6130c1f883f50b3e59dc40488750fae0ea4b3184908a2b044c44a45138b020fdc1f9851289db056c0ae81130fb2194c5154205836e13b40f9967b06d60da406580c5040a02e408983f107ee0fd428a894303ae160c38245158af6201444242058d2a039c2e7820489db06dc3f984ed029a056409d83f107ee145427787e10fd222140ad81130ca6056c0a6815902760fcc4d8817710fa146607389c48a2b044c515893b01ce4eac4f78a310d5e1e62276c11307ee0fcc2768a2b127615ec44281ef054a0ea40bb898f0a2a4a0497944ed82261fac4a184ed0196031445f8519141d13b608983f107ee59140f789d907521a6c4ca84ed262a39ea45fc11307e20fd405c80cb018a033c2e789951bd626ec24a8ef72ce91fae2bd83f707e62214b2281ef075222fc3f5851502ee0a944618926917f0fc41fb87e3247213b434d92f31301221605c80cb018a033c41c85cf1bdd20e61f883f51072247228cc5cf0a311fce0db858303ae0fc41fb83f50fe6591405c87048fe7160c0eb8805022628ac3f989d881cf03b4073802890fb0fdc49d98c9124d21be1e28462907b0f2407c82048fe70fc41fb83f50d361fca0dbc1b70226234c2bd83f707e620f4356982b0e62202c08985a311a520f608988d307e60fdc41e982b0fd615ec1fa8f290ea120f643e88d90226234c2bd883d10de05dc9de88d8907b044c469857b107a075c45194c110b921f635788b890df228c402c3f707ea1ffe0eb94d08f3315ec1fb83f330561e6439883612ccd1dce1c88772836f06dc3ecc57b0fa30fdc1fa8e4129a11dce1fb83f511660d84a6841f58b3207620dbc1b70226242c51581f5147e1dcc4a181d70b0621ba3b9c1130b320f3431883a9132a39cc4ec81d9141e146e1a389bc83eb044c73989d9134627da0ecc3a3078a18c20dbc1130ee6076428d890b12861f4444a8113036e154c2ac81f50ca7230c4ec41f589c6550c1f883f7074e619c9a881f50fc213bc09d832503de0dcc1bd80c52e6a26da0face410ca506de08983f107ee0fd46b889d9074e3bcc0fa813b017213bc0db84948fa30fc4877451b83b2390428d452980e6625c29445bd80e651c228dc653100e374228cc3c5047e525a1f7c9a50d2107663b981d9022628fc2bd83f707e6374440387e90a2a05fc4fe41d982260fdc1f981d9128615ec6e888070fd214540bf892a83b307646da86ad07de0fdc1f9982b250e37420ecc71507e20fdc0ec84ef0fc620246e883ee83b30fbc2bd81d90b450fbe08994c1112907661fb83f307ea201c40987e90f521eec28a836106b605fc0d683d713c9044e2de85190a36236c0ec811307de24442b9906d292e02e409d83f107ee0fd44a843ef83b216f449983f30b6a0fbc87e45bd8a32146c49981130b7a1f442978a231ad623fa28cc5190fa3252c4b7476f828e13ba28cc51b0a321dbc3e885830fb206244fe47d983aa20f23e8c58303aa07643ff8d9e8edf076408985bd0a5e14c451188c52cca272cbaf89e88a33146c49981d90b7a1464511893525ca3cd473745198226146c46d81d907e20fdc1f983f50a5e1dbc3e889491b3e1ab424788850faa1a6c3f489270a3259940bf88a28fa3146c0ec87d10e06226a3e8c1d91cde16f49728913094a236c1f990fa8edf0764495870310f9146e0ec81130ede16043ec81d50fa2146c29789550f3205dc35799071255146e2c0877b0fd607642de8935320e05dc28d89e88fa31dbc2c087d903aa1dec3b685bd0fa23c444f447d18fb20f043b78581022607543bd876d1b9a194c3f087d111b607641f883f707e614bc230895509de020c0bb8189027622e41a881c88fb31dbc2c081d9022616f41f883f7100a075c4a687d50fb21fa43f288bf0ae618aca4b8935027614bc27748bf83b2044c2de83f707e623fc46f852f117e641a4a6c8db07e20fd424748058ede16044a9476f83b2252c4a689070ede252c0ec862b127a075c83680b911b60fc41fb83f5100925364a681d512a7236c4a9494d929607642c2893d126f1c0c44849338e32076246dc93703b11ffe356879883b3044c4a581d90b7a0fdc1f98a01141614bc3ff8a150b022794289c3bb0d5e144c39896668ca70fdc1fa85810f51044e4998653022521be0be883c8f330fdc1f9886e8227044c51895cb120a) (q (ReplayFast.packedGroup 6 0xfce2fc866687db19d438043658b2a357425689cf0e190bae36186bd056107ae26a881882270e3c0c485831bfd001e089800712e9059e2c7842d3246149cb379830820b07ac0b387d10e1e0fb403c87be80371b0400d8d92800f001c43181051222530446f857f03ae1dec2bf8866820b001c43183f707e60d94483810511be2454949890111d637bc32f817705d50416003810506ca241c2be879886cb15f4003836507ee0fd4b5688df03ae1d444334365800e0414450853f0a7614d447f8905120e13541b2863712210d9600388a1000e218c2be81050a76241429a890709aa14fc47f83f707ea163c21284c911ea0eec3e188510ea20d9448c83451c710fc6b4c8eee86c310bcc5041f583e60da4b4d40098efa004c9c598a0800f0414003800903ea0d841f8853b0a6a28c447c8a2687e3236446588f90a5a233a1b0c1f506c2194c46043618a7612420face7306c20fc429f853503ea146c4a481d70afe1dec3b692f713f9146e47c8715127a396c2bf877b13e21db497b43f191b223e438a88cf1cb61a442bd877b114622e43b68f1083eb07d42a8436187ee0fd41f8851b11b223042cc83cd0faa18c446783a90af622b4c6783612ce1146e739853f0a6a15442cc83cd0c620ea43ea8a0b13a6146c4c847d58b321a2c36084d50d2b244c290455194461a2c51c43f19ce60fdc1fa83f11292236450a89df03ae15fc1d987a9121d0fc673983f107ee0fd434a81d70afe1ea43bd87b30eda15444678f1111711a5645185351279154629a8a0b13a612561a3986287e31b043be4009800e00242a88697092a0fc41fa929d1cca59ec05c8833261239ec4c34551892a39940f9954b0712194c4af8a0a892b28c450884918ca6281a004c105000e138c3298009092212543f88a1513be38f41cb8e0912911256271815b21ea550c1a783228923041400384e30ca600241f883f707ea1f842a883a72c8a144c34a80b9113612443ea8e2f092a1ea23eac04d26a112461f883f50faa130c24845518fe2285471e8351129207342bf817713fa0ee42a847f1ad7e28444e389310fd70e5c70447e18d2e0fc41fb83f50276056c4d584f31c5e1f843f287a9108a15fcb0c89272d7e277a3d5d6190b834c5427944958afe23e449840098012284451c852d1461001e08280070afa1eac3f8849503e60e24c8a44958afa1eac3cc87f10a6614b450c84950fd612f42e0809d1bde37240c9818f09451fce42d81f28fe314d429688cb1ce625ac45a479987ee0fd40eb95a70f311fae1f883f707ea123c3ed88471b0a1bd23d5c57d07ee0fd43d5893d03ae1ea43a88807107e21443b685a52c9a5ba425e865701ba511497988911cee26423d5c7ab126e282a3d5c3d10afa1be440181130e36396a3ccc3c111cd1706448852d1115125649e852d12750026505852d140d001e24a857d07ee0fd400381f3253a59ecaa58369071202e434b969b0de620fc3d481d71071001e24a8105000e14e40048e3d032a5a6c1d686950b8210944e58a0113d21d5634d89668b8315f41fb83f307ea149c35686ff10a238d43a844db815e072cb1e80410051002629c857d0012136c0ad85c1069607340bb8869078215422e0d2530aa61554a7f87550b8224d23aac57d0df20fdc1fa81d707821d44428876d0dfe1ab4292817710751706b2280b902b620e41a780c90d8a074a26dc57d09b60fdc1fa89cb126a58640eb95fc89b715f42e08807107e1694b0c84bd124e109441040098afa144c26d84c3001117061fb83f307ea1eaa26dc4db0afa0fdc1fa87a9107e586440189c68a27056ca7f96450946065c04881ca89b7075c48b400987ee0fd41d1800924621ea40eb83512c8e3aac490400987e20fd43cc4007892a15f41fb83f509b6001c5038e3d1276075c3d48807097e1692003c1a90a1215f4004800707ee0fd41da83910b8224ec0eb85510a261ea43a888370f6621443ad83d70dfe0cc40c645c1ad5a222a26dc4950352142408285430fe21d544178a19035214242be8009000e136c50383910a2624ec0c581951bf2200a289c3f707ea075c3a885c089b715f41fb83f51c7a144a24ac10509b614fc24a87ea8a2724ec0eb83c10f52201c28947eb8a7625a2289c57d07ee0fd42d284bd0a261d4442887c38dfe1c0435686570f85144e1f985128f571ea4289c4251c6912562be83f707ea144c0eb83c10ea2214424a45138aea15f4289836107760ed43d5893124fe02e440847ab8d1627a2289c7ab0a2639cc26a857d124e24d42c7842512560d0c3ecc2e91c711eae2be87ab0f6648c424ac4950dfd1eae73987ab0d16272c0138a008d17164c73984d50aea076c3ec923f07ba14040f886a506d20dc4206868b25d602c41e947d98b2613540aa81670fa23b741e9802908561efa3e8c59309aa15d40ed8207248231cc1e9837928291eae49380271261136e26184db124622b226dc105098621742be83f107ea39dcbc58555119614e446284db0f331f5424744db87ee0fd491887a906c225fc37f4105820a136c102479387525762382c4a32c9113b61cb991489b715f43e844958d5a1df2102c11312e906deb998408820b04140db8113092a136c1028a3511f2283a102c4ed14161c5410283ef127913b647c83f707ea1c1427689308ee7130c2cf470591f2530444144db8226) (ReplayFast.packedGroup 6 0xfda0dbc0d102aa1b0475496bf036e0fdeaf88637116a25820dbc729098607b42bf85a5101248e477f820c82ab03440aa81b6803f007cb9988c5143506de1fb81b6885701d494f43f781a216443609679085623042128637278a1554392870f28d612ec25e865715120fdc54147298b361ca2215c42b0aaa4e24460c59b14a61ca626784c3220d055671486c10b221354290807d0aea05a470a83a908560554394442b87520f720dbc0d10d82164429389690a4a10bc26e896e820b527429184cf09ba23d2068ca93036e034446c8105085638544b2857509aa2304004896794f214fc52248c187220ed42be8ded1ada22cc40486ad067e48e4984869709fe522c371468ba4721a2a215c755118210ac1c8857d2ada248c2d284bf159e586455a4923876a201c79e881291830e441da857d1bda22cc4918970820b04140db88d901a223041c883b50afa294c6f688b312e2204c3dd896692e32b046e28ab092cf28241a08a4c91b315f40db80d1158e12fc2d288092472083446c800914ed23660db857d01a22b1c25f85a5101248e4082820c836f03440b481b7159a2b6456a8539097e169c40987bb11b22b145048a5892475e9c40341b7836e20062be88ba88572b0429c8abe83db29e429c8a7a836f03440b4895915922b1c201859b0e3643e2068c3a901a207cc0db8acd15b207b455d869b12ce2b120f6c8d901a106de21581ed12b606dc4b9875594f629d43aa8a728d1729ecb0c8a7283db03440f681b70d151f6644b8f1e83db034453b81ed0d5a1a2eaf89811124507b62be8ea51c26037442b81ed100110ae46080d181a205a42158acd14b22aec1c883470d1662ac53f83b31bfe05ec562442b81a205a470a8575075225c49a783dd0e5210ac2be816909aa163c0048a7714ea29cc1da83410fb125c634580d1919661ec48b80d130d225c43568973ad920ed42be83910b365ea46ff876d067e48e4984869711ed25c644b8e12922f296429d8ad881a3034448b88cb30f606de1da857d0d5a225c37f40d1919661ec0db80d1076a15f41c886ad0dfe21643dd83d7305e291a465c59b32dd083656496191565034610680d10752232cc0881f6841b1b1c2c983a9041a149cb4c896906ea10ac45a81f7016e17a248bc917271125be45a872492cb259475349238752056ca7f892292d31554a814965abea552a4b0c5550e49257626a98a08eeb296456c8abb028a296456c87751575256e566896b15651d461bd8f0286b70d6c3a849599d5e25b24aac6cb0da60c824a9d59b142d25460cd83d30f8202da465c1651195034606480d09197066c0cc88ca929b102426e894b894e62824a4c6390c760ac24a1c42d0d86149a49ec53f0a76351a49dc345068e33e249cc1450ee924de36885268f171e2c4ea49358aca5caa068c0d107a524ce2ab80b692634f1423d97f4925710bcb794927b062628211dc38b0475004e26a8013314124060cb8900924707dc45ac0c9116924860cb852300e6072a48ec58f31424e2c2904919a5ee347a004c4d50011245e1d4855509ba1c941ee80d102e124562bf85a503d6201a489ca09184124461ba97350f81243e1d78c20921710bc2934907805257c436988e6920b12fc9734901832200a247fc0c9050923ee0c8814d03992366b9988d891eb1b1423d48eb8f820e1a473c0290d8a59aa46fc5392e71236e261961291b3056ca7f9645019200a40cb8db091a70a1414485f52afd15262a498c8820b0ea42ba8725020a0f72467c3431271232e1e988c58f8220ba0dbc2a7036d230e1a08a869183197445c48bf8cba5a740ca85270d8e4e0c03c8555005202bc39248b9ad360dccb4e819501f6177443996608e5714ec6a7427f9f8a09fc86b45a18e561e1a24bc539080616844fc84968e770e3c39d48b581a200a2456d29319b520f61c7838b174d06fe9498c38834705140df40f980f6068a01cc3c904aa0ea432e8039107a03e42e79747248100e60c7814d0071228e37099030dcd21b62b9865d07520c5c1ee801710e520ce1da88328cbb0ea4c0e460f90da1974307867e91430d4496c482ba6f220aa44dc65f042d22569379618912303242aa85dd0b9e04e2445c2d332d5171639585c4910b0d4438a974a84ef09c413b83869107056c0e6487d82b203441ac4179876605e243ac3b5075e34b2410c139005119361d98820805b15cc3264007800e00b200ac0070029052e003814a847b001c11e4871800e36ba005c0070015171600385c48e57001c395486d800e4df2434c3b902f6218e0a1932690bb06cc834485ba3f24afc8e2483b856e4b84a2148398762633a419c3b119e120be2439744834749640d14823877e53d2410c3af1839206638a959e90230e8cae14805878e1c54b1a4803900e48d497b8d2c87df1c541f74247acaa091c03d94948fff48c4b6b47f9874657023f8c7152bad08feb9992532c8a056c2aa80c90b9e08fc1b981390bb91aee0d09054895b165438686bb09591f861a7954e8fab57e450447d1876a0b3c9158eaa8eff1ed44664025877e009233dd23b0efe19ea3dfc2cf07624bc23ccc39d32291dee38992908d230b2c3fa4653ac9e588c42843358782075c91a9231066a1e9a2a8c9971c4d146e1698491869a4d021fbc391059e48f21fac4a3303508161c796e6800f081400384c310e1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x34e2d388090ec2034c1258b9519b2382c59240d39a7a2f047058b4c81572a940128acc80d352ccb3c8068811721440f3885680d734642018d1680d30014068859b14ca2a94261824b159a0e74c8a86f50afe212453b87dd00d201aa032c477008e11f2002c08b0a8659fc00297411cbe397412a829101a20e9417a85090b3607dc21a84250b1e4a4c882841f0f8e1f24959874d0452019405580d309aa577c9c4941102ee1ab42ab820d097a5caca1e8e0d01fa0aec4e040d384aa02ac2c78e5f074a0bd42bb80d3045a192c32086150e3d034e12f90af050a17cc9e490f881570bd412f802b045608848574065874a0a1c145952d0456034c7f480ab00ca0392114c25f059244b413d827f215e00dc98785f30452449c87c85e7129211bc283921e8c2b062c2114543a96659e404543f7875e0ec45514107a72e4be2045c00501160d3c08381f707ee1b04541887915250fde2129105086a43a488f80030dca57c496593eb2181041e2cd87fb020d0836c49820d14fd041e002808b07ee37f408343f7800a022c1a780ff2be25d042cd858f084a3bac0bb81950e36199c1fb9376820f0d3c2cd84cf09861ca430a96bf11a207b2045c0050116041c27184d50d52447c28481f7086a10949c49105083e1f2c3e687ef103e150a083c08b223e041c35686c10d29022e04586c12965022e08384d50116166c38d8e2902ee4e24261872912ce15fc39b9222820f230477581770116041c39383f7897a0834536408b800a022c1fb911f0d821ab428481f7086a1094882841f0f961f343f7881f0d2a138c35485438a861b14c1798f08d8b44d488f8817224d1a563ec891687ef166c3fd808b81a2022c1fb911f2712135448689170afa630444b87c3097a1c242d2853b10125c6c521406980d21c6a1fbc08b000a5d042cd83f70e35022e0fb85930b36022c4604619897e2afa30ac70930e6237c36645bf89aa148403e93ac80d3164c26a86c10a42109403445bb876a243a268c3af17fd01ae41a86c1267a4eac00297410cce0fdc25784a5045a1a9c261896d21f6429488785a721da000c85b84e500d50fde21286c127560f34b3c8eeb0d8e5a6c207401b80362b6215fcc2d0a762be20c6c04728d9001600284d509c60344284818d03ee10d42128dbb057e447c882841f0f961fbc2a181a9272e0fdc32a9028883f107c99d930700ca430430a8fe929a644c21fbc7cb0fde150c0dd9786857f13546dd8425086a014c2718509250a06640cd911f2526441495190c126761f2c3f785432f0e06ec0de90292f7a3dca0fbc59b057d063600284d50b36063431b871a831b166c2c78005031a05dc04584c30e3659e41068a7714e629c41c588d6831b38a438d408b89aa1c6c034c6c10d29006e535882915750016068801b084a00140fb825f0a1201a404581f700360fdc2bf800502ee16ec4ad81b707660e446ff408b83ee006c212858f000a166c4868df3032a4a14775808b0aca137425e84b312b603ec362847d036e63c200dc00501a2006c88f81ed0afe063215fc4c32ead06360c6853914d213143bb401b81a2063426280d1031a07dc6f98005121a166c3848539099e47ea002c1f700360014212858f3002166c38d83f70d823bac9e28177041a12f4b9583f30cc2199c0e28949057e11da106c57f0b4a5b2c4038d89157906365338acf10522ad2002c59b0036130c267910703da03442bf85a5101248e43b08807246a166c71d81f7220e06a42c7825f0a121c6c10686f90d8259e46d092231d52000c06e806102ee5bcc292861909a216fc3d48831106e120c3a3875b2812063480e9225000a05cc02480c31f79006e0fb81950b36006c38d470995b2092c55446cd954e092c56a46b38d661b3421d93728d9b43fc22a8f668d6743ac87884491ec9186619b86b28317077cbc14105808e01440e540699b763bac26e84350352447c882906900d2107c3e387cb0fde150c08291350d9e07440e6809b02e5041630c84e5205243e402881728117022cb58969c811707e46dd85690ace15547758425086a06a4284949d3062369c4a680fb0056026c04586d50d9a63c423781cf009e1c24082949322ca45a489d927d22b104168f691f3227a49f48e1408b9ea200ac0d4858f0a120414aa180510e121d6420f87cb0f9e4e3c3a1818b011604a47a64759a08a44f43ac8f9e8e1342548459071263e3d722ddc425220a447c2c79801086a142437c86c10e12000c33089490b761b940e190288ff71b0438d441da18e107486646b3a51e42da0fbc0d10b3605bc46181f68c334a2c9598e85130a43e4aa190ae8b77186498387c70f964a2c3fd86b30b761a0c7489135302a43e20fbc1f70e3640a2461c8c3084a10d4068816f0b36163c12f86c12cf23bac9c493c5300204dc20793ab2f620674330866700de25242f389312a8607dc809901b26523d22207c107267a102425286610cce103c4a48476918703440b78a53203e07de6cb8a6914aa050455b4155aa6e57fc14640d18752055406884d50aea38540ae896503ee03243f0c9011b751d5623e84790e4b17e496243f3884a5cacb5783f308f913e61d488b50f8205640fb43f78eaa29da0dbc8c3150903460aa80d10d825afc2c8859b07ee133c0db974102b61f8426186670e2213e41d680dd1b4629b21fbc6c11d52) (ReplayFast.packedGroup 6 0x16ee1d985ba8ea70014547452988ce14a238ec39f10090c36036871c85a74b6412a83c305a6038c1d0830c8e8b163cc21426b871a09aa342c3b31bfd17161ce9908848b108c122452b8ae228ea230c38f0fa10fc61d883b50766302a070c8510eda384cb2697a92dd21ab432b817701ba0fc204fc58f084a600436086371dd64f1439384dd2e560fcc03a86611292019401480eb013d009e1e08026800f130c00340df82824c9a013c4250b1e48d491881ff03fa03740bb960728d6195cb8b852a800f009c070800725da2f62003c0e1000e009cb488b2501be3002070c8f301c106b61c79225035a5aca070c24b004e001cb4885a5100e48d407089191855101e2018461091e06ac6fb4405819e4cd20a4c407080a1712070c027029214240708aee85f3092c58f4149800e092c5a64007800e4bb40a4412b8f762332070c3b30afe1694403923503fa204c3dd88092472368407081d71e1a0e443799863052a1ebc34282f90255183e09480148293001c013814915e60e4420ec6f510921f742d3853f0a76300c4be8c04829323cc003c027000e2c94600857f01bf1694403923525ee332a003c027000e001453b857f11f9001e30783bd0afe10742d280e101be201c91a81fd000e030e2bf85a5100e48d4404923910824bdc005d2f3193d001e12f81770afe169440487e30fae201c91a800b25ee278cb8d84ed175a33d406793351a3214ec3608eeb1a2e01ac24b848f0a9e13bc01a80070e8a030a005c1770afe169440487e30fae22f459d971b030213b45738b33019e4cd45a386c11dd62d14c628403092e123c2a784ef006a05243a9800a8c1f009c57b86c10c1e1ce4af08c25109213543ee938930fe169a307c60f16cd0a9e264960681a70494886932b216d009e0138005054e034c16dca95125e2aba069c02705b62432013c0d3054e530446c98c112660594990802692670e44c8a89330afa2e7a499c39131826454932857d068a335246cc39111e22cba452c3450a290a9e47980d381a62c941538aa4911f6434979854b2b090a9ea608cdf0afa1694c868809191648e4af08b952f16059466c89391985034e06982a7159a15f4c8680d3000a2a62420d90d162d034ea6080d30b361a1e38d979a81a7223ca6080d32f16059412588d881a72104069839d04965784c8a88490a961cd44468e9d1c0e10044528d0081a71a1c0694917922e169a3b3c2530ecd24c60608a98925f15f4c86491d871a5b9a013c02714123302487d5e115c123f6c868a989083092c5e046878a76092c69e465b871a210228ac3910a29183e2c785090d821df4612853b121e152c2a688fd0df224bc5f885c904a64bcc1cd82cd11ea44ac41f88470cae196c3ed87330e22123c1d684050f4e1a1c307490f8d8259dc5f888fd875239dc067846f03dd23d61cd82cd2479236646c8d1e911f0a9c5a6857d164a23d40b2888f166523d659282a7169a15f45738615873a36f21e9c6150d861c9a153c90d29820b6a0b2c593054e059406580c501ce0f4c10341658b260a9c0b2851907a6039c34f476787320754174876691b334f44678d0091671324b954165874e05940f74775859a19f234fd24106ea24cc639468bae821a9c158441d9b463684c1d440fa6d61a7a16dc58f0eea1a2cc00843505b60014284859b0e361b0431b8eeb09ba103cc1886610cce25242f396df083921ae36985268eeb1094345c59b099e0b6c00284c30d151d661c888b28d171724b6f919485b7001416d42b98da61492002c00511b2567c15c88d91142001215cc2b9000a236426a805325b2163c1e182d304aa1b4c3ac947d0a4212bc43542b9800a236428d88f5000a23641e182d304aa1dd42be88fd0d16168c2d28a5330d212f4212970f1bc6247415c89348d17201c40492a90d1523f694988d88b53011402185a92e3123d647c800491b3001447c88d891d73aac56248df808e4b1246cca83004a2a4a46bc65f11f90bce17988ea8ddb1bb4bc44615884a532c30a48c5a56e387c1434615884a163cb03862728d618523d0c61b0f41230e31f861f0cdd23062fe8324906b07140e18055120120c617f903c905f4bdc692430d861a0a1240bc1b12119203e1bd81390f811fee339910c814313543ec87cf014102de12b80b68fb3011c02185008f9f01bc03995de8c4f1094a1e44858b1e12d425993c5090a189c9a247cd8d96140a34ac19908110836106869485770e1c15d82f30a4912c636184b08f97011cc5641a5834a3d247b181bb1ed51f262e394c28f8f15a415d475b8ba618f23acc6d328ae57da3a6cf7f036a3d4a3a3d51f0a4d1d0e4d4911b09d643ba39bd36b101d1ca68ca91fd0ce6480238fc1df25611c26ac082888d9b1904777420d8b4e201c91a820d0afe4bdc6608939199d08361068c048d8b51bccbb469596522c846e28b2e8d272ca429c8b268cab107c145871f0c951856b53866e886310c403785268c032fa41258bd88be74d8403a890a8a8701cc291446f8aaa25a4adf8520883f0a2c300828485d713b459c42bb8ace1a4c1c3427f805222d405b4229981625ac5fe422184ae20ba106cbfd12722bca0fbc2eb05e656b20f3cf15074209c4aa840fd80861952068c45d08a23e32034c75d2eb50016034800501a229941ce84c3322a642c2be8a772d6a2b32045c39d0115)) (q (ReplayFast.packedGroup 6 0x48c4b268657162e2c540448009122a5e9c20d8b1b16320f6c201853907f11af640987bb10121d841e086bd162e2b7c1c7892316291af6746978115cd18064208807246a5ba406e80072462593432b82d5121e0b02175c0c305d6130c52c80c305d600142bf859b0b4a201c30086bc85d715fc48184c305d624cec868b1e85d715fc48180070a360baa481c841100e001c9188e130d5a0b5c0d648418afe389a15fc57f0b4a217c42040c3818659e400340c38986240c0618a7f018600142be82bf0b49240e26180c3120615fc2d2880924724bcc002857f0b4a201c91a92f7194d240e2bf85a5100e166c0618601000a1af62e4910a8c030a7426742bf901248e4c3a41ada46248d4bd4890302ee57da077d90d194d030e0d6800701860afc499967901de130c35e86ad0b4e624c29d8601184230d448a842509920d1428398f1081611da499c85f057d19561d480cf05aa49a4325863f87520954067841e8c1309544434407b21a2fba15fc2bf000e24cc15f80c3183206b40038807246259e40038c2b2d220eec37f87010d5a195c48a877d318a30942c780f70986182404683a904aa033c16a8db9181a19540f7842f0bd103be3be8e270e7a14ec26185a681d303a40778028818715fc713880924723bfc26182bf018606b415f80070752095406782d524d2107c2bf8807246a4bdc261864b09da18fc67a92d702d2347c68c853b100e48d404497a90836109468b880d0fa620243f187d7080d02fe05f8014925f13b464b41ad857e001c0d6892f2cf224cc49c889f1612308249cc57d1c4d24ce71396792d2124be0d6892f10261eeccb08a0916c924be40481ad057e24ba0d6c2bf0afe06b4713492fae362d9a0d6c57f100e202440992350ec21eec97b892f244606b45bc492fae362eb2393d71b17811826b3b8bf08677010405242bf800e0f0c16b833b251a23a447c834d0da6004c2e4892f0efa18242be80f7126614fc15f84c90e4d24ce261967717ad24be2bf877d0986389c403923525ee445c885853f0a761324690401385ae095400949178cae245607b82a685a7033c169490fa5120222486c807101248d43b092f7127123d632b8eb28677001c47c82d711ea0cec5b8857d09866454c8688d90a362d7a19dc57f121a0cec91a92f707be2e22486c57f11f20f0c12a851b121a13b45d5490d8afe4aa419d48f591f261e441788f517f615f43cc48f5905e23e428d87990afa2584bdc8c16905f0e7470440df82f60ee406f47b1900e202491a876125ee3a7467c479181720b4a3b2c4c32ced1bee174854d2ed5124e26184930f2258aa249c7dd0f62124a349c4c31dcd1846261865f11e9182661a8c17119e30822bcc57d13ce1bea16dce8d01825dc2114c39b1d1a03043af87652a4a1e9c3c7959483b305dc99340138746033c443981306b1001e26181d90026001400388f905b5076600980070496001447c8a9f04522434c8688490af262ac3ee81d9122d10769b181ee84534bcc54f41eba5e62fea009c007002607ac304841d11f21324381910715e608a429d81691809107630481eb000e1c0c5798b61073a1ddc20e857d181518260038703000e182400988f903d613241e9910701e218441258b010a7630d2304c00711f207ac00987030c1216942d3854b0afa2dc444f8b010e72211c424842509921cf43ed8735091e13547038401271206ecc7884768c13201c40492312472227c2be83bf0d250be6264910a83d7004c00388f903d615fc2d28807246248d417c860916462cbc1dc869389921f0a304c57f25ee14ec66a9693199d0be64998012853b1094044420d8afe243c97b95e1172507ae2bf85a5100e48d400983bd1b4607f406e817701a71324bca401fa1920a740694013803e001c009870317b1007e003801311f2007c3498915165e14fc673401f83f2001c00988f9003e23f4597401f8afe169440381f9000e004c47c82f903d608341a68825011210bc00f8b2716522c8c20197a721b1007e2bf990d0b4a201c91a96e901ba20243f187d703f24bdc4978ccd19125dd434b801e85f315fc2d288092472201c91a95e117265be45704013800e23e417c801304961c0c30040138afe0ef42d28807101248d491c81fd02ee092c49e80130c12578457646098afe14fc4174601960214fc61842f9800e23e42d3880905f21824125896702ca18024b3d23911f21c0c44f460985f2001c47c870312cd0be62d388092472001c47c83bd1b4603744b5834d12da092c979860905b2329cc6a82f88c130e7cc30817711d20dd430498d5161d1826653858f019e5ccc110811d0caa01cc304496d8b4e202491c824b2bc225324b5c24b0afe0bacc6a84ed19f1259e2d388092472092c4b0d7ef182d25365db98d515d9034e06e80d3219123661ce894c913f57845b8429b91b2227c7f8829b1fd9256e0408380929b0e5c5b140d38532034a349c6930a7e14ec670493d927a2d4429c8b5492732edc7468ca6811348c491a858f2d2a5ea47098565011124d62bf855092671324883492f980a5be4667491994d6030454f490d94d6242454f48fd99aa635460548d9a32e458414c8ffc88631b0c218427f8f8209fa089c3b902250fd600883f48bc7178c9cc487382b221ca441c5871c650d761a3835c881f4ed420748058696220a3a8c3a50ea1) (q (ReplayFast.packedGroup 6 0xb4e0bf817d183108360bf86af24b9004e3b888572cbd0026004932100260834004800706b60b4a106c00700120d6c50488bb0afe30720dfc38d09860b44c8741a385a22faa096c3a9019e06fa034c4c32b5e1542004c0090026001c034830f00d20024003812d0af614d42d1880924720832096cc270e0e32b2034c12d0012004c003806903460c3e169857b0a6a168c40492392982629a169d4c1151d068e0d1857b0a6a168c4049239001201a4106c00b25e663545f841a3801201a40038cfd0fd6309a034c0130b921c548964009801204b40d18a89074a004c00380cf00d206fe9de93ab13860c3c0f74069800e033c99a986f03b6004c03481bf04aa0f2c16a863f0caa23542e8947c837f0fe4c6a8bde834700240968007037e15ec29a85a3101248e4af08b7a825b1c7400940098026001c1068009075210742bd85350b46202c3ae812d157a2acc0bf98d5034629dc56483cd0b3218c2096c2d32c1604b21fccccb07f2306220ec009151e01a4169c0cf07524ef4bc589c3083901a626182d280130024034420d841a206400943558742570a106c013000e08341aa848307de14d42bd85a3100e48d455583f914d9120e1e3848185b21fe2106c00700260d5410685350af6168c40492390ec2120474e8a5c89035784531420d800e004c1aa820d0e0614d42bd85a3101248e4487420d8a6a15ec2d188092472201c91a83f904190d561e38a8f05b21fe41aa870316da304cbdc890e86ab15fc49141bf977a130caf0839d0e722124c8a8d390e6a152c703888d02761004a7940098a6a15ec2d1880924720022096c12d181a0fe4661412d8af614d42d1880924725fba004d7ef001101a667e8355177a3a7467e4013890204b4009800700d206fc2bd85350b46201c40992350f7662a4241929317f6247461044838af614d42d188130f76630424b835d994e1a4466a41bf9a5a32f41a2838d090621d469683d70f6648d46eb81be80d301a41ae44ef87921f4a034c4ef00d22a3c56284978af614d41a2875880d30ea406780690af614d46f885a310261eec48997331cee07bc2a9815301ce2104164922118d101a60679335075234b46a78497068a14ecb9981ef141204ec0a987b700d214621aec4ef12760d72277c3ad075e63042dd8ac504aa0b543e9435d86ba15ec29a875886bb2a3c689978b06ba353a241c83919e112060968013000e0d6c5e98d2d080f0e3c3ea435b8af614d451b43579d3a0d563b4884b2fdd07a6c3c8bb2825b2004009405795323a345324013800e004c02b8a8f0a6a232a02bc013000e015c5478535025a079e2e49116825b001c0968a8f0a6a15ec1d181db0b46202491c8355069a07a41e2954d2e660f9c377821d0d2e079c18f43558af613b4630424b8af613b20f4cbe931aa31a20a4c57b321904b60038a6b0bca2a3a02bc01300ad03e6357961480af130c0038a8f0afa14d42d188072462380c3008a752526015a079d2392e3603be9798a5e80af092c5514013800e03cc07c80132d3e350429a84c301de015cb3b8cb080af5a7c6a08def02ee37041b48d1f0986167c40492390fc6201c3f48a13019e5e2c0f481ef1a7a153c24084830dea1bbc09d92c71b6e13bc1ab869900ae1ac4096814883d348e4bc58d3d0dea134c1ad40ef800e03cc07c80132d3e350448a8c2a80271c0c00398af098607a429a859f101248e41aa801303d614d4c6a80ee86ab130c0f4853511fa0fe45f441e998721e7c69640f981e6001c2be81e906aa130c203853501f2167a203c8ad098615f42cd898b0cbe215442b87330fba1dd42cf8cad2f160ff21aac57d09860b4c29a86010b3e3064858880685a7309c3cf8d1a83d303cc381857d0986389c1258807246a48c40f486011c062ffc009840683d3130c125857d000e07a400982d3321a2fda169c4c30afa4bdcc868ca280270b4c00941e999a24bdc60340f383d203cc1aa870317821796cb08dd886ab03cc0f487030a6a15ec2d180f9900e48c4701898b2526332a079c1e9000e17940f480070afa0d545de84c30aa216941258cad1012336c16a8761079203cc5168deb04aa3a742b082bd01f233f21aac70303d3001cc5786bd100614d42d181e90e4e20220f4c535315e168c4049239113e14d42d188090ec237c41fc894d121a1ec41aa88fd0f2207a248ac5350b46202491c993d1be1200ec578c391006389a35ec007315e245426186bc922b62bc48a8923924605ec49cc4c32d95248e3cc8bb2922b1e645b646bd8a6a167c4039231101248e4af086bc921f236437a49038cae5112420c2070f0604723e9c0f32f0a37aa395c0f10126048205fc0f1017d1af63008e0316c918061e08df0892f1cac24b45e58e06350224bcd2d31aa30e21fcc3bd1be10f6e26285a685d712f407042db8a3e1b7a0d1c34303450afe16882be801357845d04007800e4a4c00442bf871a55841af82da818710949c498310aaa4fda004c00901862bba029c0530bc902fe04981248013030c05f84c3000a0afc47c8008817f030c00488f909860afc004960b000d002606182eb0012130c00282be80130bac2bf80c3001222ec5a640098986030c42088072462593432b92352dd25ea440987bb101a1f4c1e082eb0afe001c14886010d7a0f6cbc088bd167606040048915168e2d1405f849687b7) (ReplayFast.packedGroup 6 0x245208b5888c315f4230482187ee20844bf80eda4a6591406580c501d925fe1fb897f1041081e103815f040e065404b81ca92ff3704b56837306d220e443c8b8f197a0d3c476857b1c1e32e4404988e92fb15f43e848218762002443c88208fdb1abc70187ed1b6d0fde1fb839112be1d4a1fbc97d152a0fdcc67497d87a25b7cbbf4979adbe0b842cd976492eb0d3c35488ed0dce1b8417797ba92c32b647018ac091fb4e640e94821b19e2c7a3fac097038e208217bc3970d36585c269852f2c41099ebfb87f484c7094c13382f704c623f21adc96106b60b6416b8c4918be315464283931b7a16143818be692df03444b7496b802200340d3496186b61c546e3835a81a32584068814a92c3112c22b84591f21245688b8f6f0372408a1adc96b06b624544b090e292e7407c80681b31e9125c67d19857088a3e5a4b7d8bf1f4125b629e85371a99245648a8c6e92d70d6c0d4835292cf0264049802892c30b242e482d506b631bc62f8c5507620e441a395fa841b08343f6965e92ab0854014494daf3234d249ec0cd272524ee12b8c6e925b03dc28382c0924f13241e94923aa9208dc04b81d28bdf01ec0e845cf813a5b52103d69d29fe039a076c5cf0aaa154c975820706e603b407385ef0271247604b85ce841b16041064021aee6008248ac34718bd244e62f82e918cd243e4118850842f094c166821701ba3b9ca9984bd2ce524361cc965291fb0b34aab48e58b0a354a456c345108120562608d8c9007215404b88148fc702740e846eb85aa095437546f9872225ea1adc01d0fc60d6c40186f5107e48c437c8c29115a36f466e8df31a7e380c68e46f98fc60d6c00e88030dea20fc91885852f3a36f432b8cdd01ee1be416a82c11a3a380c43f8d3e8df31be43f14803872e0e741cd8cff177e377c657435b86b6239440144ef85aa095427748e5a5262f9a46ac0cf01ce14640c9827e86b71f8c1ad8c668df31be4343480390061f8a465c0f10051200e1da880291830e446de48bd89920492456c5812d5a34fa44fc4bd098203744968d348edf134c3b7487fa51260c42c78033124d21d6264892c90ab37046f78375031e064c2e783812c0121061da9246817b075c05e481985d20d04c0348159bde03d40c781930fff0e0408e40bd871e0ed401087b5208e02f20d6c7ff035902f62c2838f076a0084c58868514661ecc05e8129246a00540ff47e38fc631ba405c10b02325112324c2590c911f8e3f18c852c16202ca608be690170ecc401c2572ab51f8e2e48f310fc621fc5f385631891200604880288ff302e4b2247e38b920b7412b90ce8fab0b3c64947d3813a494205fc4c9017d1ede06e8de503951ec626095da8f3f053c0af80288f2b132440a479182ee5c723b5c76b1e21095e1678c54842b095cb004213842608543d34759898e1d623bac5732cb51d769378eaa8eb310942db93848e730e741cd8ade8e4f132c9b446798cbe19e2386c397073a2b8a35ec6572f391ac66f780f51c1a1a66a229471287918c6b9892f28c030e742c08dbc8bcb1c4c06d45d1834241f22ccc2d906a9162e2c28dbc8a9f2c8c3578b2a8a0715c428144f1afee618a009c0131e21125e34d84f089070e746b7425b86da096c9fc441d87620d0417488e50cb50fe6165834105d21e52162cf110cbe004a0fcc3410225060633a912282ab10b4158414ba38e47dc2298fa2825b11fc3118478803b2c3400e812d0b921c64896412d948e1c6416c89cd1372435c89697e9226219d43399113224e1334b72409f8e120dec460401d813e0074096884b0f760e445a0979f2f7d021e094814a803b007404f8a4707221bd442587bb119a021c581958b15dd021e42587bb119a27ac581883f246a021c58a8f110e2659fc58e4087abde0e4442587bb30c6212439a883f246a055492b813b07960cfc2c587132cfe021c386866307c6553c0c088290682273c59e418196623c4459a415595ca3c44389967f15d1027e00e8b4b03022b9c528809f29822bda04fca512bc220fcc3c8b17099607e491a95b901722cec7888b490e261b046d4809f058a16b46ea8b4506d20dd45a3939709820554c064181ac1a294200ec181003a2d6c5a683910dea212c3dd88cd165e0fe41d98b012b1629621fcd8cf14b257bc58f401d948e060400e963f169500760c08391076a1bd4c67955b107e0b3c918841d090600741fc4483876a633c24195ef162a0d6c578448395fe0d6c5a0441d965a57bc588419baf52183cb7441818302066c5ad8b4d16860ebc52c955b2b160b3c597419b948e060420e95e1033620fc42592310f760fe4b7f88cd16910fe62418e0307f22d02241cb572b162caa20ecaeb15ce562c1da955b059e2b820cdd5e110961eec0cd8b3b168223341fcd58b1645066eaf0884b0f7661e41fc841d1696066c58b441dabc2212c3dd83f930f20084466979f2b16066c58843f987f22d2c599882909964e1c5a343f98476233459b958b1641066e6f7819b03320e04265938701ea562c4cc83d32fd2256410d418195de2c14587858506b622f457395e1073a56e441f8dbd017a48d4bd496e9030200521adc3912ada3bfa096ceff169502ce1d386e9079a166409693bd2e6a4eac9dd89c3141a26dc2f480b301b6255499e42278be2089a07cce0302fe03e2187c3a32b41)))) (q (q (ReplayFast.packedGroup 6 0x1c441b9836906ea52b434582b130e21b8a1e2c57f000a0f7c54c4379907e212491a873503fa1e4470343378c6e13242b283f286630cc45b3839d000e130cc8a95e10a96212444687dd0802169c3f3995b18490cc653b8513000d08fe0048b48816713542c784250992027423c840d0fc2121c07584b281130b3c1668bf0810f009c043803d17fa15fc7138807246a3c44660408786f2009c0438cc306a200f45fe8cc511f233240448cc0810f00f401388d117f9012e29c8086804f0de401e804b078a009c1a780b30afa0fc41e084a71bbe0b6411f971b0eda2024bd496e90b4a05dc06e84bd039a074409181d90122031c2f5423f847e2e4c5cd8089898615f42d298df2d96201c198833701124a3c85944a787e202cc013875329ca2a8a1f8c0b30afa009c5388ddf0f322d82059c027181615fc0598799173d02ce6ef875301663352013c4a7105e009a0eccd79013a04ec0ec81d0804f15fc0138e6107be323a013c4d10afe0d3c013925302b6144c27083c1095212f46bc83f12d2e4b7406e890289c30f7c64a40278afe2e1c5cf81fb073664349798b97048212f441f80270a5a2e6a268ca61155e056c26184a98afe169440392352f5205dc6d844a797d6302c1cd88f087e314b429c8ce2878b1c7402542df8cea5e72059d4e5155d012e1bc803d00962f6446880b2848f26cc78840b397b22a946ef882f1729012e1bc8e61078a0de401e804b048e0ecc29a82df016614ec175c85f31d102ce1d98535072215fc28980b3011617141ec8563192a1ddc33a964c85bf2abcb6f95b6848f337c2688c8b0afe0b7c123852d321a48e41758cda878b00f41bc804b18020fc460098cf17d5012e73084a709c212a41d98535078a012c29dd8cf19210f1625485130d820f1229ad8cf191d0f161d998cf078a26cc29c92232d923232270c4a709525b7c2618f0c89a3398466c44a98afe5edcc8a44a798022fac26898ce87e702741f944938e4a11f211fcb9f29ca2e4a059c3b30afe2e1c5cc823f01662e7c1c692ef321e1ecc29c84bd24621f0c5cb404b8a5a63a413788130312012a043d2f3098a571a030c061010e495a1e2c57f0b46202491c92f32e362e1a1bfc4bd004d012e3dd804a86f300f40048af3000e2cac2bf8e27100e48d47888b2285bf1cbc123d2f31915012e0258cca847f0b445c340b393d62e1a025c9eb191100f6059803d009608fc1bc8703040e332c66d94c119be091c2bd84c313ce380a123c20719b60d3c299852d19ae1f4c66c423f809600f40598aa1154a38f45479767047e2abc55198eb1c0508fe11f82df2ece38f4547834b17262e7c701885124721bbcb54886e809702cc01e804b048d0de63818cc280971c0c0254247807a0024525421d9c062a8a025c009164900f601e94c1043900f610e8703043a00f40598d01131615f442b87dd0096184464b84c32d5a03d442a859f19fa0334299879519f5012e01e80b30095087601e8a8480970024599403d807a0f346e0803d00965d9c0598a88809700f4a60804a831f2e2c5dd8bbd029f4bcc94198e8809700f438e80b3104100f6059804b007a1c0c076834f040e053c5e08d41130a14ec7308399018234f42968492829f166c38d82072d3e0d3c07681dd0b36260407a85971b8237bc4c2837306d20de40c7814f097a2474bd980d9090e12dc9da84e12a2d053e1df821d1316215c3ee859f0a5a053c655421d877e32b40a7c2cd0a9d00f6059804b007a053c549834f05be21bcaa086972b62262a0a7c04b01662b341238005151e00f455e898b0d5e214c39888512472001454783a5069e166c38d897528aa2b2434b8db72a8205dc10e814e848f00f454c9463131500f629a823f078a595c71e834b073e07742cd82df048e21bc2cb800f0022057caa0822b2482553c35086a90d961b5c18e81d306fe13842bb97eb12c6129c78384a90c6600f216fc3c505be48ba11fc34b24a6056cb22823f0aa623f4bb045358a6a29920a7c321029e16e229ac23f12f1012e059853500961c0c0048ae7169a39cc2cd816507fa2d2459d865f098615e63578578809714d4059804b10430024528404b869a00245218007078a23a41cf85972ec24bacb9a80fb0bd20d6402596e28a6b14d405980091042261e1ce897f8afa36f2410c703169914ee3818cb08a6b00940048a5888c314d42968b5487ef0e6412040b388c202cc1fb853b2982332229dc0b308c214ec1fb882103262e42410c3b50166118429d83f730f2556c64382c9100514ee23080b300122c82230c3f729820fdc41080b308c214ec5d5819381ea165c6e08def06d2063c0c984a307ea1a7c2ee446187625ab4230897f1a2523565d3852d17491e4e3c98e770cba05342ab88d4923b37041ba8def1b92580448e4821904253041fb48218166002429d8b388a9f15f432f92748a7715f446040b390420fdc05994c1069e0f442cd871b130a5e6a059c987131214ec059800915c114ee0048ae116562cbc739857b0a76130c2cf88072462153c78f4989930e0e3c004895f1655261e1038006930339841d289748a77260429a853b19d12606594852d165520861fb94c110410f6e29c83da92ff130c2bd838f059e4bc2410c82107ee26044bf4985874a370442a8373316d26061d28dc110aa0dcc0af822b069e0c724bfc879000e) (q (ReplayFast.packedGroup 6 0x48d439a80fe80c30ecc2bf832900c2362207fc1fd00c348d40eb81ff04260182005c2411cc24a4c005824101fe063c289814f03d6591405c84c3111d07ae5fa82eb17ed053e07f8241031e144cb16929300162fc4612814f184d063e2ce9293001629bc0c78a8f03d663a453d41eb9012204c91c87bb2f020ebc308418fa526090407f815b00161674537818f09861f0c3da87b924721f742d2857d03d51676949800b048203fc1a7815b14ee494c1ac80b92f5619840e993990082028c53781e71bc216742d284bd0c4d16762ce888e86230ee4a728189062234f2065d4e503121084137400b91a2090407f834f02b60e9c0059645018a032cbd28a0d0122074a005c24101fe056c2e28a11031e2a3c005852d1591002e2bf85a3100e202491a92391e22002a2e2c24101fe4a4c2e28a8f0cc619846f098e91591198e07f8a8f252609043308cb129ca327a330c15b06b25eacc4681a710091716383824101fe0d3c0ad83a71532494c1ac83c3100a15542a9955303a605dc019837b27320b1c32b95cd153d13f629694e51941108665c852d19790fb6655852d19590dfe29c8c2281ff4a4c07f837f17ea4a4c1208a6f2c5a2fc45af842117f615f41da87772b6e022c1f64421a52610842bd84a7acf22fda210d2930f322d7a16fc2df2b6d0dfe2bf80ff048220bc52f962d11762e2a07fd29301fe61e452d82412c5a09b65b398cf075e2d920c7c34f2e821b0496b86690cc613f434597970dc503fe13692930482063cc3c8b6b14b60d3c29685392c5a2db45b48b6701fe16ecc67418f84821084c3c837f2c5a158c0c7437f8afe29a40fd852d06fd063e0c7880117810dfe2bf8a8f14d603bc533990d06fe20fa210d8792c62158cb3c818e86f3027447b83792c3d03feba086c125ae03fc27e43f3af520054b7442c583121a1203ac0752f19017e02f87c50841090612082f5039e0b0cb0582c50012198400398af15de22ec2e243f18cc651f21efc18912710b1612082f50a36073a161c2f5039e090428d87530af6002433084c30b4a201c404923524723bfc25342418cc2090400483f10af622ec1f942418e3a0904739866107e215ec1618009058a53942bd83df16290b0e00483df15e1090633080090e3a001cc5782c30482130c39742c395ba154457842418e72090458e94e51629090617a81cf07861984979883f048248d491897a91c26295c28782d705862cfa400c57f25e614d629a990c8b8b17145a447f9979e53945d847c38b765e021f8c009000e0fc43838b1c8f23557c4044731869a315a397c00912651cae22191e68e4b3eb47ac85111f311c468cd920b0ce6481a377ca871c062a4a33fd1d30a224212330c2f52526073a29dc5e903dd11862e585c70d91073e01e8087039214ec004871d039d0b162bd84610eca2c7a0e7c57b039e19843cc82c48cc3009458041cf9ce6073cc74852d100e198491896ff1601073e0e78afa8cc30ef42bd85a304de201c0c492312dfe2d0a319d2f317e918469798bee8b8b2ceca728b4c8a770724043803d001223cc2bd853b0f322b9a29dcaf7077a14242cd8e7307fa09bc0c48b3a894f2bdc7888b3a8903132439543f387be2c5a162caed058a2b920e7cb3d29ca2d520e4c087007a073c00f81c9094e12043a982d9245e0f1c1f9857f1c4e0094404971b17a512063a981c90afe0024261802516b21ddc1e3848115d1129e043803d039e007c0e4857f094e172454784c3004a389c404923907be32f4af083c722162e3491781192c89129e2bf800907be2c72173c39904a60ef40eb9271107e211c42487a70f1e1cd417389292e42495a136c57f0ec9072654783f103922fdc16c8ddf245e2db41e389871871072629d890916d9034e979839b04d9007e04384a7039e001c1a5803d0c22034c00282d9000e00141de857f29fe130c7138da3100e007c91a81fd02ee36c40e8815f0122045c4aa40d3800e0d2c2e281c901a514d625e923901c1034e1de857f098600947138da3100e202406e9235247207f40bb80d32bc214d22e2c5c90afe001c1a5859b0b8a494c732815b2c8a155c81195212f62195c9b58db1222e074c0bb88df2b9a43cc2738ad88c2323e40e745c5800a03ce0798866894f073c003834b073e021c01e85c50c2223e425382d9245e0dcc476802516e230d470788092b720f6c05c85cf1861129e01284a68c23001452d890914dd17160e780070696021c01e83f32c8a072405c84a914dd14ee3fc84a88a6b2e3c0fd8bc8839353fc0ad9645018a032c251890101220722272c65f12ed138641392f289a3025c40044b38e1e0742254c253059a20ac979426d907e211c3d3878f05ce54f413644a797f661e45b84487800a2994c3c8a9887e7377c3a9423f97ea14e45f941cf839e021c01e83f3077a08fc45b857f0f322ef211fc3bd0afe22dc547823f0986377cb228dcf195a02e469c8253059a0e6cb3b966d09ca5dda1f9c8f3184d0fc60048afc878b3c6c9114331812e00a20e7c08711e6073a059c0b31bf9073e043803d0662001c2bf83c50a26073c01287991781073e1e28007069e53fc1de857f0d82130c2d28807101a48d439981fd02ee250c293842f07e20e0410a879f0052025c0e743f18d820d3c2e483f10cae198434586e30c6a19fc1668c4287e31b042c7834f2e82) (ReplayFast.packedGroup 6 0x2e845c583931c1201a6044805716ce2fc43ef80688113234402b826d0112015c0ad82bf2efe2faa0adc00b00ae056c1c58b5f16c2130c3df854d083a2d92136c0570016056c13682bf00ae13b42be857b094e2fea136c05704da2d7a034cbf1018201a2162c7eb16cd08ce91a923111c65ea210fc3410589068e167826682b72fb415f8b62811302240d140cb97da61e45b1405781964a4c02b815b1109032e26180ca83eb013428286d90bf5032e065815b00ae4a4c17096df03e901562068505046601520fac59b21920f3423193ab099e1294b9e860c80af056c10f83670196087c0ad8a8f03ea164c0ca93ad1be600f448d86ad05ce0efc2be98c30c321bfc42888590ec21eec11d8056877f032c10f815b151e07d42c98195275a1ab41739893090d0d9e71e8a8e85cf087c0ad80cb00162a7c55d8a8f1c7a07d41738a6a86230ba41a0935485d705742ba93810a021a949f642e7959a3a343b087b504762b12114d29314c1087e10f822902b6032c0f983890af60b9c6de929315290b9e0ad80cb2cf602e40f983891cca15eca999293007a5b7c55282e7154508a60ad80cb2cf602e454f84a925262aba10fc57b02b64a4c10f8229252600f41ca857b02b60bac6de8a9485d715ec2a84229953e24642548aae843f29ac52f869314c107a600880a282b7530410f815b01965ab43f981e91945087e0ad821f30f2310210fd293007a0e5c2bd815b01961fcc5db8dbd1725056e06596ad043e4a4c01e87f305d60c442be839702b636f4648415b8776075401e815b0452094c3818cda8623075465e831119e10bae5c68b9b0e060d9c5de421f8e06087c701885124720bac9798c42843f4a4c01e82eb01961fcc10f870303aa32c41888cde85d7032c3f99293007a0d741a083af24ca2e3c28a8b9e843f1c0c5e0415b8776087a095c7b50475036e1c582e68197036c0ad82eb0256032c94983ef15522b0454d8ac906cf0d0428a42eb81b6056cb5f812b151e14b41f792932dbe0b842e4919a82b74a4c01e815b02562b6454d8aa90afa0e4c6de415b8256056c94982eb151e036c152d69d032a22e4008815909b60a92175c03d0a5a37120adc12b02b60bac71e8acc85d704ac5479293065200f20adc12b25260f4401e8aaf30d6602c562412b8326036e095815b05d64a4c01e8367153629a4564839303aa036c5604367a5260bac0958a9b10722aa2175c2eb2d7e056a175d293007a04ac0c7c329151d056e1759293007a063c71e81d502b604ac5548a9b15b22b241fc8ac0831f4a4c01e82eb03aa056c0958aa9151e063c54d42eb96fe056e0ad9293105200f20adc2eb0256056c71e8a6482b74a4c01e812b06ce056c6e2436797a60ca6b4398e885d74a4c01e812b071629ac4be8a6083d72f047018bac82575304175929303d61c0cb5681d5007a04ac6a78d27196a33a41fc8d3882570754194812b1a790ca6194835d194237d4667435d9c0648a411d42eba52600f40f58bcf17620bacb568bca85d7380c42c87bb04760baa194ccb91a520ebc10fc3411c4507ae949803d03d65f0c1ca875f0ec248c43da8809043e63a401e83292d360eb40ca969d007a08ec1eb835d067e15f4b0e86ad0d8e074404b80e6865308ec6688691194507ae38192932d5a07ac5de8b9b10722e32188c253076e08a2095d29319b23464095972285d71c0c5dd42e78682210210fc7030016087c17392931b825ab41d68cad19b61d9c68d42e7807a37cc67e421f83aa15ec29684d3043e032c0a38def02ee1fb464f958f0ebe1d8c3b087a90fca2024244859e843f002c65896411a0107ae0658def02ee07ac3f68b7883d714b42bd8b8f176e2f045cf83410cb61ee43ee877281b70ba456093ab01ba1c54aeb80db05925f8c32b83671551063e56c8ac1121e25820adc52d151d04ae65588231a3103fe4b598b525560362069c0f70239032e949803c80c306243f6400b80c20bd4120834f0016072401e80270196034c09580ff0a6614b40c78c2d12ae056a0c7c2f50016034c01380cb04a6018401e82412d7a087c044820282b730946fa8b6a81ff0bd400580cb01fe0722095c2f50016072401e857b0482018406587650a5a398453d40d38196018417a800b039200f401382410e3a398407f852d186a18cc166865f077e0e6c33d40cb80c20bd400581c90af600f4065871d11762fc2065c06105ea002c01e8bfb00c20bd400581c9007a009c1208e6117ea14b446b406185ea0904030815b074e002c01383bd03ae0d3c06582532c8a02e406940ff8af61d92030c2f50016009c1de82410392032c030812b0a5a03fc73098cf17750186120976900c103fe17a800b039214b401383bd0af609040d4839d01fe4bca030c2f50016072401380cb031e07ac296824103520c441ce8e6105d61a44931806083d70ef42bd826f0b46062440987bb0d22347c1fb8bac831f0bd400581c9025614b40658241069e009c730839f05ce1fe2095c2f5001607242bd85a3101248e497980cb81960bd40058027039209040c7812b1cc214b428483ed048e3282095c3bd0af609bc2d18189102604ac64f418faed20902065c2f50016072401382411cc20ef428481eb0196063a188c2f5001607241208e610ff10bae1888d1883d7142427e8420831f235c653414f9c8e12ea07fc83f1092))) (q (ReplayFast.packedGroup 6 0x15f4b058b7084633014b0c869b108a1e6c1828bfe844f173c05f8380842b48d41de81d705d24f7c3d38295054219f2101c0f700920b54440865710fe0b0202bc04900aa1e4c2778b810af6080c299859f100e204c91887bb00ae3aac5ba4203975e2f245cb82cf01b507ee16a944081f3160407c41ed87160b9a0f3c53f12d9076678a8276839f0e8cb23401f8a12007a0e4c57f11c906fe16a863e83330b54304418f810e331a0b3c2f5039d03ce17a81c8804f0bd401340c7818e0852004c1a9001103be36181668197154c23740c38332254201dc03b044d01a65cc8539172d015e5e0838b173e2edc16782e680ab13bc01e404980ae015403480491cca030c537857f01e5030e02480690186002c02a805700d2012473280ef0afe063c1e08e27004a130c40484b91b4648e432b80dd019657845c3418f89da3272077cbed16be2fec1ca88f080ab1c1c02a40cb87860b5c956823e80ab61e402a80690092399402b8a5a80ab01a4077804900ae002c0c7809d00aa39941a88715019635e487490af02760bfca9a8b5c831f03bc034805711f21c5488f8be10a662f9202ac23126f655e402a40ef80d20124732805700160d440c7809d0c1a35e40a881bf01960e4c5f4857d01dd06fe16b80e91179063ec5d81fb17c103be10b8bd881870f1c1a8871506c9012602480c30afe13b40058c3e8187012402b8bd68093030c0248a8c818706fc077818f009215fc276839b00d228441d1800b15764bccbce883f0cae48c470986ad03b2030c54741d98afe14b43b241bf80920fca077c18f03b20124034800b03da03bc47c8715151e14b434d81e681df002c0348049031e07640f68393003603bc0df97c30a5a080c3af40ef81de20fc1948203853a2a3a0f6d2f3107e21243ee98e9151e23e414e8aba83b3012402b800b14b620a4539408d8a9202320dfc1470789063e0248057031e06fc2968a8f00d22844005853903da2ad4c558ad50a6a58620dfc057031e01a4024800b0a7214b455a8a8f037e23e419b418f80d2012402b81d9031e23e4c558dc2831f0764024818e83cf484cb42920e83b3002c0248a8482b712cc0e9404b813a12cc6bc404980ae01a40248a1102b61cf41a8804b013a07440bb8d79029a0e8cb2381d9072608cc0f392f32f3a20fc32b92350402132406e8795096a10a425141e783ae0e4c2e4820319d9056e0f3804900d2012c2968a1107460d44b238d79029a05640ad809d0b921a6c26184c92406481436b98ad08fd080e26182cd077a098c26491b482b701a41a8809d03a205dc02b800b010e056c18c8d1311ce03ac493415b810e0b3460b839b11b5012e02b80690092284400581e707460d44b23804b0e7a17240ec839302b608cc101865307460d44b238c508407075c262839319da4bcc12982cd077a212c3d784e104c6080c17d845123723abc8d642338e7a30d46de8c0483b3002c6878693010d012e29c804b02b71fac09fcc31004a300a025c087004a3422024c04903b2056c025839300d20d4447c8233027e35e409d9877312904fe1c982f91a8e4bccc718653027e56e217cc57f03f508ce5e7865317325e7416b96470cae0db417c404983ce07640ad804b00d2002c1a888f9073235e43f18177032205cc0248829170a4bcc41f923504650e6629c8337900221320ecc15b00960e4c034805703b207541cc8633107e48c447c8c351836262c17483bb180a1e9c44082d7066d0e66025964103b3015c5ae415b83b2012c0f3806900ae002c1cc88290afe056c1fb81fb1a890fde29992f3107e48d47888d2087330e645e5853302b62f0a1ccc5390a5a056c5e24233840203743ca41d980ae012c0f38be32c8203865b6852d16d5012e0f3806900ae002c1cc81d911f2012c47c83510afe4bccc8681fb109248e425e8735312a04ec6bc80e11099012e1cd857f1756012c329979d122e021a0ecc00b00ae01a40f3839911aa15fc1a882330e2a575c16b8087077a07644519685225908ce1fb8d0b1a1e4bcc119883e87ef15fc29c852d1a0a344c1e081d887332d8c608839906a214e42968c0f182602746bc87e311f2064460b81730afa012410b808705ae173a1e2c57f0f22168a1b3c35103a10cde32b825105f303dcace423f86a2591a10bc65f042d012e5d2804b174506fe3cb8b6882b70d446bc809d2c6e074409781a680d306fc034805717e215fc005892e80d306fc02b8069098664342bf8a76829315ec2bf8c2680d301a40df80570b9205241b384c322160e6c979990b10921f74264815a829306fc02b81490e0e309a0dfc3911c1206fc02b8a6f00ae06fc19b8bf7047e172426182f8847f015c0058bed00d22fcc1e2823f097e2fd4b4385a6866f015c0058bed0716257a15fc591084a600419b41bf837e0afc1f9c05714d90afe03483f3076615fc9798de9057e643441f8ed9059212f491a833f244607fc0bb80dd03a2048c048874a87e7002c02b8bdb25e6212c3dd823b17b90fb61a08bdc878b057426a82eb27e90efe25f8403120a152c247436782ba3a9c9fa804d018a259448085c2857f0ecc15f414989860522173c3af31950afe979883f1db248d419f83c482b730941ed8c22811334f44148d0080d3056c034857f0112002c49a892e827f00d409f883f246a075c136c3c104260fca0adc00b0112) (q (ReplayFast.packedGroup 6 0x56a4755400b800a371a004cde71599001e1b492ea800b00949498009000e002c1208025111601242cd801f000a0e940b3871b004e25d40434027800e002c12080251116007c004803d04c6009a004c0070482007c0b38a7f000e090400f8167007a00241238ac48013001c120801f0016009444581671599001e09580f3000e00240ee40f381e60e744af803c81e7001c0248a62815748d4136404980120122045d231317101260958a47004a012401e80390af6228404588bb004d022e0128049114200f42bd816711762b32013c02714ed00f6024801f0ea500960128007007900960958024810f1d4c2bd8a5b14f6022c7018a74804f539455e4025804e059c53f802514e1009e0438027004a0904079857f02ce64541ce839114d6399405540f381e6009c120857f035a3aac32f885110ae57343ee817731d2098cb8d8ac9100a29a20d6c16715b2059c0798027077a14b413781891589021e2bf81ad09da021a0d6c57f004a059c2768aba815702ac0b3c167048206b4374800b0796496412a9291281619b41a786bf0d96550421182c728a65c440e841678256001c12587531482059a125c009009229320b3c12b000e059c55941ad8496001c0d6424b825600240b38007007a2f7c0038253052a15ec7138807246a092a14ac00702ce03cc3a980491665092e3a981671e222af2003c12b000e092c547427785a22a6a003c007000a01220b3d63102cd094e024800b1499059e004825304ee059c0958005151e15ec2768a4c84ef579c129c27707de09dc02482530e06292a129c2770e0601245248277007a0124005870d25e6094c41f8a4303aa565c527427791f20124005829516262bd459a827716610a5602487eb04962bf213bc76b25e507761618a4c816305340ee85970b7221cc45c80b1254d08fe11f814d10e608ec00b88b4847f19742318373075207bc44883dc8477165c0ac814d10e6102434f42378752076c13c81d9046e07bc2e5830a84631a84333420389a6125a09fc2eb2cf504ae095857f003e001c0048241027e13b459a413f803e0904004812b027e0f7c598413f8fd604ae00f8241000e002410192932982007c004812b000e092c09f8b5884072bf41258af4827f001c0048025165504ae0b3803d15e9007e261801f0afe04aa02ac1cd03a202440b0401f80aa012416c823307421fc411f95ed003e04fc118823b040508ce1a8804b90ea012c2e742038092015416c83a10fe208fcaf682310986007c10195e1107e212491887dd1d564b9c6024203840630d2118c05506a2012416c83a10fe257b411f83e706ea031c26188c506e608c41198091273e058428286a51246541414297e9022e042414d8bd88467015402482d9018e0d4400f81d30bf604ec078811d01720e74cae81e480ab007c4178054829320a467640b38d8a1d6c355405580aa2f7c02a804901660b5416481ad07da4c9202ac04901660b54164801f00aa53046e081eb2d5a0eb425e8149189a153c6384149872a626443d857b190502ce0a480f710ea02ca101d961120902ce05980491006308c0a484c32c165a44615801f2bc220fc42492310fba167c2998c2718320eec10140b3829202cc00f809d01ee132409080b91b5a621a059c0b300920524b0588030466152c2be873d18620f6c40487d7102904ae3bb801e816701240a4960b1006007c119857d315e02cc09542338f32007a0a4c0491006007c1198c010986578441f8847109248c43ed87dd131630ac13b8c25077e308c15f8c270292359a13bc2330092200c600801f2bc220fc918898b185621243ee84c3073a64542d38149057e165440180c7184614cc6138e290d822404a2780cd012e04742508126847715ec2be873d01e620a460b4233803e0124401971b0f6a08cc11d81ac846723345ff412b982e5c6c0958c2084630e9447641eb90aa033448e40579bfa256200fc05700920e8416c801f0666033c0f7887d00d304740a68061818e232a00fc01f05ea012402b83a105b257b43f8806100d215fc1cb80e19b7a2e12034cb7111b225fa030c04900ae0b641d0835107ce0eb43f884c3003e07ac5c98b9f2fde15f441f884924621f7470186ff0b3e031c5cd86ad0b1e3aa411380690b7e0cc42fd401f96ee2de4024805705b20d441d083e706e623b40f5801f01e61fc4261808700aa03845c2806116fd03865b880e10cbe15e20f5c04900ae0e8411f408d89ba1f8202bc04900ae1e4c0678e771bbe1bac1d481ef253a155409d81eb011a15fc2768c58811b30346008c25004a0ca42618c2b184e023431b837e83d7015c02480cf075207bc0a6865d066607ac1c880c7005203c408e811f059212f4c8741eb80ae012406783a903de04ec3758793035a23cc024929d046106b6479808680af06b402b8233058906b602b823316ce15fc0248ba1035a389c40392352c1603cc7888bac835b012402b8ba1074a08cc5b3857f0b362f0438d827705aa389c403923103d606b45de427797822e8404380f3003e235c2968975177508ce02b823329822f02119c057009213bc0128b9480af08cc3f5827700ae53044798b6080af012414a80f52d5a215406684c30f2a015a14acb6110f22dc213bc04909de2d72119c8d10465098e1c8857f05be4a52119c04900aa2d8c1198a4101e508ce0248391322a) (ReplayFast.packedGroup 6 0x134c06d40e181c206b406a8b8c835b562c0cf80d5171d067e2c0819f07163bfc6de883f21622e4a0cfc8c117210386070883d16da2f4c2c284cb1b7a5e745cd86572c1103860708b7116c60e2c2c08167876a3bfc6de883f16c20576918815d0e0103862c1816701c20e2c26580f728261af45c240e18b06059c5ba838b0b0603820b3cbab072236f45c8979d02bb195c265960882b3212439a88470f1e0b441c680c104d2079417e826a8297416c0cf8002803f051c2699619107e21243d48735003e563206ac4cb03d5014e376805281a3001467f8d3b2c4e3472064c00518ed02c695d86b280d725bc068806b0296113c8e7406b88b660b2016c009151e00e43ba80050072371c0048a8f00720d4447d887d0752076c03583e1046e00b411184cf02b249fc2aa85530162065c2a1836681631f041798387051a148434696fb0dc500b60048a8f00720d4447d887d120e005c064802d24fe4e242ac80b080d700e40048a8f06a221f41d488e906ea0354267806b02b323ec06488b512025fc449540d586a223ec43e890701aa0324af194e881ab21f41d488fb11d2239c1ba88fe81630ea40ed88fb11ce005c179406babd653a201cc039062e002454781970b0e15cc2d8865d00d64bf400b8019120e05640ae86570d5a076c1d4825504460aec1d683dd0276489c05c84bd1bce07cc0b380d5035a02c437e416795662b2456383971cf900e60358009151e059c36083a903e600e4356800515722b6c53e8ad7112a384a0b3c009151e01ac32e81599b723aa4480890b005101ae11f8009151e056436083cf00122a3c0ac86c10752076c0358573062e00640fb936b02bb065c2c785b1085e0d8436985652fe212ea0acc009151e22fc0ac85f3244e01aa0acc009151e19741d482211202149cb4c896907ba10bc01240db8d361702035c00515722ab40b38aca805b0ea42aa84dd09f21f1a012c159029a09fa004c005001259a4548400980120094b2c806b005a036c0128de715762a5c3188ab081b7009401680d5a44e02e494e8ab71dfe211c3ed88c90f622ad2035cc59005b00940049659004a57a40128573001200b436c80d504b60b94035815d03e659ec28283692f5601349ae825c80d700946f3806a81ab00946f3929d00d702c4377402d804a0024284802d03ea4a4c104883b01aa01ac0db813b01b506de0db944281b708741a080db2c4e09da10ecac105ee2afa035c5c92fde20fc9188e0300d6345c68c852f23a108260ae967b036f5eac0db40d5804a00b46f380d5159906dea2181cd311a069a06acac515b22a7c1a083af0d3639aa016c0251bce15cc004802d07520c5c94e83dd02760354038806d151216ec0d682090cae0b0416481b684131604058870081ab009494e81f51076489c05c8317001200b46f381d100fa2a242dd8209059203540dbc0db036d03565f480d506023492104c5bb0ae601d432b88a7118e0e2c56a8e7d15b107d64648024836f2b040db9260835b2b140db962715b102c642892392c322a32013ce1907b1009601280b11cca06b4508802703bb001463386311909009e0028397194a32dc65f869b004d06b600488a1016301240028ac306820ba41cb8005075e002477f95fb107e0b24168923524621e7454e8e0304aa00e456d8a7d079606249ef97c9067101260028c6e8013021cae580872cd200240248cc31bce332466088971c05012604395cb009216040439669001223045594049810e379cb3480091575009eb9886f2804b001455c400980120124315886d0ae65b7cca68de7004a009c02f80b103e60574b3d836904165eac057939903ea118a058cced01b6333a02fcf091996380c66f4025809215cc004862b004a5b7c170869b09c61424464805f0446056411d80b121a5009e02480091bce00940d694590ae6653446481dd072e2b642c08026835b1a6c26984e3035a009428480090092379c31588c900be5b7c09d96193016632441f852f24625bfc69241ad804a002402481ad28b215ccca6862b11922b240eec1f302ba59ec1b497ab291a118c0e9804d0db214120d6c0490012586442287e5107e48c434d84d309c600942848de70c56232402f813b319213cc297806b1c0634da02fc5731192088c41d862b2dbe0b84a2c858d03b606a4a2183dd2f560da4105820908c6178c250849b00564a9cb2a8f8522a246348c0861d087a017a024c005155a01240b3c00507620e5c561812b859e25ea024c049000a2b2c56d96ff1cca21449db8ad6809300145088aca804b08fc004c049001200940958de7253a60e40b38c0b01b62ffa0b3c15d288602e46f3929d072e29fc53785812a6504ae0028a7c804b01245ec804901e6379c01240f3800a2f9a024c04900120f441cb929d2dbe0ecc7914049810e0124554869b2c3221143f284d311922a9c29797fe8093021c0248583072e009c34d800907660f4407996df2c1d03ceb0c88450f3620fc918869b0ae6160c1d483dd02760c144754087800a2a42024c0051bce2a4201ec00518cd007e34d848b0f55002600f800914ee29c47328717004b29ec0128a7e8013007c0048aa51cca1c5c5548aaf2c3220fc918821c8013160c00f95cb0011009e6de8ad88013007c1cb8dbd00110096b0c85810eb9007e002839715962ab453e8e650b06284456b8adb0d36))))) (q (q (q (ReplayFast.packedGroup 6 0x149c159838101a6093a159c58f0a46155473b85690ace1594aef81cb01e258dcb4083a524ce0accaf941738256163c0b9801907060a04391811c82e704ac2c784bf03966144c5095df009e05cc2aa8e76897f10bc25087fe870704ac06383830052013c0e5438381c6175c1b8858f09ba0e0c0a8814d0aee628425cc4990add0e0e09581ca86e304ac0638127024a033406780f10052038c1b885d7039613740a8857712950dc60958125024e033406380f1005202343d684b300d60322095c58f018e0274048809709a24feca7f84dd2cc2203c1ad836b0986231429286cf0a0a12e202ac0c7012e240419980550aee12fc06384d109ba025c48098a10932062c1b883830256175a261c11709ba025c0489661101e0dac095828a897f031c04b890100aa104c26884dd0a4a12e615680c904da1304201869b2392472c344980e896712c475444a986d65c9a253c1c50fe9128e14a831912ee091a133c26b0092099c150441788e6011c20b408f83760fc2000c32f0d06359435b8001106e1e24047449b88a249ec3de44978b0605f4431448f86ea5f5c0d64005800a52aa245c0050de11226002894c890f0014489446f800a24ea1adc00506b50076002801c88c700143c24423800a537a210c0053041107600297fc88130014bcf43f9800a5d721fbc005286d0fce00293e287e300142a343ef800a34aa1f6c00519250f860028c0887bf001459643db800a15021ecc0050a890f2e0028cd2878b00145da43bf800a33da1ddc0051a450e660028d1c87270014697438d800a2d4a1bfc0051a750de60028cea86cb00146a8435d800a32ea1a0c0051a910cde0028c36866300145e84329800a34fa18cc005185d0c5e0028b6e8617001460f4305800a3052180c00518510bfe0028b4a85f7001469a42f9800a326a17bc005166d0bd60028d0c85e7001468842eb800a33fa173c0051a290b7e0028b408597001457542c7800a2d3a162c00519490b0e0028bf8857f001465742bb800a2c3215ac00519010ab60028c5e8543001462a429d800a312214dc005177d0a560028bc684ff00145d44277800a2f32137c005190909b60028c7c84d700145c14269800a2e72131c00519dd096e0028cdc84af00146a14253800a30ea125c00519e5091e0028d4a84830014569423f800a341a11dc00519c908de0028cb280a7014c91f422189964e1a10fcf7310ba447a10ec0af02125faa10ac3b53161082612a8a8124d107ee702948c83f313042e491c883ef07dc9ac81f9151e309c5de8585073a61e4adc8dbd195a02e40fd8cda83f3539470198eb16cd07de0028c2929ca34fa0facd1f175a139460c41f3898e516a0f6c0050c7618e454881ed03e61b740fa83b3076a2f9c6da8c8483eb0cfc76c41f3800a0f4454886390c7607b41688c4904ae07e464283b503ea07cc37584ef17062f9c2c2837883eb001416881f5161a4c840fb41f9800a2a4431c863b03da502c12b41f7800a282463341f5800a2a4462486eb09de2e0c2788be683db001412b82d11892095416486ad31e207cc0f68c8507c60f2c1f841f3800a20b20f6c0050dd613bc5c18be7036f63ac70941ad86d2539a0cfc0730865059e00290df1ec6415c0e881b30039044e002802702262efc0028cdd1a7e30a41ad8cff1a3a00141ca95e1107e211c91a873327be227c10a4149800a009c0898c2919ba34fc2c18bbf19fe0e546de8d42803f075400f4113a52600140138d1d177e33fc0ea835b2982001466e8d3f1a86260c4018cae804f00140b3802702922ea46888c1519ee60840894149804e059c0a4819f036e582c0d641b7800a0e445e88b6f176a160c10f41ad800a50dc9328341183e158c652419f800a059c0139437033e2ed45ce834103470b3c042419f800a50dc9329803056a1dfa0b3d4c102930014013871b02ce067c0a48d14833f0014013871b02ce067c0d1982109e1068e0028c3718760d7460f419f800a2f445ea8b6f10322ed20b3c00506b6200c94985c923520b443ea41598596555a0a4c0051a223054a728cf6804f580c01340e1a3aa4afc9074027804e03840a4816724e2211c3c78159182e562c4868cc882cf158c0134149804e03840a4856324e2211c3c781591826562c4868cc4829305242c083b524e220fc91896ff0e02195c4cc899301ee05645fe414993d61ecc91a92312dd2593406e8657132503860a483b501c22e9c16886f9176505261c68bab05a21bd442587bb03da2eda070c38d0b02052407081668293132c0a480f72826195c44b964c8293194c5ba40e1ab16067a013c0e1004e05246898589099619444148d4e8293162426586510292068c64c8cb51dfe051c34d88451162328a0d1c0d517c905262c484cb0ca20e3c2c287d1029206dc16a8c46829333a44148c4a8257045cbeb402781c20e3c0138c610292068c5fd958b3182329c0958c94834731840fc8ca68293038401381f318c21624265865103460522013c0e1004e562c07a84cb01aa4e34358815d85ba21d2013c581076a0e3c0fa80271b7a57845f5815d107d009e2c083b5071e53940fb84cb01ee06b4a0982c9055e0aa4156802683ef0e3c3e88c8883eb16040fa95cf03e60e3c3e8882918a107d62c0838f0fa2312c0f9c2d5036f132c0d6d38d01ee50f4a098875024a0244a3840db828e) (ReplayFast.packedGroup 6 0x3e41de883f31c656e491a80b902761edc08f40d581aa004a11dc4c1049d07961fb825b077a0c020d1c1a30ae2004a0d1d38d002502de009810f022a046c04e80970122083405b84d1034605842b884d93291068e087811b0026068c16a81e5012e027408a84130236086a106c557291107fe4b492fc83cb5fa4a0941a38026046ca2d4193a6d6553cacd892510161d420b9c573001207fa0afc15f057e0b3c1f64163873e22220afc2cd05a2096a0a2c0c102e605120a4c2cd0539051638192931b8253040098def03265ab41b983690e3617240a4920f02be0d3c0a2415f82be1e0c0b184131f6d051630281d281871b5cc4840c1a98208ec00e80c301820d1463240c1828a030c06083b10345030e0a28703099637bc69b80c10cbe08fc5a2820d270e34c4b1f8bb9028637041ba836901ea562c9c280f91326155c1ce884710925fa43c78735121a079465480b9051a047c02280c2841b132c68b858d1a6608343288d30847f05143818d17018234dc32f8def032a34ccb2f88510f1a064c06a8bb9121a32a211dd6ad028a132c1c1417389965ab41c14145828a4a4c11d415d87360ebc16897a2828b0eec1db815d052a05cc17d82cf028a08dc37c823f01da2294163414582ba0a540b982fb07220b3c1dd83b70f2605120aec70307760edc17d815d0443633c11b415d87760bec167839d076e004c0a2d7a3058d03e6af08bb881831c0c0ae958b018203e4a60822119da2ca466c8ce9199e0ed41a28e0310b21eec102873f028a2e62110c58d03d7132c32840f98182562c07c822119b10516af78c8e81f303040ae958b099658fc9c38b99199e101c59440c182ba007406080f929820514ac5963f099603d41e981eb03f336b4ba941eb89c62e5c29e84030982216a0a2c15d2b162cac41981eb173657bc648814526421cfa0f5d58b02ba2cac48f8145868a334207cd4c102ba0074060958b318203e466a8345123e58fc5cf40f98a6237bc0bb850902ba270c26584d309c6562c07c8145172615ccaf798d1082607ac20181f8828b138c0f1814325f2407a060cdef29820514ac58ccb02ba2c9466f80c12efa336a060d58b02ba2c940b28b95073a050caf088490e6a079405c80c10996370407a938d1326322c1b48375023e155cbf496ef018505160ae958b164a330c0a28ccb0686589a0aec4cb2d5a05741c1c6b1271907ae6718ccd19ae160426986af2c2a58720aec4cb03d603d4381958b02b9007e0ea801e86ff05f483143718e322692198d7110bde4b3a18ec71504dd0b5e15082d7010d0a1e2fe831e84cf0d34005424f904e57820ffd593151d077662c8c6d10522dea0dbc715001505ce3158703010d044e1e588cf031d04362c0889a80eb0ad40ee829c80d3009c1a940558092013e168829c804b0144962401f873a5784c7195b9107e00d491a821303fa183c0ff4013821a0094063804f00aa06dc40180690026009c089830105360ca4175960b03920e7412b801f2f3a0dfc32b85fb00ea0742009c24f074a06dc034880300aa013c086802502e60954b0580f7118a1c6c08e80b90026099cadc829480270b0432b80f3056a00f4009826e84cf391c3c589252d8905ce086846f036e01a44018055004a099c0b9811c84cf031c078879f03a5056e0ad8126849f01540128227818e1f4c2648d790f3e057c21484932e1506de1ad8ddf05aa0434164826682e702e40a7c04901e609ac1d9873a81a3449c7b990f908aa032202ac0c7012e024404e802500aa0d6c08d8115074a17ac5068057063a09ec10d4055812e0ccc048809d009e043401280c700aa5b94068811308de17ac50683a506421b5c86b40d1a9fa095407b825d05820da433592d3050d015619980c709a2024404e804f021a009402a82552c1603dc12e871b06e60da40a780d10dce1b94a37862f2d760b02068d8490272009c210813b02c203420a7c0f704aa15742b284df029e171c20f8433022e51aa0a7c0f7125a141c0a7405586660274086804f0226009404880c70bd60e9404b8a0d00920fcc237983d0641013e01280c70b1e013c3f1817309a253fc1ad805482e700940e8804f804a031c4808097009e0d6c0af81d2809f031c0128901012e03340c88227024e12fc0e98051009e0e0c144410d821a163c16c83a1004a0f9c1ba80c7046605cc0e681d1012217ac02a41739202025c066980503a5043616c83a1004a0f9c1e380692c8e1c0c086831707c20cdc3008252821b0b641d0802507ce0f1c0349647039204341c983c50c2a0f2a086c2d9074200941f383c7039201a4b23810d04de06dc7098851247253940b941b78d5e1854198410d8496098c3578269036e092a012c025067e0434401834f06a201a408980272c160c041cc832905d622bc12b40698cba0ccc06783a900d207ba117c7290cea19dc90b418babc20c5a0b9d5e1066104ae14a831909e20bea012c0c7004a065c0e2890103220e0432e810d044e049c08e84bf01ee04ac95b822f05661b7431e83510f9211bc8d4412b8322065c1c08835051217fc38483a108de099a012c025021b0d3c1ad402586e204ac2c780c70992072c086842f0932128425f8161004a15dc111818a821b04ac0e581730992163c29195df09ba4b841278383051204344ad43838f9251dc159c6b30191093e2c7852309ba)) (q (ReplayFast.packedGroup 6 0x634a0b2c57126bd000630d800082c3058484491af03623e620b0c16120fe06cc7c34161836a06f47aa4155868a0d1c1df414f90520b2c46783c482270f7c0898378828b050c17a413781da021a080d321141103ee273849a811b5a7409b819503a2073402180fb0bba0234303810102c20a94b5698da826f5ab40ca813712d2178404341378da60654b4e81372b2616d42aa84a1314104deb56808681db1c0c09b80ed057e05140a7829b02ca530419483990c62095a0a7c0ed0e0604dc15f839b2526096c0af9271107e530412b8877073103b60a780ec82a721dcbc940ed828a04dc94983ed02a609a407683df02ba0f2a0a9d293026e0fb4c679293026e0fb493888470f1e0e44381815f06be59420a7c839026e4a4c1f683b10e06057caad41458e064a4c09b815f0b920d6c86741378e065304949871b005e11bc86b409f874a00bc49e822b013e0a1209ac02f24d904ae1ce858b003d02f644c80bc803f161400f410ba1023e240d991b2820f03d42208fa881eb02c40688457087e3e6a068c45b08b21caa065c713095902de0a198e2816325c4c2b845d088e4782044d065223206d487240818aaa53da030c3692d4500962ff802480bf043ca1e85bd2889015e8d691b5091a3f22017c057005e046c0878993022a0b5496885b50e265fa49b585df0435015e02b82d905921024992804880bb0124002955a805f015c00e8081099616d43898081271a132c2da805d005e0b5402f86dd0e6e5b942db81932a3d017e16a808109964e3402f80610b1219442ad8559005e01744ac813b018e0b64164806b011202c44cc8b7d17c231ac1d9955881630b6402b86512f5a0e9416a8629095e19bc08f8647019a270497c9483079d0226265938d25a216dc08597e904350206030805f02760174017805705b2020419f808904de0124519826a8113017c16c82d500c204ec16494c1009209ac002955881030204a60859508123d8c86f81b320ae041c0d0929f0b7e10bc09599032c75020638d88a30d4e5204068863d0c460222030c05f00ba00bc16c95ef00c20c6c18980810e36228a040c05d00be0184189822d04f639dcaf7805705b2530432480b103420202058c6650195018673b805d00be031c2f4802f104a57bc02b82d900c2020403e808929820acc0d099030195022638d98ff01910206204816680c3033c02f80c700ba17a4078811f1cee155c2a9855502a65cccaf78e73005e015c16a80610a320d84040928f2be612ea040c081093e108c06481e721263f7483782a30541018602f80c700ba17a40788e770aae154c0a980cf2e6600bc41295ef074a015c16a807d09760184a6089112fd20a32030c2b33206032cb86405f80ba0e94aec80f9034a01741d2802f00ae017c18a806102321aa4192850506e64b046e0939728d90186017831500c20e9402b86a9064a4a840d08e0d247d01861d28dc101ea0dcc08f86a927c1017e07c81a500ba0e94017805705aa0b640448f1504f209ec1389537045a08ac183805f023e03d403081df026e0e1c1e781a10b2a19241f1974102aa148202fc0570996017c265833f005e0b6436e871b29821924b86812b2e8205543594089867e0e94017805705b2022426589590aee017c36e871b04461b64a6083252e1a04ac1be80b08113015c04485b500bd02261d2805705aa1b64192837305da3704bb6970d033a10bc242405d80ae0b641ad95ef0b12132c328805c805f015c16c84c9005e0d6caf785890ca2007402ec16f06a60692017c05701120074c68855b0ab21554264945b0b6a031c16a82d92dd604d408f80f501e20f3c01780b7034a4a7c0b3805d1e9e04360de905e816f10d412f86dd0da61b6423e97f30006531c21384af2e1a02dc4b98309142e179c0a2810d0366429c3d090b8828b3d7c7a7943f1ed900be01781d8826b0224c68855b0ab21324a2d85b5074a031c16a82d9019a09cc13c810b10164b449b5842908320e044e0847f079e1b74b70947881130e94063805705aa0b6416480890172033c0a794c1081209bc024821504d50226264811f01ea03c429d8089027603740f28135009200f40bc80f2826b0b2caac82fe811302240d282ba8113017c38d86dd011211f4bf984af08460436832905d0ce2418207cc973016f02dc0d581b920bd02de7b581af1e9d02260d0976d09ba18da02fd0291ee6447c0dc82ba80af02dc02b80890026015c05b805f01b763442aa84cd115216d206ac6d12711017e02b8013099a0b5406a85b52bde068c05b82d9004e036c0e881cb0dba1b4ca2d83fb18e2017c02892bd03ea0434357912a81b70b64009805731a257bc013855b0ab2031c06a84cd0b6a068c05b82d5059205dc4b58e0d005204d409781d3067e1b74a2d83fb079e100413e811f01ba017c0fa810d01b603e41b19354821b07dc6a040f9821a036a02fccdb00be330a06dcd011a7a2f0406d961881130d3c11340578026068c05b82d505b20b24af780f92baa132c0a2823f16f6578441f9231047618d40358c4d00ae593c3898088847f051426580f9034602dc16483b30722130437a95fb108e0cfc39981d30d024b8431a806a828b57bc0a28b5d05920b640a280f92baa2f7c16a838f09821c4c5f4961317b103e6af780b705aa0b641648145099603e4611977f180503e66f48cd71772) (q (ReplayFast.packedGroup 6 0x2f45474187800e071c0c385050db206aa0c3c159030600ac00381c5038e061c0ee838283d325a4ac941dd8db21b4c0ec8c3303fe132c53d41d9a1ea1d0a0c3c15903060dec0398007038a071c0d4850927361624001837d04460e0c1c384990b56132c0f4838a82b30714003809b038e056400381c70352060c0ec86d9038a027415c8a8f0da6052c233850500061c4c015809b030e0d3c0ee901f223643bc2758be283bb43d42878c1b18220c4461a41d98b6a449c88f902908e20fc487c418782b22f7a0c1c02b0072001c0e281c7069e1b7436a85890b6225a4a3f814b151e039c05ec069184d00ae05e81d90056019c00381c50b1208942b8938d0b622a3c369814a80cf011c00380730a52573c051402b83b202f401c800700ce0dec015807328e230f42c4820d043a12da033c1d9007207140e3947f0db614141a786d502962a3c0138d39177a251467e402b83b202f401c8007038a162401584cb0666009c32881dc80570dec9cd8003151e0df41c384a10056143c18c9058805701cc051802b2736000c723905f1fc642e47df8183030e02b410885a100cd0e2e36c8505309615bc6e98e3107e2390a1bdc37b21fe445415f90f0870f0e1c1898319220d0e1e877811b21d90d0613d910883b302f401c8007038a071c19f834f11060d0402e928903ea0e1c36981ff0996128424f81d90036226454182c105924c921c3d5c907061b544b44383a23e43e418c912683eb011c0fa437b86f60b8c18c90ea86f743f416390ee86d71b3c29540bd807202741b5837b01790df688a850f20c102f6547833f14ba02f4566834f157a22bc55940bd867e02f4549437b83e6001a1b5c007038a0d8a15cc36b0b0e0d0415c846b01010dae2c385b50b6211acb3e4363908663421afd8d1098e189a1a0c5870a4621ac2aa85b0828f051c62c8c632c4e31b219ac3a505150cce048809d09964e34040984909a203ac34c420b8aae082a194d17d23120afc8cc41f1a2f60b8c8bb40d18cfe46fa01cc0070072071c2b983dd06d6510c08b80c50102034201cc007038e510c0208039038a0024bd58173151e028c435846b26b104e62e48fc681cf163497583732906025c08880e7010204e20acc58d25d60dccc6898330b7104fe7278504800f001c043402182962a3a003c35100920d3c24382ad038a0cfc003826b004e0174137962504da1354b5680f3261600843da86ad12d2120a003c34f06b600f41a88049075e0ab41c58487038a071c199829d027e15542ae83dd03e20da41b6800701720424079943903ae0564150413f838e04fc0f7836b06da5804068413f869e0ab4199829d013a04fc1369619108e1e3c1ad8351009202e408480c52cea0344150837306f650e2192c43507b1030622980c086371154060431988a2030218ac44f01810c4e22680c08613116406043078a6e030217dc52f01810bbe22480c085db111c06042e3888a030216ec44301810b6622080c085ab10fc06042d1887a0302163c43b01810afe21c80c0856710dc06042a588ba030214dc45b0181046e22b80c080bf046c02f4179874e14ea013c3d1004d018e0318178852b00341fa428d805e221a13ec5f9082d09ee22580c082ab055415d405dacf2017211fc04901e6158c14e410b847e042a13cd0ab21760004894405d9b4a23e409b846f00b909ce16e802f05c509c629e80c084d358e4b264261970a5e745ae4257a33a1434285907a8297052ccba4247a0ea4674287918e845f08bc8d087290ce246920f3c70f0349051e6368b7b028e316207cc1d3034a007200cc1cb01f100460088019014906060c0824703cd09463a681bd036241da11fc23f037a205a035c06b08fe0302127c4c10181091e33b87fa8483433c8858677224106068668181221108fe7d081b51ead08ee039849902ca10ca11bc71b08de582c02a422d8342108c83c422b8e3a0d6a058c47d01620302110c6b3018107de20180c081930b0c18582cd0736054c38e82528183032406041e7a19219c48684101878204aa064c0c90e3204040fb80c92baa2ad2080c1e70442040474e8b7c83ef07dc115822102022df40f38e0b159d08ae06487190e3a0324b1980c90ae20e7c354834d0dce1b8431086c905de1a3c351831e84430404cae8b7c83ef1c9c06441e7803a2a2c0f395d50191079e0fb871902022df471e8c6503ce0d04938883f2462380c38a824683ef1c5438c810116fa079c938883f2b720c641ce8c650946091c1a8865f066a5e9c16b82612185079e0db823682030324af48719018331ac4798c4f018204040f398ce82031dec08040c183ee030463c41f795164a4cb0581f717e503065458221071e03042c287d1076a007a060c0c117c10886080963f16f9040612080c106320ecc080801304410406163810118c9089e4a3915481f303e400e420b8abe16c20a2c14505960bdc0a3838c828b122c0a2827e83ef158c6224039abde59a401c41f5882a645c20941e7875e0ed469241d9957a2b2453288dd156506de0098086835f1c740db41a38ae6510c1ee972500da082a083c3b903ae1e9c12897da81eb068c00e40d18122129a058c0b101ea03440838f98835715c4a5f9588833b03dc0ce41a382de06920cec4cb0245065614e987904d5064e14e82bb04d6609415641798c2e509a0b3c5cd00a2) (ReplayFast.packedGroup 6 0x91e12b824684c30bb417182bf1ec2433472790c4822304440c18073095e098402082790072029213cc111030601dc88b947f050a0ca436b94fd04f10ca60889117240a09ec8ed4285a36a09ec8d642798a121b4413c912a84c300ac091418384c2060c13d82d5238109868fc91d1056647a2088c3610056045c23a861f25a6127ca7e811106520a144a08260846f00ac867823722590d86264849f02550d160158111066712bc11742c78056049a095c2c702560ccc17191c0858f474490382c723d10ca687982bf22010c5e95d989e85ef3fcc7f68fff00024002157c3692b690a168bf918b057e466a130d1d1227e47a4801991922c5087610e8f6b21de0b4487e421d86d6030417690ea8407437c7b180c121b1057619780028287050c17680c12385050e7cf82bf1f29043e16891ec81d303a48e28f8d05da46f2074c0e901820b448ef40e99f2e0afc7d040c98b562382045c0f7077500be613817b1a3500ae0648589099619440458143021e0874017802b01d232b469c8bbd0c9e1da4425808b005e043c10e92711959050e18b808b021e0b24326955a82330a6c03692d5240d043e064938d005e172406484cb02321554087824f2215043e06484cb06be4e24212810f05090466017979a811700bc2e48509062e00ac0d481a106fe0464045802b062e03240748b631ae2573c5f1411981160c5c10e802f0192050c5f88b670ae6517408c85b3185618c460c414381160c5c015814301920b240ae857328ba04642d985bb2ab505761c88509035206845b2834502fe22b4841871316e1050e19f802b062e00bc06482c902ba15ccb14814282bb2dcc0ae8b64828716ec042408b80560c5c101808b31c6050c5f182af05ee0cfc2dd82c90109022e10e8317005e2fc41309271011620fa17bc02b062e00bc09d814317c61aa4a7c4261843a0c5c0178509005606a415781a105a62f8c29885c92121080e18b826117c600ac2988317005e0bdcba987691096080c9388bec85ef00ac18b821d1ae23032130c26101910abe72980c8823f003421940db844251b4157405f9c8638c406082ca80570324b1f801d023e00ac06d80c88057047c02f80c9003a00ac36e95d48057032410e82730056132c9c3806b056e5c22157c2af05530aa417182ef1f550aa67ce82a523d1047e02f80c9003a0aa4265811e855f3ec490382ed23dd047e06485b5062e00e408f86dd00d6573c20942618ae20982154c05f01920074266809d0b6a0454154840b067e08741a78069028d0aa618b80c9099a02742da811f1ca20452130d38d0191047e4b58105022b1b7403540ff81fe3eac7c983191f6103fe07f91d1054a475a07fc31b0182481a036c3150612474202fc0c9003a017c03680db813a036a036c0e90192017410e827305ee4e14106855901fe03dc777811f0cae02e418b82c900da16ec1c8873b04c101b618b821d005e2f7c638806d2f3903fe064820d043a00bc0878115012e0244396899309a2240415782a90652073202fc01d062e00bc02f811503a203fc074d63f0191017e00e80e9013a017a194c5eb07561c7a02fc0c900be4e32074c01d043a0324139831703a203e44b5812f01d20ca2199c12b23ad0ca6265811e862f0874949827285ef132c06442f39ed60b8c7b342d9a4120a6c8fd42d785ae47548fd83151f5d0b5e16b91cd06123e5216bc27b01823e9a165cf6d074e3daa13fd0f9223e03047b9422b856e089409341e78212079a0f1c3830b560e1c11541538652054c87882b321fd054e18982d921d5053e2e4815f2351050614882d7092104ae18c82bf23dd03b604381e3013d02de1668152813f03b40a7812b013e02dc5f1409f81da04ac0a781a9084605dc26a987931c656e4161813b028202e40638305013e52941b08028825703b40a7817b04fe1074095839284ff06a4076805d084509de06788d2829f0f140bd8316828b0514165838d10520bda0a2c14504ee053c1df827f1c16021c3af80ed246a0c1419996f905e60174231414f828a053c13bd8e304ed04c62ec81312b590ca687d90ed058e44220f8c32903e20b1c18c918687770da49f942eba196142c863417186b263740b8415582aa0e641a182ea876f0bf482443b19f660c647ca43af89420b021d3c3191ec90e2eb72837a842b2d7410a8be886fb3ebc7d982e31f3d0dae7b382bf1ec90b06944849f05810d6e01c9610869702a4061922e86833f2c7e983191fa10cce1828f11077d0c460048a8e85735244996423b808e105411285c704750a1636880b0845743c41a09114843b1c9c064420798fe2e1424b8c82838b161c2b885b109aa634c28086030db21b2c07c8e2d038907761838724838f3d8c86f81b320ad071620a94810fb203e20d5c39f06960fa20c3c24f2c25060e8f182bf2391056600298ce819303240ac818301da0c020c1c15901e6060c064835b005e102410394c100e9060e16480ed07ee02120acc0c90092158c017829c81930d6c01782d701da0324115829d01cf194c13740bd81e6593c137406d873a0e6c5b9406783ee1dba01cc3510057001c0e281c703060564015858d2906039c975806d269255ac1b483750792011c020827306f60234250828508665b1c120402b82b2061c0238413069e00ac01c8007038a071c4418067017a052c369836a817b)))) (q (q (ReplayFast.packedGroup 6 0x1609b8027000a013c00382c307da0d744498dcc804f021c02780070352009c09b803d805617241164027acf2004e1e8805507a20822003c01d010e004c2e480870056433c02a8027010e00ac1d1801d052a39940db85c906a223a41ba8007029a00f4043801d005608ca01ec00b010e104c07f812b012213441a28704800f021c1d1802b0fe20a541ac80c5007a2404003403d836e01d2013c07b003a09ac043802b0126009c04587f1036e0f0cb16964706da0ad401e826f026e021c0158e030b02214442b92390ee249c4161808905f2071c9ef408b8126012609b808b047d009e0438351069e009c0244093810e004c1358137010e00ac11f87f1012501ee135805d003a06dc03d8093853a0a8401e826f073a02da03dc05d007e0d440439647071209ac148813701e609bc05e95e1083a1614bce8331107e195c91a80ee8017024c0058087005654541e1889d02c6030c03d81928187002ca0395150126021c01583a10a364ba4a6497d48127002ca8a807b0016022c02a80930e36017400e94fd029d024e15e808b810e582c01f407b8016189403d83510661022609b82c3058a06241ae407b836e002ca7e8625280e4a24967805500f606a4043802b024a0474a9785c922fe462c7c1907923521ad4368912a8017022c005893f01861c74061808b001624fc043802b02c60f0c07e81b7008a04dc1a6813501260294969939d0e6e10c400e84230112045cb7294e8812704d4045800b127e030c1a680870056058c1b980fd074a02a436b83210da20f0c1ba81b700ee04dc23a8093253e149c00e84230112230c142828b0702529422f4089811219d482e41358116002c49f80c3069a021c015816306e603f41d280a90dae0c8436881b700ee04dc09a8093253e149c09f41358186021c015808b001624fc1a680a90da203f40db8077008a0294969939d086204fa061c0c301fa04dc043802b007e1024b05846f00ba0662061c1b701f9002e0b680c3026a1b740054135818606fc07e816d0742022c043802b25b204d424782af022e042446196e508da12d2061c16d010e00ac0b1834d018602a20dfc0fd02da1664043416d81fa05b40438013007e09ac0438409073a5c6c3da960b026e07941eb804882db021c01583a904ed04fe043802b052e091c1f740fd811655cc043802b02da06fc0e798f103da427c07e86dd0dae45b48b881ef069600f414b81c120660c0c274813f05e907be04595730116021c01581ef20e60a5c04f82de83df04dc037929f064604fc0a240fd8116021c01581ed039e63c40df816d22ea575c36d834d028a00f409f80fd044d07b6043816d005607bcaeb81cf31e206fc09b81ed00ba1c2c21181a127fe426a0f7c149037e09ac0b68715017b04dc05e41cf837e09ac0b6808b039e07bc38a81ec817b03cc05e82a083db09ac09b81ed01e602f613780bd12ed07be19f9573010e635c0f790a50cea451c9ff914883df0a7413295b8839f17240459573010e00ac84f81bf04d605b409b91a9229e1b5c3688715234e44ac14e80f304de17c4341861b065e0e74bce86530cb208f20dfc16d010e00ac2e481bf067e02a40e786d1225607b48a7832f007907b60a482a0837f05b404385c9037e05240f686dd061e0a820f6c087039e0a820dfc087005646a436e916e83330e0c21181a10dba41ca0b6c137047d053e09b81a10846021c01583830dba09448394107873a0d0c17481071d39037e09b80f30542034e272826e8117022c06986dd04cd034e069808b010e00ac36e814f01161b74069833f026e021c01580df02da09acaf0883f246a066412d83010732435c8608013053206fc17f4199826e0014932416d8bea021c1d480cf046e54a40f740df8dba44b2069c08700563acc336813701e6022c19f8635010e09bc05e964d10a248e436e816d2bc209ac1878198817b021c01588f48117085c31a8137010e00ac0699705024e12f406f808b25b204d415083c7017a19e413740df826e03cc02483b32dca07b4aad40d3842e17d406f85c9026e03cc02483b3010e00ac11b826b2b72556c05c80d308dd08de043864b04b20a3206fc087005602a404583a1036e04d413b82bb06e60f1c36b826b063e037a045c0870056022c0544217810e00ac11b80a90762022e14e831d026e03cc2c2808700560e6c10b82a10116591a11bc237010d0ec6043802b29d20eae05c80cf2b7209aa0e5c02b0249037e09b80f3007a09bc06f82ac800f073400381ca84131c6c1ca4199810e00ac38d80550752033c0cc820923750af602a8394807f0af415d813701e600f4024803f04dd0e56043802b21ad0e0e09b80870056108c2e8433da5be0034a4542bd810e004c0158382809b00ac023804c853f0a948c441c781ba0e540ea82e926aa1abc701833d10a208e414f9239057a49c41f641b183825ed2086c083038e06c408643a78bfe237a1c6d543051217fca064387854a046c7be43838e360154c14437f854a03048ec437987623eba1b5c30905aa09ec7c540df8b0a037a1b4d08b0a1e47d2026c04d024d06fe1dc8f3a820f041c3af4199819e0ea40cc81bf2a4e07ba136c1f704d90d860fb8378802f005c0514329865209ec18c9192865345e408d917c805b59a4016401f8782007a142d4c9212109e638a871308dd095e1af98170eb1) (q (ReplayFast.packedGroup 6 0x34402480250102030c08a806b010e07042918073007a597201bc037065a55c208ac09d0da205e402481c101a20094b5796e48093027402486d701a204541d381ee83e70cbc1a441ef819e00f40ed40498092045401c81cd01a20e9c06180870102248404e832303de0114371851f2e0507be06186d100ee1482024c1150186027404080490da2148423696e4809303440678115074e076c08a8039039a03441d384770a3e1b8c0249682822b034408a92bf2fe6074c0f6c6dd013904560e98115013902be2e780af024907ae01582e483d302f404341e5a1de43f4159910683c717dcc6c86e083bb2f7c5bd897718e100b61949198800b00b400240c9819200120edc1e3000907160e2800483af07d4002417382e600120e7c35f000907261b18004838f07a400241bf847600120dbd4b5000906be15c8004835b35cc00241a390c200120d0c503000906761058004833306740024195a6b600120b3c1670009064e9ac8004831f4cb4002416582ca00120c5c1a30009061ea2d800482f307fc00241719ca600120b6c3710009058e40e800482c3179400240cb81960012040c0810009057eb1f800482b3564c002415583e600120a7c993000905363ac8004829320ec00241459bce00120a0c8c9000904fecb98004827b1dec00240238046001209bd385000904d64cc8004826316b4002412b8baa001208ecd6b0009045e2958004822737ec0024107ab32001207fd369000903f6b19800481e7562400240efa8ce0012076d5ef0009039ea21800481bf4b4400240d3a71a0012068d3870009033e97e8004818b194400240c38b0e001205ec589000902ee2b88004816f131c00240ab8e26001204fc719000902762da8004812f16c400240938b5e0012048c5ab0009022e2b98004810f0014043809d0056022c87e80750ca2441c11582b321dd022e0028087013a132c002802b0ca208ac044c08921f60afc876408985aa09ec8754087800a021c265820d28fe0274311809729160244259947709a203ac0889880810f001404e802b00ea19442d7822b03c50216184920680f707ac002404f800a159c2ac8561070a15ac02740758996001202ac4992789013e2d898d1019101262fa85fd0dc500fe28f8010807b095c0024013a5be004a013c8ef004e5cdc7ae4027837206cc80840138a4e0584547830703ba0b44068401188f60882005ce490009001ec688005810e0014005803d0742004c1e1800703b6033c0138358800f09ac0058007026e004418297b90315004601e808700260f0c008800b000a001c01597cf05ce041c1c94013802204dc00983e1049600fc00f826a807f004c0058005000e06a4043978b0225004e0088005000e021c009803f04d65e2c02483970b160e4c46783648093002c156403f802600440694013802204dc1fc80130016001c0d48253060a197c1cb86f51b7a20fc918879d0dfa1ab401f826b061603b40a282e906861bec6c383390526061a01fc00b026e0c1400980070efa0c2c4678be2807b004401f40138022004c0e48005000e06a409b8087007e108c20e81fd0eda1dc491c8857007a0124b2795cd29ca195cae282628093004400597ef05cd00f600597ef077d009e0988654802700440058007026e094c19b830513460c2a008c005010e00ac1aa8005010e582c02e80070352002c0aa81370342108c043802b08de0d4c839400b800e06a409b808700560044005803d08de004c204804f00ba108c83940138026021c0028049080a00f406780272a86002c008846f00561c6c8c1848104d9004e04380050092033c0098178809f002c00381a9026e00fc02e81a0807b00f404380050092101419f800b0022001c0d4813700561c6c02e82790846068483b81e5010a0ff2024c00b0022001c0d48137010e00ac01e871b013e017413c86ba807b002c008846f0729002e1a68011010e00ac002816300aa06b43e48249009e0dccacd940d007a004c00381a9026e01240bc8e770aaa154c005842302f6148c1e580791155002e005808700564154830867320c901560438005019e012613581af0022037a01ec34d000a021c0158163007a06b41ba83a5083e192c320940d000e06a409b8049023a10ac07c4049800e06a409b93970342021c459939c807b021c1d58004804f00141d2808700560a2425482870e11004e00280c7010d00460a08048800b0044002800b010e00ac2e4822f0cae04dc137829d304603ca008c027010e132400286870026172407b80070352002c01582c1224204ac1548011008e045c0b88194804f021c00286870e62004a002c013010e001400381a9001604dc015866d2816172411784c92c620174193848908464242009c01302be009c09b800700ba06a401e8086804f057c1044013802604dc02a83e100ea092c03d802704d501ee1cd81d7000e49c4adc98e3107e02ec09e80aa80eb001c043802b078e1c5494683eb04d60d5c0c7405580260b34043802b2ef5009e00980870056172401380551022092a02ad2f3107e48c491a8007026e0f841e5817b073606a4005808700565e7431882011c26195c13180dd0d5a0a9c3be8361022620948bf867323ad009e013804f826e03ca013c0870056172400982cd23521c54073401387da021c01585c90292433a002c01300ba001409b802702b1) (ReplayFast.packedGroup 6 0x403a802b018a08aa00dc01b1c9e000201bc4d5026500b601680371f3e0b547d3403786120bb48f2402da3f63ebc16e91ec8037000403a82c701a602ec15b400180ea00ac03f809d0102000401b8125058e015406186d10dba149438780f8800302240f48075013a006c03f802d0056021c091805500ee010436b85091fd650c436886dd200a3fbc80380011fe9006e03f80930c46006a049c075013a036c00e8307012a01fc01686d70da21b7405192d3214a022404982f6803701d400d40a380ea027406d801d012a028c16381e70215036e03f8075005607a405186dd02b5025613d830901b63d92044c075013a0424012821a80ff076c069402d80ea01fc11c80fb012a054c039808903d2037419d802c81f7025406e814f29920442074c0750139025606e80a28113037403a802b024a036c04480e903d2007407d81bb00ea025486e40fb80ea4072022c075008903a606d80e900ea43b2074c07501b60c6488440db81b602260748075011103a602181e92931036e08d827b21e207a400e80db04f606ec80c40db84f6436404ac07503d901fe06e807f0126025413d90b4812b01d485b4093814607a403a802b30b250c203fc07f00ea441a03fc07f0626445404a80dd014601d431181e9012642e2051c075039501fe04a80dd00ea00ac8ab812500fe00ac8bd80a30cee473a051c1e9005650c496580410331025603a8153012a455c3129477030502560518075006e07a40a982b3012a456a051c075006e07a40a9915f012b1894049d43128ee01041ff40879fee3fe41598ffa805b01d40158093010e00b404a8313014500b603a802b005a0c4c8bd4095812a473a068c075003d029605280d105da0a7a068cf7b05c63e02064c37906fe482418d91d4816b050c8ea810f1f5d02ce0bf817b16d902968cc8f7f05de461a02fc2cf1505009602f8025031a0e2a012c02500be1f2420d819f00f7003c053405f80be03e4abe807b2dca01aa03dc05f01f255f43e482230122080c10e807b062e074400e810d1c2d01ee7188d5f0182390a02fc6dd00be01ac00f92be80bf1b4c00186d90dba00943e48223012201ec02f957d00fb0b2c03e82a5063643ba03ed115018243c203dc01101b64afc0b38a8f00e2445428590fe80e30bcc15282ef21f9017e00c8317313e017c0e292be804b01d40598025017a02d406981db01021b442928054804b02ac3e480b3016a627c06981db0dba17d401280f700e100963e4802b01a6103ca2285c9017a01ecc4f8025003a147c03e81e7024e0294bc896e50dc502ce05a80b302a502d6026946c816753240ca40a58b52029204ac09522ad028e24691ce812b0c4c30995071fed024e1a091f723223feca4d915e810f3f341898fd480e3192ca0686cc80df030c05d80a0806f03a41b580e9006e3e3c1598f9880ab00aca3f87570249007e05d80ce803702240f240058c3e065405e80710122015402b86210056024c13982e50dae00140fd808700560b94002827325260a44011803900de040cab5965d2a8207645f1801b003e29a2037d29330625364547806f0295024e30f8195017a01c40488055043901c602b802b05ca171c30f80bd012e02ec20887c90056015c0ce84bb02e6065410e802b007207ec9a488a31df60e9405940578c3e171c2e9802b01fe027c1a8819d02e6228c02b80bd0976044cb7281fb00e101be037896b0145015e1a8809f1146187c2e385d300560d440e9954903a2027c0ce80bd0976044cb72870f00ad021e12a80bd0fce03cc49f86d72dca1414030804302a20912038d34900af06ac030965680ab393c42780970dba03e201bc0e905ba0c548df403383c20a3a007c0c300aa00dc019809d0102003c01e846d0da21482022c6d10139003e02a80370066030c04980870146597402281db032600940618087001e5fac04e80390dae093c02b90a506462a1441883b680ab00cc061806f00e60254c508555012e24dc1bd4037806600e40618087035201c404d8041008a010c0e68037016a40ec81c903f0a3e015418c9040816b142405a90d901f6437a05ac0b50a3e12c48d840b5a1c2436c02ac51d00a900de01c807100860734020809b008a00cc06180870a1206a401b851d2512147c02a80b50192034408a815c8337027c372415d9b321de43f7911509ce0f6a08ac2fd01f64bec3bc87a5217207cc00140d1819243c487787a302ba42d2064d021203e0c6480c40b5816a40ac8178319205902d685090a901f6429a02ac0c30c460154a3b863d03c6032404f836f049a3bec17240378086406c0618087006600dc87590fd09ce2a32038c0330186021c0518475007900de06180870176034426a87cf0fb206dc0d880a28067030c043803301a21f3ca704033aa86030c0438749214600cc06180870e9200e486d403384fa030c043874921fe00dc13e80c3010e1d2402380390a1206a42f6807129de0734238832501021fdc019881f016a0452038c0c3010e1d240e098a1010211c497040378186021c3a480470352066c82181c131424224040847129c20adc92780711f9e47ac01b915a8337030c0438749008e00e409d94ef08e200948f44115a2ba40c489c92fb256a0c9200bc4b103c61d1a007c00f002d01261c797d8806b01741678a6d246a0e740ea83b304262a4c01a819a804b))) (q (ReplayFast.packedGroup 6 0x543a78185048501160228fae80ab522c10f80570182013c00780550a1e640c7dd40578002003c02b8a8f0a1e640c8ee4057801e3e540d9804f80da0072007c057211e02dc84a800f2132015c8478e1b1c3a0c6417182a5210e422c0df8f5c801f015c847806908ea393c8439095057e422c027800f28fd01a602b908f016e3d7470d8e1d212a0304176908721164b5419e80bb0e89015e25e809c809f01d405390951eba030415290872132213c013801c808f14442859094808354dca40808480435eb49fe40038042000c7b0402180060104010849f054a18d43888025233d01061c38f7f05364642010c0030c6a013c0524003808e000c04d824e800700e4001804b010600e4014804b29de119c02384bd032602f40208195018a0e340104047809601a40018047007202dc02b4069808e11c486440478072000c025806900de46448c9805705c6011c20a91850b8e067a037c06f0096028a037c00303e2127c034800303e2067c3e491a10e220c648c1802522fd01a6001804b001e075c20d81f0800700a40018a8f001e106c03490c908ea034a034c4bd049e027404080d48007393c86590c500061424a3f82bf218d000e23a850928fe027436882eb0005015e8c89179232645ac0479034809707040084029800a00ac03a81e90002173c0258125013a02bc04980b128e601e4014815f069e1b4c02b8069032205e202bc00500960d3c068815f067e051a027c0b7016100fe55e818914ed008600280d705ca00fa008c039039a04ec0f480110622638c52e4011839207a4008807300720aaa008c011009e1b440f48020809f07a402780218a4e0082027c01106f60414209841512ba02ac230403f9e8204e2008c09d016e0042019c36923d900460088033017a03cc112837b273600e43724033813a03a4008947f151e1a740a54011801e056420d8864800b03fc05b801101de001401c803328fe01bc02b94e280230014019803900220dec9cd819a802302f40028107044900160778033000a004405b81ad00d602c41f2842903a60744097805110de069a008c005013e0d440cd86e703a607444d594050021001601f809f06a203bc0f181a3000a18f201fc03f08d203fa01fc6230066627c1b340338066068c04f835103c6547c019809f02b215540d184b129b100ce0d18033007e00e404f86e70f96003c20d837a807f003c20d80c30176135407e944f12ba07043e6403386a207440e980330346066c970803e806707440cb804f018602ec26a80330bf5013e2ac804f019d020e86590152186433404790c480e301c47b6911505da43fa025c02b00960002037c5f731b2027c37040458106010eb728052806f062c02185db31f251e200dc06f0449002e00593ff00ea011400d808b02c604dc00191170152025200dc00b27fe0114049801d003601d404e91170dba438c0da81bd0376418c7b79023025e11b404c9475006e5362054c50b09564402049c01b00ea00ac0f6804a8017006c03a802b0016024c35c80f88127532400d815500ea00ac23681e90132024c18680de8127187c14480b3127e02a4337400b803601d405d80fb001611cc27f86d70139002e00d80750c3e532407d800b08f2103431d802b01d21b4436b86dd0342012c07684d702ae0ac4322825901260e0403a80f1031d03b60d080bb01da05ac0ef82f1056202f4b53400b8176006c23284ff0dae002a07dc0750101024e03a802b01260a2419a84af29d611e207cc075005611e43aa80cd0719036e4988a6481a7431c13090ca81670a24a8097d28153096419a401f803e206a051c00103a6011ca774041a69606ba017c0a3005e19349328040814705fc169817d16ca16ec48f8be2812b057c547409380560482042c16f26660e7cb6d407f815200ac053406385ca1c84139405380a6445a02cc0f30821014e7b782ed22023dbc02980c1222d014e01d80531e5e3b8c2fc860a80a701fc01d8e4b00a61264879808700c610b40b2805925aa006418b80910dbd018e7258087256e128424f8e4710360cf4044806280b3392c04392b7094212640b282b725c24b549038fdb209e450c8059219212e04a40dc820f00b20c0c438406d83a21b5436e81c680a7014c03f806d2391014e03f803b1c96014c042816525aa47f4184811880a701fc01d8053010b0cf40424063a286402c90b91672432413c031924d0ad9014e2ab807f0076392c0298085810a47f2029d2d5109e014a03fc03b1c963e4c7d88d830bf2104420a80bb001a4b7c9af8499019d00ee725807f1f26360c7d5811b1f4a00ec7da80879d5e02f424c92cc80773eac08d8fa50002360c725803b22561274a028f5b256e3dd424c8019103613ec5478f4b060e08d200cc499280a0594970801880771a0c7d5811b1f4a360c72592b71eea021c271803b1e96022605e849909f5021e95b8f751f564b847a584e9007501fe879807f05360a947258f2123f2021c24c816525c22452043cf211c9602f424c881b09f6245203fc29b054a00048fc807f1c8e458c250849f2006007495b920b062244fc74987810f0e4acc01887410ffa0cac12f80d71fad01fe152829b23f23c8472580c300fe02ec26a84b880ff4adc89f82b71fae128497090031d5e412c1958219241901de00080a680ab0004547404195d202cc5d94001817a) (q (ReplayFast.packedGroup 6 0x40028009003a0034547800f1592001c13881f701c20094029801b23a1001e05e8001001a2a3c0058005000e02dc0a681cf084a07242aa809d0cae037429081770da209a4032869514ed003e05e8001001a2a3c00480bb01fa001c01280a100a500360008005001a29940a08001001200741838005002202f40458097004a445a006c00100161604004801d000a57841ce883f1b7a48d4552894f252629da004c001001600140068009001e2992006c001151e00040058005011a29dc006810114c90046532800b001f578441f92311c062af2005c001000a000c56680ab023a0004001800514ca017454780ab02e22b240058ab32c3221140d687e50025002e0008003000a05c45648a65073a004402e8a8f157a02ac0078a77007e160c4348a51069e002c1b9959b002a008c11886e0802b00041a7801100160dccacd805d151e02ac35683e302ea005441f86f70d2e1b9c0aa96e4802b160c26987e90a2e06b417d400b81565a2400580ca802300040018005002a051400880d70b923f1c09e82e0802b0004001813d2dbd0016002801d002a023400b8001151e3bfc41f92310ddd005e0078015800a00740068021002e4c8400080491dfe56e4c71883f246a00547888035151d001600080bd03523bfc41f884b246a1eec00c801f31c6009c05d801707664c2c002804903762a3c16484d501c6504488b401f8042007c1c88eff10961eec00c80291dfe212c3dd883f246a0e44b73802b00023bfc42587bb07225b9c53a8495156100ae000816914ea62a4547402980025b9c56040198032009e000801f1519006677f884b0f7600641028014803300647398020803300640008a848033000477f88490e6a06a40138e9d003205c45354027868e3bfc42587bb072206a41da8d7b07aa0b3c0138019817a02ec00c80f2804f0004114401f83f2007c010c00114b9007e04584e3000e07dc138814921dd00660038001004a00dc0294017800229b200ac001150d004e17d8066801b00040b9808b000e0034025835b01cd004600080da801f0f340b093a3094a061a005c6a731b21b9a002cdcd0039000e00281a30005001605e809f01e6068c05e8001009e027c09f80050016003c010816f2f5a01040b6929f002e640c009400f813e013c0d2800500fd002e0008005014e027c03e800325aa3abc37340038016000c0078070801b00940294003801a000c03b800b00f90036005800d000600045478401017a007440d8307017601dc04b9115004a00ea001c001001a00e4188800b0006381421985c727da01f2001c011001a00e41a7800b00fa000424f8499017a00142508e471036000c00a837700c6038a00ac0bb11c1000e000881b29d6127c00284a11c8e13d427b8003075e07ac03180611b161f2408f4003800200141398015213e000c54290370606468a00ac00100be2a22008c00b001a003c00f806a801f00e403b400d801a003c369809f001600040488223083601ec216842f0942127c012807d008a515c18b837700c60932007c001083601ec127800b2212441c1528f68801b002c061800f001a03cc757400d85b60032007c001083601ec03e400b801600e436e86db001a070c08b92d504fd002e03b8042800301d405e80c5001e000402692bc8003000400580750056004409198170301004605e8075001e17240638001001601ac4b3803d0f92058c0408187018a00ac05f80110052042413a814f26e200540b7825d06e6617200ac00f017a01d4005806b0212053ca0781870cae172413a8283050202e40008099007a031c003855b0ab2058c0958029003a031401580bf002228344e0831f075a0cfc0ee8215005e5734103400b817a01d400785c9018e55ec00080070ab615640b1809d018a00ac05f80290dae1b7400589490b6e190c236812701ea0a0414180cd31222702007c001000e156c2ac8075017a058c040809d030e04ac01480c5005602fc0088015001e0494093812d07f603ac07b86d10dae1b7407a974d141a531c06c83cf12a5003e00c800b001d006603a8001000e16dc236800e802b01d40c38001017a031402692c5002a119c06f819501ee4daa00ac075009a000405e80c5258a17e4015812506661d52008c13500ea061c949800b2fd2003e03a802b04810036000800d0022029a006c00d005a0b5c0078015003247fc1848fb280330a9408d8fa6802b00b416b800f05b23eba007c33d02624b52006c00f001a032401380331f5e482400a920905de47b47968223010e1b7a00acfaf05de47b479680010446128431680192012007495b8e470866127c8a09165242200c430982a3002900ce013800d001e00cc023837d054a0bb48f8404780a203241118047010e4adc0448055054a3ddc7dc82351e99015690d9145046a4142028cd8f054a3cca023c019103500ce00680c90002003c019850f151e011606193ad257e014a019cfbb054a4872013c00d01920004111800f004e52040288033060e06cc547837d1b1e006436f403381923ebc90482ef23da362c029400d801a106c05a800100660114547804732064852022c5f901860162019c00d08360004007850d008a2a3a006c001001a011454799030065013e002801c808b12c4293400d843e0114006804f2591011602a8044802b084402d8173151e38147ec80ad01ca) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38023 : (runProg 6 (evenMask 217) (s38023,get4 s38023 0) p38023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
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
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [10, 15] [12] 0 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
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
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [12] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 58] [12] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h38 h56 h62 h64 h80 h84 h91 h102 h103 h108 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s38023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3739,Z7150,(R u1 Z3 1)⟩,⟨Z750,Z4515,(R Z7808 u54 54),Z750⟩,⟨Z1712,Z5224,Z1712,Z1712⟩,⟨(R u113 Z2555 113),Z6242,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z139,(R Z4006 u8 8),Z7345,Z139⟩,⟨Z1140,(R (R (R Z4784 u8 8) u20 20) u84 84),Z1140,Z1140⟩,⟨(R u45 (R u38 Z1879 38) 45),(R (R Z5403 u20 20) u84 84),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),Z6392,(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u103 Z344 103),Z4152,(R (R (R Z7456 u16 16) u54 54) u80 80),(R u103 Z344 103)⟩,⟨Z1323,Z4936,Z1323,Z1323⟩,⟨(R Z2184 u108 108),Z5607,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6592,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z524,Z4319,Z7649,Z524⟩,⟨(R u93 Z1496 93),(R (R Z5082 u20 20) u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2394 45),Z6006,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3500,Z6823,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3800,(R (R Z7196 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z904 u20 20),Z4572,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R Z1788 u39 39),(R Z5257 u91 91),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2603 113),(R (R Z6296 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z189,Z4051,(R (R Z7401 u16 16) u80 80),Z189⟩,⟨Z1164,(R Z4813 u8 8),Z1164,Z1164⟩,⟨(R u103 Z2010 103),(R Z5447 u91 91),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z2976 124),Z6444,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z402,Z4199,(R (R (R Z7474 u16 16) u54 54) u80 80),Z402⟩,⟨Z1356,Z4966,Z1356,Z1356⟩,⟨(R Z2236 u108 108),(R Z5665 u91 91),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3319,(R (R Z6636 u54 54) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z561 u91 91),(R Z4374 u91 91),(R Z7673 u54 54),(R Z561 u91 91)⟩,⟨(R u93 Z1528 93),Z5116,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6062,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3581,(R Z6856 u108 108),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3874,Z7242,(R u65 Z62 65)⟩,⟨(R Z960 u20 20),Z4708,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1824,(R (R (R Z5315 u20 20) u84 84) u91 91),Z1824,Z1824⟩,⟨(R u113 Z2713 113),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u38 Z267 38),Z4079,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u38 Z267 38)⟩,⟨Z1197,(R (R Z4842 u8 8) u91 91),Z1197,Z1197⟩,⟨(R u56 (R u38 Z2042 38) 56),(R Z5509 u91 91),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u124 Z3031 124),(R Z6489 u64 64),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z471,Z4234,(R (R Z7551 u64 64) u108 108),Z471⟩,⟨Z1414,(R Z4997 u91 91),Z1414,Z1414⟩,⟨(R Z2265 u60 60),Z5742,(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3357,(R Z6698 u64 64),Z3357,Z3357⟩⟩,⟨⟨Z593,Z4420,(R Z7736 u54 54),Z593⟩,⟨(R u29 Z1569 29),Z5147,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2497 49),Z6130,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3639,(R (R (R Z6941 u16 16) u54 54) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3978 u8 8),(R (R Z7301 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z1098,(R Z4754 u8 8),Z1098,Z1098⟩,⟨Z1840,(R (R Z5351 u20 20) u84 84),Z1840,Z1840⟩,⟨(R u103 Z2827 103),Z6350,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z317,Z4124,(R (R Z7438 u16 16) u80 80),Z317⟩,⟨(R Z1251 u120 120),Z4907,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2133,Z5544,Z2133,Z2133⟩,⟨(R u124 (R Z3101 u108 108) 124),Z6546,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩,⟨⟨Z500,(R (R Z4270 u20 20) u84 84),Z7608,Z500⟩,⟨(R u29 Z1475 29),Z5059,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2320 109),(R (R Z5972 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3452,(R (R Z6781 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4468,Z7770,(R u109 (R u93 Z664 93) 109)⟩,⟨Z1641,(R (R Z5198 u20 20) u84 84),Z1641,Z1641⟩,⟨(R u113 Z2519 113),Z6188,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3707,(R (R Z7070 u16 16) u80 80),Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R (R Z7157 u64 64) u108 108),(R u1 Z16 1)⟩,⟨(R Z773 u80 80),Z4528,(R (R Z7822 u64 64) u108 108),(R Z773 u80 80)⟩,⟨Z1736,Z5230,Z1736,Z1736⟩,⟨Z2574,Z6256,Z2574,Z2574⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),(R Z4022 u8 8),(R Z7363 u108 108),(R (R Z164 u8 8) u20 20)⟩,⟨Z1144,(R (R (R Z4788 u8 8) u20 20) u84 84),Z1144,Z1144⟩,⟨(R u38 Z1925 38),(R Z5419 u91 91),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2921 113),Z6410,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z380,Z4168,(R (R Z7462 u16 16) u80 80),Z380⟩,⟨Z1336,(R (R Z4945 u20 20) u84 84),Z1336,Z1336⟩,⟨Z2189,Z5616,Z2189,Z2189⟩,⟨Z3258,(R Z6602 u108 108),Z3258,Z3258⟩⟩,⟨⟨Z531,Z4331,Z7654,Z531⟩,⟨Z1500,(R Z5090 u91 91),Z1500,Z1500⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6020,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3506,Z6831,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R (R (R Z7201 u16 16) u64 64) u80 80),(R u65 Z34 65)⟩,⟨Z908,Z4652,Z908,Z908⟩,⟨(R u103 Z1798 103),Z5263,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2613 113),(R (R Z6304 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z193 u84 84),(R (R Z4060 u20 20) u84 84),(R (R Z7405 u16 16) u80 80),(R Z193 u84 84)⟩,⟨Z1178,(R Z4819 u8 8),Z1178,Z1178⟩,⟨(R u103 Z2019 103),Z5454,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z2988 124),Z6458,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4206 u91 91),(R (R (R Z7480 u16 16) u54 54) u80 80),(R u1 Z408 1)⟩,⟨Z1362,Z4972,Z1362,Z1362⟩,⟨(R Z2240 u108 108),(R Z5692 u91 91),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3324,(R Z6645 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z565,Z4381,(R (R Z7681 u54 54) u64 64),Z565⟩,⟨(R u93 Z1534 93),Z5122,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2469,(R Z6074 u108 108),Z2469,Z2469⟩,⟨Z3591,(R Z6863 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,Z7269,(R u65 Z66 65)⟩,⟨(R (R Z984 u84 84) u91 91),(R Z4736 u8 8),(R (R Z984 u84 84) u91 91),(R (R Z984 u84 84) u91 91)⟩,⟨Z1828,(R (R Z5322 u20 20) u84 84),Z1828,Z1828⟩,⟨Z2731,(R (R Z6328 u16 16) u80 80),Z2731,Z2731⟩⟩,⟨⟨Z281,Z4094,(R (R Z7426 u16 16) u80 80),Z281⟩,⟨Z1201,(R Z4852 u8 8),Z1201,Z1201⟩,⟨(R u103 Z2063 103),Z5520,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R Z3051 u91 91),Z6500,(R Z3051 u91 91),(R Z3051 u91 91)⟩⟩,⟨⟨Z480,Z4251,(R Z7563 u64 64),Z480⟩,⟨(R (R Z1437 u20 20) u60 60),Z5006,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u45 Z2302 45),Z5774,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3382,(R (R Z6749 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R Z612 u80 80),Z4428,(R Z7743 u54 54),(R Z612 u80 80)⟩,⟨(R u93 Z1593 93),Z5156,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2507 113),(R Z6142 u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3645,(R Z6987 u54 54),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3983 u8 8),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u1 Z103 1)⟩,⟨(R Z1118 u54 54),(R Z4761 u8 8),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨Z1850,(R (R (R Z5362 u20 20) u84 84) u91 91),Z1850,Z1850⟩,⟨Z2831,Z6360,Z2831,Z2831⟩⟩,⟨⟨Z329,Z4132,(R (R (R Z7443 u16 16) u64 64) u80 80),Z329⟩,⟨(R u29 Z1255 29),Z4915,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2152,Z5566,Z2152,Z2152⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6560,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z504,(R (R Z4287 u20 20) u84 84),(R Z7631 u64 64),Z504⟩,⟨(R u93 Z1484 93),Z5063,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z5980,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3458,(R (R Z6785 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4475 u91 91),(R (R Z7777 u54 54) u108 108),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1655 u80 80),(R (R Z5207 u20 20) u84 84),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2524 49),Z6198,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3716,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7187 u64 64),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4536,(R (R Z7829 u64 64) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u102 102),Z5240,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2578 49),(R Z6268 u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z172,(R Z4027 u8 8),(R (R Z7378 u54 54) u108 108),Z172⟩,⟨Z1148,(R (R (R Z4794 u8 8) u20 20) u84 84),Z1148,Z1148⟩,⟨(R (R u38 Z1946 38) u46 46),Z5425,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u113 Z2934 113),Z6418,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z386,Z4187,(R (R Z7466 u16 16) u80 80),Z386⟩,⟨Z1346,Z4952,Z1346,Z1346⟩,⟨Z2209,Z5638,Z2209,Z2209⟩,⟨Z3263,Z6614,Z3263,Z3263⟩⟩,⟨⟨Z542,Z4347,(R Z7660 u108 108),Z542⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5102,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u109 Z2420 109),Z6030,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3533,Z6842,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3852,Z7218,(R u1 Z38 1)⟩,⟨(R Z930 u84 84),Z4671,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1811,Z5276,Z1811,Z1811⟩,⟨(R u113 Z2617 113),(R (R Z6310 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4068,(R (R Z7411 u16 16) u80 80),(R u65 Z227 65)⟩,⟨Z1184,(R (R Z4826 u8 8) u91 91),Z1184,Z1184⟩,⟨(R u103 Z2024 103),Z5463,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z3019,(R Z6468 u108 108),Z3019,Z3019⟩⟩,⟨⟨(R u65 Z440 65),Z4211,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z440 65)⟩,⟨Z1370,(R Z4979 u91 91),Z1370,Z1370⟩,⟨Z2246,Z5710,Z2246,Z2246⟩,⟨Z3333,Z6658,Z3333,Z3333⟩⟩,⟨⟨Z573,Z4394,Z7699,Z573⟩,⟨(R u29 Z1555 29),(R Z5131 u91 91),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6096,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3613,(R Z6869 u54 54),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R Z7282 u64 64),(R u65 Z70 65)⟩,⟨Z1042,(R Z4740 u8 8),Z1042,Z1042⟩,⟨Z1832,(R (R Z5333 u20 20) u84 84),Z1832,Z1832⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R Z6336 u16 16) u80 80),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z290,Z4100,(R (R Z7430 u16 16) u80 80),Z290⟩,⟨(R u56 Z1216 56),(R Z4862 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2083,(R Z5526 u91 91),Z2083,Z2083⟩,⟨(R u124 Z3083 124),Z6524,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z489,(R (R Z4258 u20 20) u84 84),Z7575,Z489⟩,⟨(R u124 Z1458 124),Z5020,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),Z5846,(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3403,Z6766,Z3403,Z3403⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4444,(R (R Z7749 u54 54) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1606,Z5178,Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6156,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3652,(R Z7009 u108 108),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z3988 u8 8) u20 20) u84 84),(R Z7331 u64 64),(R u65 Z117 65)⟩,⟨Z1122,(R Z4770 u8 8),Z1122,Z1122⟩,⟨Z1857,(R (R Z5372 u20 20) u84 84),Z1857,Z1857⟩,⟨(R u56 Z2846 56),Z6368,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u103 Z333 103),Z4140,(R (R Z7447 u16 16) u80 80),(R u103 Z333 103)⟩,⟨(R u93 Z1299 93),Z4922,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2159 u46 46),Z5576,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),Z6572,(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z509,(R (R Z4292 u20 20) u84 84),Z7640,Z509⟩,⟨(R u93 Z1488 93),Z5072,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2356 109),Z5990,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3465,(R (R Z6791 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z719 u80 80),(R Z4491 u91 91),(R Z7786 u64 64),(R Z719 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5211,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2531 49),(R Z6216 u54 54),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3725,Z7110,Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R (R Z7192 u16 16) u80 80),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4563,(R Z7834 u54 54),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1763 u102 102),(R Z5247 u91 91),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2589 49),Z6288,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z180,(R Z4046 u8 8),(R Z7387 u64 64),Z180⟩,⟨Z1154,(R Z4802 u8 8),Z1154,Z1154⟩,⟨(R u103 Z2004 103),Z5437,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u62 Z2952 62),(R Z6432 u54 54),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z395,(R (R Z4192 u20 20) u84 84),(R (R (R Z7470 u16 16) u80 80) u108 108),Z395⟩,⟨Z1352,Z4956,Z1352,Z1352⟩,⟨Z2213,(R Z5656 u91 91),Z2213,Z2213⟩,⟨(R u124 Z3309 124),Z6624,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z551,Z4366,(R Z7667 u108 108),Z551⟩,⟨(R u29 Z1508 29),Z5108,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2424 109),Z6046,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3555,(R Z6849 u108 108),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,Z7238,(R u1 Z42 1)⟩,⟨Z936,Z4691,Z936,Z936⟩,⟨Z1820,Z5302,Z1820,Z1820⟩,⟨(R u124 Z2662 124),(R (R Z6316 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z247,(R Z4075 u91 91),(R (R (R Z7416 u16 16) u80 80) u108 108),Z247⟩,⟨Z1193,(R Z4833 u8 8),Z1193,Z1193⟩,⟨(R u103 Z2028 103),Z5493,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R Z3024 u60 60),Z6478,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z455,Z4226,Z7492,Z455⟩,⟨Z1381,Z4990,Z1381,Z1381⟩,⟨Z2253,Z5732,Z2253,Z2253⟩,⟨Z3351,(R (R Z6688 u54 54) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z580,Z4402,(R Z7724 u54 54),Z580⟩,⟨(R u29 Z1565 29),Z5138,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6114,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3618,(R Z6882 u64 64),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R (R Z7297 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R u93 Z1077 93),(R Z4750 u8 8),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1836,(R (R Z5341 u20 20) u84 84),Z1836,Z1836⟩,⟨(R u56 Z2789 56),(R (R Z6344 u16 16) u80 80),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z298 u102 102),Z4119,(R (R Z7434 u16 16) u80 80),(R Z298 u102 102)⟩,⟨Z1241,(R Z4888 u8 8),Z1241,Z1241⟩,⟨(R u109 Z2116 109),Z5535,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3091 124),Z6538,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨Z496,(R (R (R Z4265 u20 20) u84 84) u91 91),(R Z7596 u64 64),Z496⟩,⟨(R u29 Z1470 29),Z5046,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z5958,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3427,(R Z6772 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4451,(R Z7758 u64 64),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5194 u20 20) u84 84),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2515 113),Z6180,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3674,(R (R Z7021 u64 64) u108 108),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3998 u8 8),(R Z7338 u54 54),(R u65 Z127 65)⟩,⟨Z1133,(R Z4774 u8 8),Z1133,Z1133⟩,⟨(R Z1866 u108 108),(R (R Z5381 u20 20) u84 84),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R (R u56 (R Z2861 u54 54) 56) u64 64),(R Z6384 u54 54),(R (R u56 (R Z2861 u54 54) 56) u64 64),(R (R u56 (R Z2861 u54 54) 56) u64 64)⟩⟩,⟨⟨Z340,Z4146,(R (R (R Z7452 u16 16) u64 64) u80 80),Z340⟩,⟨Z1311,Z4927,Z1311,Z1311⟩,⟨Z2179,(R Z5597 u91 91),Z2179,Z2179⟩,⟨Z3211,(R Z6584 u54 54),Z3211,Z3211⟩⟩,⟨⟨Z515,(R (R Z4310 u20 20) u84 84),Z7644,Z515⟩,⟨(R u93 Z1492 93),(R (R (R Z5076 u20 20) u84 84) u91 91),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2382,Z5998,Z2382,Z2382⟩,⟨Z3493,Z6809,Z3493,Z3493⟩⟩,⟨⟨Z724,(R Z4496 u91 91),(R (R Z7798 u54 54) u108 108),Z724⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5217,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z6233 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3733,(R Z7138 u108 108),Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3741,(R (R Z7153 u54 54) u108 108),(R u1 Z4 1)⟩,⟨Z768,Z4516,(R Z7809 u54 54),Z768⟩,⟨(R u38 Z1723 38),Z5225,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2556 113),Z6246,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z141,(R Z4007 u8 8),(R Z7352 u64 64),Z141⟩,⟨Z1141,(R (R (R Z4785 u8 8) u20 20) u84 84),Z1141,Z1141⟩,⟨(R u45 (R u38 Z1880 38) 45),(R (R Z5407 u20 20) u84 84),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u49 Z2895 49),Z6396,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u103 Z345 103),Z4162,(R (R Z7459 u16 16) u80 80),(R u103 Z345 103)⟩,⟨Z1327,(R (R Z4938 u20 20) u84 84),Z1327,Z1327⟩,⟨(R Z2185 u108 108),Z5610,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3237 u61 61),Z6594,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z525,(R Z4322 u91 91),(R Z7651 u64 64),Z525⟩,⟨(R u93 Z1497 93),(R (R Z5083 u20 20) u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2395 45),(R Z6012 u54 54),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3501,(R Z6824 u54 54),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R (R (R Z7197 u16 16) u54 54) u80 80),(R u65 Z30 65)⟩,⟨(R Z905 u20 20),Z4587,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1789,Z5258,Z1789,Z1789⟩,⟨(R u113 Z2604 113),(R (R Z6298 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z190 u84 84),Z4055,(R (R Z7402 u16 16) u80 80),(R Z190 u84 84)⟩,⟨Z1167,(R (R Z4814 u8 8) u91 91),Z1167,Z1167⟩,⟨(R u103 Z2011 103),(R Z5448 u91 91),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2982,(R Z6445 u64 64),Z2982,Z2982⟩⟩,⟨⟨(R Z403 u80 80),Z4200,(R (R Z7475 u16 16) u80 80),(R Z403 u80 80)⟩,⟨Z1357,(R Z4967 u91 91),Z1357,Z1357⟩,⟨(R Z2237 u108 108),(R Z5667 u91 91),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3320,(R Z6638 u108 108),Z3320,Z3320⟩⟩,⟨⟨(R Z562 u91 91),(R Z4376 u91 91),Z7675,(R Z562 u91 91)⟩,⟨(R u93 Z1529 93),Z5117,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6066,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3582,Z6857,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3875,(R Z7258 u108 108),(R u65 Z63 65)⟩,⟨Z962,(R Z4733 u8 8),Z962,Z962⟩,⟨Z1825,(R (R Z5316 u20 20) u84 84),Z1825,Z1825⟩,⟨(R u113 Z2714 113),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z268 u8 8),Z4080,(R (R Z7423 u16 16) u80 80),(R Z268 u8 8)⟩,⟨Z1198,(R (R Z4844 u8 8) u91 91),Z1198,Z1198⟩,⟨(R u56 (R u38 Z2044 38) 56),Z5510,(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u124 Z3033 124),(R Z6490 u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z472,Z4235,(R Z7552 u54 54),Z472⟩,⟨Z1416,(R Z5001 u91 91),Z1416,Z1416⟩,⟨(R Z2266 u60 60),Z5746,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3359,Z6704,Z3359,Z3359⟩⟩,⟨⟨Z594,(R Z4422 u91 91),(R Z7740 u64 64),Z594⟩,⟨(R u93 Z1581 93),Z5150,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2502 49),Z6134,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3641,(R (R Z6944 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3979 u8 8),(R (R (R Z7302 u16 16) u54 54) u80 80),(R u1 Z100 1)⟩,⟨Z1101,(R Z4755 u8 8),Z1101,Z1101⟩,⟨Z1845,(R (R (R Z5352 u20 20) u84 84) u91 91),Z1845,Z1845⟩,⟨Z2828,Z6352,Z2828,Z2828⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4126 u20 20) u84 84),(R (R (R Z7439 u16 16) u54 54) u80 80),(R Z321 u8 8)⟩,⟨(R (R Z1252 u84 84) u120 120),Z4908,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2136,Z5545,Z2136,Z2136⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z6552 u54 54),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨Z501,(R (R Z4274 u20 20) u84 84),(R (R Z7613 u54 54) u108 108),Z501⟩,⟨(R u29 Z1477 29),Z5060,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2321 109),Z5974,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3454,(R (R Z6782 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z671,(R Z4469 u91 91),(R Z7771 u54 54),Z671⟩,⟨Z1647,(R (R Z5201 u20 20) u84 84),Z1647,Z1647⟩,⟨(R u113 Z2520 113),Z6192,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3708,(R (R (R Z7075 u16 16) u80 80) u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3760,(R Z7158 u54 54),(R u1 Z18 1)⟩,⟨(R Z774 u80 80),Z4531,(R (R Z7823 u54 54) u108 108),(R Z774 u80 80)⟩,⟨Z1752,Z5234,Z1752,Z1752⟩,⟨Z2575,Z6258,Z2575,Z2575⟩⟩,⟨⟨(R Z165 u20 20),(R Z4023 u8 8),(R Z7369 u64 64),(R Z165 u20 20)⟩,⟨Z1145,(R (R (R Z4789 u8 8) u20 20) u84 84),Z1145,Z1145⟩,⟨(R u38 Z1931 38),Z5420,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2927 113),Z6412,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z382,Z4171,(R (R (R Z7463 u16 16) u54 54) u80 80),Z382⟩,⟨Z1341,(R (R Z4946 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2197,Z5632,Z2197,Z2197⟩,⟨Z3259,(R Z6604 u108 108),Z3259,Z3259⟩⟩,⟨⟨Z534,Z4332,(R Z7655 u54 54),Z534⟩,⟨(R u29 Z1501 29),Z5091,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2411 109),Z6022,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3527,Z6839,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z35,Z3830,Z7205,Z35⟩,⟨Z926,Z4655,Z926,Z926⟩,⟨Z1800,Z5267,Z1800,Z1800⟩,⟨(R u113 Z2614 113),(R (R Z6306 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z4062,(R (R (R Z7406 u16 16) u54 54) u80 80),Z194⟩,⟨Z1180,(R Z4820 u8 8),Z1180,Z1180⟩,⟨(R u103 Z2020 103),Z5457,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R Z2997 u126 126),Z6462,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4207 u91 91),(R (R (R Z7481 u16 16) u54 54) u80 80),(R u1 Z420 1)⟩,⟨Z1363,Z4973,Z1363,Z1363⟩,⟨Z2241,(R Z5693 u91 91),Z2241,Z2241⟩,⟨Z3325,(R Z6648 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z567,Z4382,(R Z7687 u64 64),Z567⟩,⟨(R Z1552 u126 126),Z5126,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨Z2475,Z6078,Z2475,Z2475⟩,⟨Z3594,(R (R Z6864 u54 54) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R (R Z7273 u54 54) u108 108),(R u65 Z67 65)⟩,⟨(R Z985 u84 84),(R Z4737 u8 8),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1829,(R (R Z5327 u20 20) u84 84),Z1829,Z1829⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z6330 u16 16) u54 54) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z284,Z4095,(R (R (R Z7427 u16 16) u80 80) u108 108),Z284⟩,⟨Z1203,(R Z4854 u8 8),Z1203,Z1203⟩,⟨(R u103 Z2065 103),(R Z5521 u91 91),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u124 Z3079 124),Z6504,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z483,Z4252,Z7567,Z483⟩,⟨Z1451,Z5007,Z1451,Z1451⟩,⟨(R u45 Z2303 45),Z5782,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3384,(R Z6759 u54 54),Z3384,Z3384⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4431,Z7745,(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1594 93),Z5172,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2508 113),(R Z6144 u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3647,Z6993,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3984 u8 8),Z7320,(R u1 Z104 1)⟩,⟨(R Z1119 u54 54),(R Z4767 u8 8),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1851,(R (R Z5363 u20 20) u84 84),Z1851,Z1851⟩,⟨(R u103 Z2832 103),Z6362,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u103 Z330 103),Z4135,(R (R Z7444 u16 16) u80 80),(R u103 Z330 103)⟩,⟨Z1278,Z4916,Z1278,Z1278⟩,⟨Z2156,Z5567,Z2156,Z2156⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6562,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z506,(R (R Z4288 u20 20) u84 84),Z7635,Z506⟩,⟨(R u93 Z1485 93),Z5066,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z5984,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3460,(R (R (R Z6786 u16 16) u80 80) u108 108),Z3460,Z3460⟩⟩,⟨⟨Z714,(R Z4476 u91 91),(R Z7779 u108 108),Z714⟩,⟨(R Z1656 u80 80),Z5208,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2525 49),Z6200,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3718,(R Z7088 u108 108),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3764,(R (R Z7188 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4549,(R (R Z7831 u64 64) u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1760 u102 102),Z5241,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2579 49),Z6270,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z174,(R Z4028 u8 8),(R Z7379 u108 108),Z174⟩,⟨Z1149,(R (R (R Z4798 u8 8) u20 20) u84 84),Z1149,Z1149⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),Z5426,(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u113 Z2939 113),(R Z6422 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z389,Z4188,(R (R (R Z7467 u16 16) u64 64) u80 80),Z389⟩,⟨Z1347,Z4953,Z1347,Z1347⟩,⟨Z2210,Z5642,Z2210,Z2210⟩,⟨(R u124 Z3296 124),Z6616,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z543,Z4350,Z7661,Z543⟩,⟨(R u29 Z1505 29),(R Z5103 u91 91),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2421 109),Z6034,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3536,(R Z6843 u54 54),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7227,(R u1 Z39 1)⟩,⟨(R Z931 u84 84),Z4672,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1815,Z5292,Z1815,Z1815⟩,⟨Z2626,(R (R Z6312 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z232 65),Z4070,(R (R Z7412 u16 16) u80 80),(R u65 Z232 65)⟩,⟨Z1187,(R Z4827 u8 8),Z1187,Z1187⟩,⟨(R u103 Z2025 103),Z5468,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z3020 u60 60),Z6470,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z4212,(R (R Z7486 u16 16) u80 80),(R u65 Z441 65)⟩,⟨Z1375,Z4980,Z1375,Z1375⟩,⟨Z2247,Z5711,Z2247,Z2247⟩,⟨Z3335,(R Z6670 u64 64),Z3335,Z3335⟩⟩,⟨⟨Z574,Z4398,(R Z7705 u108 108),Z574⟩,⟨(R u29 Z1556 29),(R Z5132 u91 91),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2485 u80 80),(R Z6098 u64 64),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3614,(R Z6873 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R Z7291 u64 64),(R u65 Z71 65)⟩,⟨(R u29 Z1044 29),(R Z4741 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1833,(R (R Z5334 u20 20) u84 84),Z1833,Z1833⟩,⟨(R (R Z2785 u102 102) u126 126),(R (R Z6340 u16 16) u80 80),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4103,(R (R Z7431 u16 16) u80 80),(R Z295 u102 102)⟩,⟨Z1229,(R Z4863 u8 8),Z1229,Z1229⟩,⟨(R u45 Z2084 45),(R Z5527 u91 91),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u124 Z3085 124),Z6528,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z491,(R (R Z4260 u20 20) u84 84),Z7576,Z491⟩,⟨(R (R Z1460 u84 84) u91 91),Z5037,(R (R Z1460 u84 84) u91 91),(R (R Z1460 u84 84) u91 91)⟩,⟨(R u109 Z2313 109),Z5856,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3417,Z6767,Z3417,Z3417⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4447,(R Z7752 u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R Z1627 u16 16),Z5182,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2512 113),(R (R Z6174 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3656,Z7010,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3990 u8 8),Z7332,(R u65 Z118 65)⟩,⟨Z1124,(R Z4771 u8 8),Z1124,Z1124⟩,⟨Z1860,(R (R Z5375 u20 20) u84 84),Z1860,Z1860⟩,⟨(R u56 Z2847 56),(R Z6374 u108 108),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z334,(R Z4142 u91 91),(R (R (R Z7448 u16 16) u54 54) u80 80),Z334⟩,⟨(R Z1304 u91 91),Z4923,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R Z2161 u46 46),Z5580,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z6574 u108 108),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z510,(R (R Z4294 u20 20) u84 84),Z7641,Z510⟩,⟨(R u93 Z1489 93),(R (R Z5073 u20 20) u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2359 109),Z5992,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3467,(R (R (R Z6792 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z720 u80 80),(R Z4492 u91 91),(R Z7795 u64 64),(R Z720 u80 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5212,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2532 49),Z6218,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3726,Z7120,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R (R Z7193 u16 16) u80 80),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4564,(R Z7841 u64 64),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1765,(R Z5251 u91 91),Z1765,Z1765⟩,⟨(R u49 Z2590 49),(R Z6290 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z182,(R Z4047 u8 8),(R (R Z7391 u54 54) u64 64),Z182⟩,⟨Z1155,(R Z4806 u8 8),Z1155,Z1155⟩,⟨(R u103 Z2007 103),Z5438,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u62 Z2965 62),Z6434,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z398,Z4194,(R (R (R Z7471 u16 16) u80 80) u108 108),Z398⟩,⟨Z1353,Z4959,Z1353,Z1353⟩,⟨Z2215,(R Z5657 u91 91),Z2215,Z2215⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z6630 u108 108),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z556,Z4367,(R (R Z7668 u54 54) u108 108),Z556⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5109,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨Z2435,Z6050,Z2435,Z2435⟩,⟨Z3566,Z6850,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,Z7239,(R u1 Z43 1)⟩,⟨(R Z957 u20 20),Z4692,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1821,Z5306,Z1821,Z1821⟩,⟨(R u124 Z2668 124),(R (R Z6317 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z264,(R Z4076 u91 91),(R (R (R Z7418 u16 16) u54 54) u80 80),Z264⟩,⟨Z1194,(R Z4837 u8 8),Z1194,Z1194⟩,⟨(R u103 Z2029 103),Z5494,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3026 124),Z6484,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z459,Z4227,(R Z7500 u64 64),Z459⟩,⟨Z1383,(R Z4991 u91 91),Z1383,Z1383⟩,⟨Z2255,Z5733,Z2255,Z2255⟩,⟨Z3352,Z6690,Z3352,Z3352⟩⟩,⟨⟨Z581,Z4403,(R Z7729 u64 64),Z581⟩,⟨(R u29 Z1566 29),Z5141,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2492 49),Z6116,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3619,(R Z6883 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3974 u8 8),(R (R Z7298 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R u93 Z1082 93),(R Z4751 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1837,(R (R Z5342 u20 20) u84 84),Z1837,Z1837⟩,⟨(R u56 Z2791 56),(R (R (R Z6345 u16 16) u64 64) u80 80),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R Z299 u102 102),Z4120,(R (R Z7435 u16 16) u80 80),(R Z299 u102 102)⟩,⟨(R Z1248 u84 84),(R Z4897 u8 8),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u109 Z2121 109),Z5536,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3093 124),Z6540,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z497,(R (R (R Z4266 u20 20) u84 84) u91 91),(R Z7598 u108 108),Z497⟩,⟨(R u29 Z1471 29),Z5050,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2317 109),Z5962,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3430,(R Z6774 u54 54),Z3430,Z3430⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4452,(R (R Z7762 u54 54) u64 64),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1631 u16 16) u64 64),(R (R Z5195 u20 20) u84 84),(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2516 113),Z6182,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3675,(R Z7022 u54 54),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4002 u8 8) u91 91),Z7341,(R u65 Z128 65)⟩,⟨Z1134,(R Z4777 u8 8),Z1134,Z1134⟩,⟨(R Z1868 u108 108),(R (R Z5397 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),Z6386,(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u103 Z341 103),Z4147,(R (R Z7453 u16 16) u80 80),(R u103 Z341 103)⟩,⟨Z1316,Z4930,Z1316,Z1316⟩,⟨Z2180,Z5598,Z2180,Z2180⟩,⟨(R (R Z3232 u61 61) u64 64),Z6586,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z518,(R (R Z4312 u20 20) u84 84),(R Z7645 u108 108),Z518⟩,⟨(R u93 Z1493 93),(R (R Z5077 u20 20) u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2383 45),Z6000,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3495,Z6820,Z3495,Z3495⟩⟩,⟨⟨(R Z745 u16 16),(R Z4510 u91 91),(R (R Z7802 u64 64) u108 108),(R Z745 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5221,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6236 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3735,(R Z7145 u108 108),Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R Z7155 u108 108),(R u1 Z5 1)⟩,⟨(R Z771 u80 80),Z4526,(R (R Z7811 u54 54) u64 64),(R Z771 u80 80)⟩,⟨(R u38 Z1729 38),Z5228,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2557 113),Z6248,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z162 u8 8) u20 20),(R Z4011 u8 8),(R Z7355 u108 108),(R (R Z162 u8 8) u20 20)⟩,⟨Z1142,(R (R (R Z4786 u8 8) u20 20) u84 84),Z1142,Z1142⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5411 u20 20) u84 84),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u49 Z2902 49),Z6402,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u103 Z346 103),Z4163,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u103 Z346 103)⟩,⟨Z1330,(R (R (R Z4940 u20 20) u84 84) u91 91),Z1330,Z1330⟩,⟨(R Z2186 u108 108),Z5611,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3242,Z6596,Z3242,Z3242⟩⟩,⟨⟨Z528,Z4326,Z7652,Z528⟩,⟨(R u93 Z1498 93),(R (R Z5087 u20 20) u84 84),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2398 45),Z6014,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3503,Z6826,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,(R (R Z7199 u16 16) u80 80),(R u65 Z31 65)⟩,⟨(R Z906 u20 20),Z4588,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1796 103),Z5261,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2605 113),(R (R Z6300 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4056,(R (R Z7403 u16 16) u80 80),(R Z191 u84 84)⟩,⟨Z1170,(R Z4815 u8 8),Z1170,Z1170⟩,⟨(R u103 Z2013 103),(R Z5449 u91 91),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 Z2986 124),(R Z6446 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z404 u80 80),Z4202,(R (R Z7477 u16 16) u80 80),(R Z404 u80 80)⟩,⟨Z1358,Z4968,Z1358,Z1358⟩,⟨(R Z2238 u108 108),(R Z5671 u91 91),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3321,(R Z6640 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z563 u91 91),Z4378,(R Z7678 u54 54),(R Z563 u91 91)⟩,⟨(R u93 Z1531 93),Z5120,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6068,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3585,(R Z6858 u54 54),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3876,(R Z7264 u64 64),(R u65 Z64 65)⟩,⟨Z981,(R Z4734 u8 8),Z981,Z981⟩,⟨Z1826,(R (R Z5317 u20 20) u84 84),Z1826,Z1826⟩,⟨(R u113 Z2719 113),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z275,Z4083,(R (R Z7424 u16 16) u80 80),Z275⟩,⟨Z1199,(R (R Z4848 u8 8) u91 91),Z1199,Z1199⟩,⟨(R u56 Z2047 56),Z5515,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3037,Z6494,Z3037,Z3037⟩⟩,⟨⟨Z475,Z4236,(R Z7556 u64 64),Z475⟩,⟨Z1419,Z5002,Z1419,Z1419⟩,⟨(R Z2267 u60 60),Z5768,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3372,(R Z6710 u64 64),Z3372,Z3372⟩⟩,⟨⟨Z599,Z4426,(R Z7741 u108 108),Z599⟩,⟨(R u93 Z1582 93),Z5151,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6136,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3642,(R (R (R Z6945 u16 16) u64 64) u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z3980 u8 8),(R (R Z7303 u16 16) u80 80),(R u1 Z101 1)⟩,⟨Z1107,(R Z4757 u8 8),Z1107,Z1107⟩,⟨Z1847,(R (R (R Z5353 u20 20) u84 84) u91 91),Z1847,Z1847⟩,⟨(R u103 Z2829 103),Z6354,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z4128 u20 20) u84 84),(R (R Z7440 u16 16) u80 80),(R (R Z323 u8 8) u39 39)⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z4909 u91 91),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2150,Z5546,Z2150,Z2150⟩,⟨(R u124 (R Z3103 u108 108) 124),Z6554,(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩,⟨⟨Z502,(R (R Z4275 u20 20) u84 84),(R (R Z7617 u64 64) u108 108),Z502⟩,⟨(R u29 Z1478 29),(R Z5061 u91 91),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2322 109),Z5976,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3455,(R (R Z6783 u16 16) u80 80),Z3455,Z3455⟩⟩,⟨⟨(R Z692 u16 16),(R Z4471 u91 91),(R Z7775 u64 64),(R Z692 u16 16)⟩,⟨Z1650,(R (R Z5202 u20 20) u84 84),Z1650,Z1650⟩,⟨(R u113 Z2521 113),Z6194,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3710,(R (R Z7078 u16 16) u80 80),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3761,(R (R Z7173 u16 16) u80 80),(R u65 Z19 65)⟩,⟨Z776,Z4532,(R (R Z7824 u54 54) u108 108),Z776⟩,⟨Z1753,Z5236,Z1753,Z1753⟩,⟨(R u49 Z2576 49),Z6260,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z166 u8 8) u20 20),(R Z4024 u8 8),(R Z7370 u108 108),(R (R Z166 u8 8) u20 20)⟩,⟨Z1146,(R (R (R Z4792 u8 8) u20 20) u84 84),Z1146,Z1146⟩,⟨(R u38 Z1937 38),Z5421,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u113 Z2928 113),Z6414,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z383,Z4172,(R (R Z7464 u16 16) u80 80),Z383⟩,⟨Z1344,(R (R Z4947 u20 20) u84 84),Z1344,Z1344⟩,⟨Z2198,Z5633,Z2198,Z2198⟩,⟨Z3260,Z6606,Z3260,Z3260⟩⟩,⟨⟨Z536,Z4342,Z7657,Z536⟩,⟨(R u29 Z1502 29),Z5096,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2412 109),Z6024,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3528,Z6840,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3847,(R Z7208 u108 108),(R u1 Z36 1)⟩,⟨Z927,Z4656,Z927,Z927⟩,⟨(R u103 Z1808 103),Z5270,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2615 113),(R (R Z6308 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4063,(R (R Z7409 u16 16) u80 80),(R u1 Z195 1)⟩,⟨Z1181,(R Z4821 u8 8),Z1181,Z1181⟩,⟨(R u103 Z2021 103),Z5458,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2999,Z6464,Z2999,Z2999⟩⟩,⟨⟨Z429,(R Z4208 u91 91),(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z429⟩,⟨Z1368,Z4974,Z1368,Z1368⟩,⟨Z2243,(R Z5697 u91 91),Z2243,Z2243⟩,⟨Z3328,(R (R Z6650 u64 64) u108 108),Z3328,Z3328⟩⟩,⟨⟨Z568,Z4383,(R Z7692 u54 54),Z568⟩,⟨Z1553,(R Z5127 u91 91),Z1553,Z1553⟩,⟨(R Z2482 u108 108),Z6086,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3595,(R Z6867 u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R (R Z7277 u64 64) u108 108),(R u65 Z68 65)⟩,⟨(R (R Z986 u84 84) u91 91),(R Z4738 u8 8),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1830,(R (R Z5329 u20 20) u84 84),Z1830,Z1830⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z6332 u16 16) u54 54) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z285,Z4096,(R (R Z7428 u16 16) u80 80),Z285⟩,⟨(R u56 Z1205 56),(R Z4858 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z2074,(R Z5522 u91 91),Z2074,Z2074⟩,⟨(R u124 Z3080 124),(R Z6508 u108 108),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z486,(R (R Z4254 u20 20) u84 84),Z7570,Z486⟩,⟨(R u124 Z1452 124),Z5011,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2305 45),Z5838,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3385,(R Z6763 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4432,(R Z7747 u64 64),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1595 93),Z5173,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2509 113),Z6146,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3649,(R Z6994 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z3986 u8 8) u20 20) u84 84),Z7323,(R u65 Z115 65)⟩,⟨(R Z1120 u54 54),(R (R (R Z4768 u8 8) u20 20) u84 84),(R Z1120 u54 54),(R Z1120 u54 54)⟩,⟨Z1854,(R (R Z5366 u20 20) u84 84),Z1854,Z1854⟩,⟨(R u103 Z2833 103),Z6364,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z331,Z4136,(R (R Z7445 u16 16) u80 80),Z331⟩,⟨(R u93 Z1286 93),Z4920,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u46 46),Z5571,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6564,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z507,(R (R Z4290 u20 20) u84 84),(R Z7636 u108 108),Z507⟩,⟨(R u93 Z1486 93),Z5067,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5986,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3462,(R (R Z6787 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z715,(R Z4486 u91 91),(R (R Z7781 u64 64) u108 108),Z715⟩,⟨(R Z1657 u80 80),Z5209,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2526 49),Z6202,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3719,Z7099,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3767,(R (R Z7190 u16 16) u80 80),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4551,(R (R Z7832 u64 64) u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1761 u102 102),Z5242,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2587 49),Z6278,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z176,(R Z4031 u8 8),(R (R Z7382 u64 64) u108 108),Z176⟩,⟨Z1151,(R Z4799 u8 8),Z1151,Z1151⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),Z5430,(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨Z2942,(R Z6424 u108 108),Z2942,Z2942⟩⟩,⟨⟨Z391,(R (R Z4190 u20 20) u84 84),(R (R (R Z7468 u16 16) u80 80) u108 108),Z391⟩,⟨Z1348,(R Z4954 u91 91),Z1348,Z1348⟩,⟨Z2211,Z5646,Z2211,Z2211⟩,⟨(R u124 Z3297 124),Z6618,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z545,Z4351,(R Z7662 u54 54),Z545⟩,⟨(R u29 Z1506 29),Z5104,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6038,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3538,(R Z6847 u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3855,Z7230,(R u1 Z40 1)⟩,⟨(R Z932 u84 84),Z4675,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,Z5297,Z1818,Z1818⟩,⟨Z2628,(R (R Z6313 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u65 Z233 65),Z4071,(R (R Z7413 u16 16) u80 80),(R u65 Z233 65)⟩,⟨Z1190,(R Z4828 u8 8),Z1190,Z1190⟩,⟨(R u103 Z2026 103),Z5488,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z3022 u60 60),Z6472,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z4215,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z446 65)⟩,⟨Z1376,Z4985,Z1376,Z1376⟩,⟨Z2249,Z5712,Z2249,Z2249⟩,⟨Z3337,(R Z6676 u54 54),Z3337,Z3337⟩⟩,⟨⟨Z575,Z4399,(R Z7707 u54 54),Z575⟩,⟨(R u29 Z1557 29),(R Z5133 u91 91),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6106,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3615,(R Z6875 u54 54),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z87,Z3884,(R (R Z7295 u16 16) u80 80),Z87⟩,⟨(R u93 Z1070 93),(R Z4744 u8 8),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1834,(R (R Z5335 u20 20) u84 84),Z1834,Z1834⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z6341 u16 16) u80 80),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4104,(R (R Z7432 u16 16) u80 80),(R Z296 u102 102)⟩,⟨Z1230,(R Z4867 u8 8),Z1230,Z1230⟩,⟨(R u109 Z2110 109),(R Z5531 u91 91),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u124 Z3087 124),Z6534,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z492,(R (R Z4262 u20 20) u84 84),(R Z7577 u64 64),Z492⟩,⟨(R u29 Z1468 29),Z5041,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2314 109),Z5906,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3422,Z6770,Z3422,Z3422⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4448,(R (R Z7753 u64 64) u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1628 u64 64),Z5186,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2513 113),(R (R Z6176 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3671,(R Z7016 u108 108),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3991 u8 8),Z7334,(R u65 Z125 65)⟩,⟨Z1131,(R (R Z4772 u8 8) u91 91),Z1131,Z1131⟩,⟨Z1863,(R (R Z5376 u20 20) u84 84),Z1863,Z1863⟩,⟨(R u56 Z2850 56),(R Z6376 u108 108),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4143 u91 91),(R (R Z7450 u16 16) u80 80),(R u103 Z335 103)⟩,⟨Z1307,Z4924,Z1307,Z1307⟩,⟨Z2170,(R Z5587 u91 91),Z2170,Z2170⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R Z6576 u108 108),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z511,(R (R Z4295 u20 20) u84 84),(R Z7642 u64 64),Z511⟩,⟨(R u93 Z1490 93),(R (R Z5074 u20 20) u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2362 109),Z5994,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3488,(R Z6801 u54 54),Z3488,Z3488⟩⟩,⟨⟨(R Z721 u80 80),(R Z4494 u91 91),(R Z7796 u64 64),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5215,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2549 113),Z6224,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3729,(R Z7121 u108 108),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,(R (R Z7194 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4568,(R Z7842 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1786 u39 39),(R Z5252 u91 91),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2591 49),(R Z6292 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z185,(R Z4048 u8 8),(R (R Z7398 u16 16) u80 80),Z185⟩,⟨Z1158,(R Z4808 u8 8),Z1158,Z1158⟩,⟨(R u103 Z2008 103),Z5442,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R Z2970 u60 60),Z6438,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z400 u80 80),Z4195,(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z400 u80 80)⟩,⟨Z1354,Z4960,Z1354,Z1354⟩,⟨Z2230,(R Z5658 u91 91),Z2230,Z2230⟩,⟨Z3317,(R Z6632 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R Z559 u91 91),Z4370,(R Z7671 u108 108),(R Z559 u91 91)⟩,⟨(R u62 (R u29 Z1510 29) 62),Z5110,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨Z2440,Z6054,Z2440,Z2440⟩,⟨Z3572,(R Z6851 u54 54),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,Z7240,(R u1 Z44 1)⟩,⟨(R Z958 u20 20),Z4706,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1822,(R (R Z5313 u20 20) u84 84),Z1822,Z1822⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z6318 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u38 Z265 38),Z4077,(R (R Z7419 u16 16) u80 80),(R u38 Z265 38)⟩,⟨Z1195,(R (R Z4838 u8 8) u91 91),Z1195,Z1195⟩,⟨Z2030,Z5498,Z2030,Z2030⟩,⟨(R u124 Z3028 124),Z6486,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z460,Z4231,(R Z7538 u64 64),Z460⟩,⟨Z1386,(R Z4995 u91 91),Z1386,Z1386⟩,⟨Z2257,Z5737,Z2257,Z2257⟩,⟨Z3353,Z6694,Z3353,Z3353⟩⟩,⟨⟨Z585,Z4418,Z7733,Z585⟩,⟨(R u29 Z1567 29),Z5142,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2493 49),Z6118,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3620,(R (R Z6938 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3975 u8 8),(R (R Z7299 u16 16) u80 80),(R u1 Z91 1)⟩,⟨Z1091,(R (R (R Z4752 u8 8) u20 20) u84 84),Z1091,Z1091⟩,⟨Z1838,(R (R Z5345 u20 20) u84 84),Z1838,Z1838⟩,⟨(R u56 Z2794 56),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z300,Z4122,(R (R Z7436 u16 16) u80 80),Z300⟩,⟨(R (R Z1249 u84 84) u120 120),Z4904,(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R u109 Z2122 109),Z5537,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3096 124),(R Z6542 u108 108),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z498,(R (R (R Z4267 u20 20) u84 84) u91 91),Z7599,Z498⟩,⟨(R u29 Z1473 29),(R (R Z5057 u20 20) u84 84),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2318 109),Z5968,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3434,(R Z6778 u64 64),Z3434,Z3434⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4466,(R Z7768 u64 64),(R u109 (R u93 Z660 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R (R Z5196 u20 20) u84 84) u91 91),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2517 113),Z6184,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3677,(R Z7061 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4003 u8 8) u91 91),(R Z7342 u64 64),(R u65 Z129 65)⟩,⟨Z1135,(R Z4779 u8 8),Z1135,Z1135⟩,⟨(R Z1869 u108 108),(R (R Z5398 u20 20) u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),Z6388,(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z4148,(R (R (R Z7454 u16 16) u80 80) u108 108),(R u103 Z342 103)⟩,⟨Z1321,Z4931,Z1321,Z1321⟩,⟨Z2182,Z5602,Z2182,Z2182⟩,⟨(R (R Z3233 u61 61) u64 64),Z6588,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z519,Z4314,Z7646,Z519⟩,⟨(R u93 Z1494 93),(R (R Z5078 u20 20) u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2385 45),(R Z6002 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3496,Z6821,Z3496,Z3496⟩⟩,⟨⟨(R Z747 u16 16),(R Z4511 u91 91),(R Z7803 u54 54),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5222,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2553 113),Z6238,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3737,Z7148,Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3758,(R Z7156 u108 108),(R u1 Z11 1)⟩,⟨(R Z772 u80 80),Z4527,(R (R Z7818 u54 54) u108 108),(R Z772 u80 80)⟩,⟨(R u38 Z1730 38),Z5229,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2558 113),Z6254,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z163 u8 8),(R Z4012 u8 8),(R Z7361 u64 64),(R Z163 u8 8)⟩,⟨Z1143,(R (R (R (R Z4787 u8 8) u20 20) u84 84) u91 91),Z1143,Z1143⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5418,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u49 Z2908 49),Z6404,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z347,Z4167,(R (R (R Z7461 u16 16) u80 80) u108 108),Z347⟩,⟨Z1335,(R (R Z4942 u20 20) u84 84),Z1335,Z1335⟩,⟨(R Z2188 u108 108),Z5612,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3246,(R Z6598 u64 64),Z3246,Z3246⟩⟩,⟨⟨Z530,Z4327,(R Z7653 u108 108),Z530⟩,⟨(R u93 Z1499 93),Z5088,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2409 109),Z6018,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3505,Z6830,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,(R (R Z7200 u16 16) u80 80),(R u65 Z32 65)⟩,⟨(R Z907 u20 20),Z4651,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1797 103),Z5262,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),(R (R Z6302 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4058 u20 20) u84 84),(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z192 u84 84)⟩,⟨Z1172,(R Z4816 u8 8),Z1172,Z1172⟩,⟨(R u103 Z2016 103),(R Z5453 u91 91),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 Z2987 124),Z6454,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z405 u80 80),Z4203,(R (R (R Z7478 u16 16) u64 64) u80 80),(R Z405 u80 80)⟩,⟨Z1359,Z4969,Z1359,Z1359⟩,⟨(R Z2239 u108 108),(R Z5687 u91 91),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3323,(R Z6644 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z564 u91 91),Z4379,(R Z7679 u54 54),(R Z564 u91 91)⟩,⟨(R u93 Z1532 93),Z5121,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R (R Z2461 u16 16) u46 46) u64 64),Z6070,(R (R (R Z2461 u16 16) u46 46) u64 64),(R (R (R Z2461 u16 16) u46 46) u64 64)⟩,⟨Z3589,(R Z6862 u64 64),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3877,(R Z7265 u108 108),(R u65 Z65 65)⟩,⟨(R (R Z983 u84 84) u91 91),(R (R (R Z4735 u8 8) u20 20) u84 84),(R (R Z983 u84 84) u91 91),(R (R Z983 u84 84) u91 91)⟩,⟨Z1827,(R (R Z5321 u20 20) u84 84),Z1827,Z1827⟩,⟨(R u113 Z2720 113),(R (R Z6326 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z276,Z4084,(R (R Z7425 u16 16) u80 80),Z276⟩,⟨Z1200,(R Z4849 u8 8),Z1200,Z1200⟩,⟨(R u103 Z2061 103),Z5516,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z3042,Z6496,Z3042,Z3042⟩⟩,⟨⟨Z478,Z4250,(R (R Z7560 u54 54) u64 64),Z478⟩,⟨Z1425,Z5005,Z1425,Z1425⟩,⟨(R Z2268 u60 60),Z5773,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3373,(R Z6712 u64 64),Z3373,Z3373⟩⟩,⟨⟨Z605,Z4427,Z7742,Z605⟩,⟨(R u93 Z1583 93),Z5152,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z6138,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3644,(R Z6977 u54 54),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3982 u8 8),(R (R Z7305 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R Z1117 u54 54),(R Z4758 u8 8),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z1848,(R (R (R Z5358 u20 20) u84 84) u91 91),Z1848,Z1848⟩,⟨(R u103 Z2830 103),Z6356,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z328,Z4131,(R (R Z7442 u16 16) u80 80),Z328⟩,⟨Z1254,Z4910,Z1254,Z1254⟩,⟨Z2151,Z5550,Z2151,Z2151⟩,⟨(R u124 (R Z3104 u108 108) 124),Z6558,(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩,⟨⟨Z503,(R (R Z4286 u20 20) u84 84),(R Z7618 u54 54),Z503⟩,⟨(R (R u29 Z1483 29) u61 61),Z5062,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2323 109),Z5978,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3456,(R (R Z6784 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4472 u91 91),(R Z7776 u108 108),(R (R Z694 u16 16) u46 46)⟩,⟨(R Z1653 u80 80),(R (R Z5203 u20 20) u84 84),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2522,Z6196,Z2522,Z2522⟩,⟨Z3715,(R (R Z7080 u16 16) u80 80),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,Z7175,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4535,(R (R (R Z7826 u54 54) u64 64) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z5237,Z1754,Z1754⟩,⟨(R u49 Z2577 49),Z6262,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z167 u8 8) u20 20),(R Z4026 u8 8),(R Z7376 u64 64),(R (R Z167 u8 8) u20 20)⟩,⟨Z1147,(R (R (R Z4793 u8 8) u20 20) u84 84),Z1147,Z1147⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z5424,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u113 Z2933 113),Z6416,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z385,Z4186,(R (R Z7465 u16 16) u80 80),Z385⟩,⟨Z1345,(R (R Z4951 u20 20) u84 84),Z1345,Z1345⟩,⟨Z2199,Z5637,Z2199,Z2199⟩,⟨Z3261,(R Z6612 u54 54),Z3261,Z3261⟩⟩,⟨⟨Z539,Z4343,Z7658,Z539⟩,⟨(R u29 Z1503 29),Z5101,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6026 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3531,(R Z6841 u108 108),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3850,Z7209,(R u1 Z37 1)⟩,⟨Z928,Z4670,Z928,Z928⟩,⟨(R u103 Z1809 103),Z5272,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2616 113),(R (R Z6309 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z221 65),Z4066,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u65 Z221 65)⟩,⟨Z1183,(R Z4825 u8 8),Z1183,Z1183⟩,⟨(R u103 Z2022 103),Z5459,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z3018,(R Z6466 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z434 65),Z4209,(R (R Z7484 u16 16) u80 80),(R u65 Z434 65)⟩,⟨Z1369,Z4978,Z1369,Z1369⟩,⟨Z2244,(R Z5701 u91 91),Z2244,Z2244⟩,⟨Z3331,(R Z6656 u54 54),Z3331,Z3331⟩⟩,⟨⟨Z569,Z4384,(R Z7698 u108 108),Z569⟩,⟨(R u29 Z1554 29),(R Z5128 u91 91),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6094,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3596,(R (R Z6868 u64 64) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R Z7278 u54 54),(R u65 Z69 65)⟩,⟨(R Z988 u91 91),(R (R Z4739 u8 8) u91 91),(R Z988 u91 91),(R Z988 u91 91)⟩,⟨Z1831,(R (R Z5330 u20 20) u84 84),Z1831,Z1831⟩,⟨(R (R Z2783 u102 102) u120 120),(R (R Z6334 u16 16) u80 80),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z287,Z4099,(R (R (R Z7429 u16 16) u54 54) u80 80),Z287⟩,⟨(R u56 Z1210 56),(R Z4861 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5525 u91 91),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u124 Z3082 124),(R Z6516 u54 54),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z488,(R (R Z4256 u20 20) u84 84),(R Z7573 u54 54),Z488⟩,⟨(R u124 Z1455 124),Z5016,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u45 Z2306 45),Z5842,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3388,(R (R Z6764 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z615 u108 108),Z4442,(R Z7748 u108 108),(R Z615 u108 108)⟩,⟨(R Z1604 u91 91),Z5177,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u113 Z2510 113),Z6154,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3651,(R Z7002 u108 108),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z3987 u8 8) u20 20) u84 84),(R Z7325 u108 108),(R u65 Z116 65)⟩,⟨(R Z1121 u54 54),(R Z4769 u8 8),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1856,(R (R Z5368 u20 20) u84 84),Z1856,Z1856⟩,⟨(R Z2835 u120 120),Z6366,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z332,Z4138,(R (R (R Z7446 u16 16) u80 80) u108 108),Z332⟩,⟨(R u93 Z1287 93),(R (R Z4921 u20 20) u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u46 46),Z5572,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),Z6570,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z508,(R (R Z4291 u20 20) u84 84),(R Z7638 u54 54),Z508⟩,⟨(R u93 Z1487 93),Z5068,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z5988,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3463,(R (R (R Z6788 u16 16) u54 54) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z718 u80 80),(R Z4487 u91 91),(R Z7782 u54 54),(R Z718 u80 80)⟩,⟨(R Z1658 u80 80),(R Z5210 u91 91),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2530 49),(R Z6208 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3722,(R Z7100 u108 108),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R (R Z7191 u16 16) u80 80),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4552,(R Z7833 u54 54),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1762,Z5246,Z1762,Z1762⟩,⟨(R u49 Z2588 49),Z6282,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z178,(R Z4032 u8 8),(R Z7383 u54 54),Z178⟩,⟨Z1152,(R Z4800 u8 8),Z1152,Z1152⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z5432,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨Z2946,Z6426,Z2946,Z2946⟩⟩,⟨⟨Z392,(R (R Z4191 u20 20) u84 84),(R (R (R (R Z7469 u16 16) u54 54) u80 80) u108 108),Z392⟩,⟨Z1349,Z4955,Z1349,Z1349⟩,⟨Z2212,(R Z5653 u91 91),Z2212,Z2212⟩,⟨Z3300,Z6620,Z3300,Z3300⟩⟩,⟨⟨Z547,Z4352,Z7663,Z547⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5105,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6042 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3540,Z6848,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3857,Z7232,(R u1 Z41 1)⟩,⟨(R Z933 u84 84),Z4676,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,Z5298,Z1819,Z1819⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6314 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z244,(R Z4074 u91 91),(R (R Z7415 u16 16) u80 80),Z244⟩,⟨Z1192,(R Z4831 u8 8),Z1192,Z1192⟩,⟨(R u103 Z2027 103),Z5489,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R Z3023 u60 60),(R Z6476 u54 54),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u65 Z447 65),Z4216,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z447 65)⟩,⟨Z1380,Z4986,Z1380,Z1380⟩,⟨Z2251,Z5716,Z2251,Z2251⟩,⟨Z3339,(R Z6680 u54 54),Z3339,Z3339⟩⟩,⟨⟨Z579,Z4400,(R (R Z7713 u54 54) u108 108),Z579⟩,⟨(R u29 Z1564 29),(R Z5137 u91 91),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z6110 u16 16) u80 80),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3616,(R (R Z6877 u54 54) u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z88,Z3885,(R (R Z7296 u16 16) u80 80),Z88⟩,⟨(R u93 Z1076 93),(R Z4745 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1835,(R (R (R Z5340 u20 20) u84 84) u91 91),Z1835,Z1835⟩,⟨Z2787,(R (R Z6342 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R Z297 u102 102),Z4118,(R (R (R Z7433 u16 16) u64 64) u80 80),(R Z297 u102 102)⟩,⟨Z1235,(R Z4884 u8 8),Z1235,Z1235⟩,⟨(R u109 Z2115 109),Z5532,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z3089 124),Z6536,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z495,(R (R Z4264 u20 20) u84 84),(R Z7590 u108 108),Z495⟩,⟨(R u29 Z1469 29),Z5042,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z5954,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3424,Z6771,Z3424,Z3424⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4450,(R Z7754 u54 54),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5193 u20 20) u84 84),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2514 113),Z6178,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3672,(R (R Z7017 u54 54) u108 108),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3994 u8 8),(R Z7336 u108 108),(R u65 Z126 65)⟩,⟨Z1132,(R Z4773 u8 8),Z1132,Z1132⟩,⟨(R Z1865 u108 108),(R (R Z5377 u20 20) u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 Z2859 56),Z6378,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u103 Z336 103),(R Z4144 u91 91),(R (R Z7451 u16 16) u80 80),(R u103 Z336 103)⟩,⟨Z1309,Z4926,Z1309,Z1309⟩,⟨Z2171,(R Z5593 u91 91),Z2171,Z2171⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),Z6578,(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨Z512,(R (R Z4296 u20 20) u84 84),Z7643,Z512⟩,⟨(R u93 Z1491 93),(R (R Z5075 u20 20) u84 84),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2381 u102 102) u126 126),Z5996,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3489,(R Z6805 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z722,(R Z4495 u91 91),(R Z7797 u108 108),Z722⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5216,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2550 113),Z6228,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3730,(R Z7130 u108 108),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3799,(R (R (R Z7195 u16 16) u80 80) u108 108),(R u65 Z28 65)⟩,⟨Z883,Z4571,Z883,Z883⟩,⟨(R Z1787 u39 39),(R Z5253 u91 91),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2602 113),(R (R Z6294 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4050,(R (R Z7399 u16 16) u80 80),(R Z188 u84 84)⟩,⟨Z1160,(R Z4812 u8 8),Z1160,Z1160⟩,⟨(R u103 Z2009 103),(R Z5443 u91 91),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 Z2975 124),Z6440,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z401 u80 80),Z4198,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z401 u80 80)⟩,⟨Z1355,Z4965,Z1355,Z1355⟩,⟨Z2235,(R Z5662 u91 91),Z2235,Z2235⟩,⟨Z3318,(R (R Z6633 u54 54) u108 108),Z3318,Z3318⟩⟩,⟨⟨Z560,Z4372,(R (R Z7672 u64 64) u108 108),Z560⟩,⟨(R u93 Z1527 93),Z5114,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6058,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3575,(R Z6855 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,(R Z7241 u108 108),(R u1 Z45 1)⟩,⟨(R Z959 u20 20),Z4707,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1823,(R (R Z5314 u20 20) u84 84),Z1823,Z1823⟩,⟨(R u113 Z2708 113),(R (R Z6320 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u38 Z266 38),Z4078,(R (R Z7421 u16 16) u80 80),(R u38 Z266 38)⟩,⟨Z1196,(R (R Z4839 u8 8) u91 91),Z1196,Z1196⟩,⟨(R u38 Z2041 38),Z5502,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u124 Z3030 124),Z6488,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z465,Z4232,(R (R Z7547 u54 54) u108 108),Z465⟩,⟨Z1413,(R Z4996 u91 91),Z1413,Z1413⟩,⟨Z2260,Z5738,Z2260,Z2260⟩,⟨Z3355,Z6696,Z3355,Z3355⟩⟩,⟨⟨(R Z588 u16 16),Z4419,(R Z7734 u108 108),(R Z588 u16 16)⟩,⟨(R u29 Z1568 29),Z5143,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),Z6122,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3633,(R (R (R Z6939 u16 16) u80 80) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3976 u8 8),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u1 Z92 1)⟩,⟨Z1095,(R Z4753 u8 8),Z1095,Z1095⟩,⟨Z1839,(R (R Z5347 u20 20) u84 84),Z1839,Z1839⟩,⟨(R u56 Z2796 56),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z314,Z4123,(R (R (R Z7437 u16 16) u80 80) u108 108),Z314⟩,⟨(R (R Z1250 u84 84) u120 120),Z4906,(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R u109 Z2128 109),Z5541,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z6544 u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z499,(R (R (R Z4268 u20 20) u84 84) u91 91),(R Z7605 u108 108),Z499⟩,⟨(R u29 Z1474 29),Z5058,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2319 109),(R (R Z5970 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3451,(R (R Z6780 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4467,(R Z7769 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1639,(R (R Z5197 u20 20) u84 84),Z1639,Z1639⟩,⟨(R u113 Z2518 113),Z6186,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3679,(R (R Z7069 u16 16) u80 80),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4004 u8 8) u91 91),Z7344,(R u65 Z130 65)⟩,⟨Z1137,(R Z4783 u8 8),Z1137,Z1137⟩,⟨(R Z1870 u108 108),(R (R Z5402 u20 20) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R u56 Z2865 56) u64 64),Z6390,(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z343,Z4151,(R (R Z7455 u16 16) u80 80),Z343⟩,⟨Z1322,Z4932,Z1322,Z1322⟩,⟨(R Z2183 u108 108),Z5603,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6590,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z522,Z4318,(R Z7647 u54 54),Z522⟩,⟨(R u93 Z1495 93),(R (R Z5081 u20 20) u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z6004 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3498,(R Z6822 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z748 u16 16),(R Z4512 u91 91),(R Z7807 u64 64),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5223 u91 91),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2554 113),Z6240,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3738,Z7149,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38023 ok38023)
