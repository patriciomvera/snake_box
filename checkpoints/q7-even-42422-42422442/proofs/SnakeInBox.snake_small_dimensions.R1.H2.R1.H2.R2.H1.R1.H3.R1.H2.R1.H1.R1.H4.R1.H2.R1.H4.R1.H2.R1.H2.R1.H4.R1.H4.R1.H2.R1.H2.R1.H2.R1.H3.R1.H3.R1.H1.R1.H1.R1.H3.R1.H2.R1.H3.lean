import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s19166 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11543085080) (lf 57349) (lf 57349)) (node (lf 130303739125901) (lf 738675560972320788) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287348761) (lf 17181802604) (lf 53332287348761) (lf 53332287348761)) (lf 3195205)) (node (node (lf 4899151881) (lf 95668115193886) (lf 4899151881) (lf 4899151881)) (node (lf 12819161239) (lf 792724804284579878) (lf 12819161239) (lf 12819161239)) (lf 141302345490641) (lf 3539325)) (node (node (lf 44531361882121) (lf 123156980039726) (lf 44531361882121) (lf 44531361882121)) (node (lf 1026937276696404162) (lf 1130534364192292972) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 128108541542600) (lf 11544059948)) (node (node (lf 1286299) (lf 139653010145376) (lf 1286299) (lf 1286299)) (node (lf 14966988999) (lf 134150351650836) (lf 14966988999) (lf 14966988999)) (lf 1711431637323710524) (lf 1144031964036055126))) (node (node (node (lf 1335435) (lf 963880277192015896) (lf 1335435) (lf 1335435)) (node (lf 8707709976289488437388) (lf 882790749182656534) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1827027) (lf 1153051257985663012) (lf 1827027) (lf 1827027)) (lf 3277145)) (node (node (lf 1155085) (lf 8265042151815214858270) (lf 1155085) (lf 1155085)) (node (lf 1400987) (lf 1130511270421233712) (lf 1400987) (lf 1400987)) (lf 1925351) (lf 89620666875928)) (node (node (lf 936828446616682632) (lf 117653516156980) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1646665) (lf 127552476479496) (lf 1646665) (lf 1646665)) (lf 15906668716) (lf 1335348)) (node (node (lf 10551960982613777399830) (lf 891797947497889800) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 53331750363153) (lf 96768029491236) (lf 53331750363153) (lf 53331750363153)) (lf 3219847) (lf 702640711807500304))) (node (node (node (lf 11074084997) (lf 774704902915325980) (lf 11074084997) (lf 11074084997)) (node (lf 8781505959783715651726) (lf 13154607172) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6241820701) (lf 1153051260938453072) (lf 6241820701) (lf 6241820701)) (lf 3178857)) (node (node (lf 774704907479523466) (lf 11543150636) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8523358271) (lf 1130512371275055172) (lf 8523358271) (lf 8523358271)) (lf 6778560549) (lf 1335320)) (node (node (lf 46732801187861) (lf 123151745384512) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729259970569) (lf 8560226073697495678984) (lf 57729259970569) (lf 57729259970569)) (lf 7852564533) (lf 109964249628744)) (node (node (lf 94569074278532) (lf 698140415009931276) (lf 94569074278532) (lf 94569074278532)) (node (lf 64327403610181) (lf 17181229094) (lf 64327403610181) (lf 64327403610181)) (lf 3457297) (lf 9371729694952907980816))) (node (node (node (lf 4765048839) (lf 7896107269240841109532) (lf 4765048839) (lf 4765048839)) (node (lf 11879694480) (lf 16375832692) (lf 11879694480) (lf 11879694480)) (lf 17114603743) (lf 3228021)) (node (node (lf 11745239183) (lf 139649520484396) (lf 11745239183) (lf 11745239183)) (node (lf 565315) (lf 1130533262130511942) (lf 565315) (lf 565315)) (lf 7986798663) (lf 86865915412510)) (node (node (lf 10671546515) (lf 8265105225299742343240) (lf 10671546515) (lf 10671546515)) (node (lf 8560226109437932765320) (lf 738667310608580620) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577781975) (lf 622659)) (node (node (lf 7046733833) (lf 1071941932861472780) (lf 7046733833) (lf 7046733833)) (node (lf 48934106587159) (lf 127556637229126) (lf 48934106587159) (lf 48934106587159)) (lf 3522847) (lf 116557896908816)))) (node (node (node (node (lf 155659) (lf 11677319192) (lf 155659) (lf 155659)) (node (lf 103915728511117) (lf 85222083985428) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972287513) (lf 17181884534) (lf 48933972287513) (lf 48933972287513)) (lf 3162439)) (node (node (lf 79174032212100) (lf 86866519293982) (lf 79174032212100) (lf 79174032212100)) (node (lf 516147) (lf 891803996086911014) (lf 516147) (lf 516147)) (lf 140752589668572) (lf 3506559)) (node (node (lf 10035389090457605750792) (lf 5100798004) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1026937276495052932) (lf 140754334679156) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9224444023324234301610) (lf 95662612267043)) (node (node (lf 1286173) (lf 698139315229851656) (lf 1286173) (lf 1286173)) (node (lf 16040681671) (lf 9002758786880050085908) (lf 16040681671) (lf 16040681671)) (lf 1720444884026638398) (lf 15033720928))) (node (node (node (lf 7158066364012550996100) (lf 139646433067032) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026184060943) (lf 1044920335768289302) (lf 61026184060943) (lf 61026184060943)) (node (lf 1728715) (lf 1062940778773020710) (lf 1728715) (lf 1728715)) (lf 3539291)) (node (node (lf 42334217805837) (lf 10603823134) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362575917) (lf 96767425839152) (lf 4362575917) (lf 4362575917)) (lf 1925283) (lf 10939269144)) (node (node (lf 936845489248239752) (lf 1008923970718318644) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 40136939708425) (lf 6493992579054663139336) (lf 40136939708425) (lf 40136939708425)) (lf 140203773485231) (lf 116559171977280)) (node (node (lf 999903581552459926) (lf 1044920334828765192) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14027399313) (lf 11006574628) (lf 14027399313) (lf 14027399313)) (lf 3514795) (lf 7379409277394614468624))) (node (node (node (lf 13221601413) (lf 7895990175650529263644) (lf 13221601413) (lf 13221601413)) (node (lf 3288719405) (lf 16845946950) (lf 3288719405) (lf 3288719405)) (lf 15101305045) (lf 3178861)) (node (node (lf 17043571204103) (lf 900814488574951468) (lf 17043571204103) (lf 17043571204103)) (node (lf 1564847) (lf 1044942876092203076) (lf 1564847) (lf 1564847)) (lf 15906676933) (lf 139646432993304)) (node (node (lf 954848892909928580) (lf 14227767360) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 57730333745161) (lf 1153049057083326472) (lf 57730333745161) (lf 57730333745161)) (lf 16443547861) (lf 963880284506996808)) (node (node (lf 1368103) (lf 1130494775330652172) (lf 1368103) (lf 1368103)) (node (lf 102762089264516544363790356) (lf 135251742343216) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3326231) (lf 900799095143661584))) (node (node (node (lf 13355786375) (lf 10469605404) (lf 13355786375) (lf 13355786375)) (node (lf 64324987297813) (lf 2097403) (lf 64324987297813) (lf 64324987297813)) (lf 14967038111) (lf 3277175)) (node (node (lf 96217938911367) (lf 11677466670) (lf 96217938911367) (lf 96217938911367)) (node (lf 1614019) (lf 1044949473161969744) (lf 1614019) (lf 1614019)) (lf 15638257863) (lf 107212987531294)) (node (node (lf 14429708439) (lf 963886874261880908) (lf 14429708439) (lf 14429708439)) (node (lf 7181279307) (lf 90169483231246) (lf 7181279307) (lf 7181279307)) (lf 2105591) (lf 963886881576763476)) (node (node (lf 11611234443) (lf 140747891376140) (lf 11611234443) (lf 11611234443)) (node (lf 65426780905495) (lf 127557308317776) (lf 65426780905495) (lf 65426780905495)) (lf 3457325) (lf 139647641436176)))) (node (node (node (node (lf 1138821) (lf 5100699672) (lf 1138821) (lf 1138821)) (node (lf 130304812884133) (lf 1107970730417373204) (lf 130304812884133) (lf 130304812884133)) (node (lf 778323) (lf 8560081973902582349860) (lf 778323) (lf 778323)) (lf 3293511)) (node (node (lf 109960827576454) (lf 1144001175226843166) (lf 109960827576454) (lf 109960827576454)) (node (lf 1548459) (lf 1044926383417786406) (lf 1548459) (lf 1548459)) (lf 876647) (lf 89619861766160)) (node (node (lf 97316511015049) (lf 524340) (lf 97316511015049) (lf 97316511015049)) (node (lf 12027736542807803314182) (lf 82472499068936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 7315693645) (lf 10939269172)) (node (node (lf 846763051944411276) (lf 16845438984) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1071971074081079438) (lf 90170020102166) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 9445881521099733975230) (lf 17047249022))) (node (node (node (lf 2483101701) (lf 15033171992) (lf 2483101701) (lf 2483101701)) (node (lf 97318524477583) (lf 1130538756467507222) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663131) (lf 8560226106682844512324) (lf 1663131) (lf 1663131)) (lf 3440993)) (node (node (lf 95118293049483) (lf 9371909846634584522782) (lf 95118293049483) (lf 95118293049483)) (node (lf 499765) (lf 1062946279485440048) (lf 499765) (lf 499765)) (lf 1876069) (lf 109964249595928)) (node (node (lf 14161191059) (lf 1144037459110920244) (lf 14161191059) (lf 14161191059)) (node (lf 57730333745223) (lf 747672310840082440) (lf 57730333745223) (lf 57730333745223)) (lf 1144045712696983726) (lf 117660831105088)) (node (node (lf 319523) (lf 1130534357481406472) (lf 319523) (lf 319523)) (node (lf 1728595) (lf 134151425392676) (lf 1728595) (lf 1728595)) (lf 3227913) (lf 6420241635954756255760))) (node (node (node (lf 1105927) (lf 10469408796) (lf 1105927) (lf 1105927)) (node (lf 3288719377) (lf 1269848) (lf 3288719377) (lf 3288719377)) (lf 6510338135) (lf 3342701)) (node (node (lf 9961448981879765196810) (lf 963864884029259820) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 17114325167) (lf 1130534361507938372) (lf 17114325167) (lf 17114325167)) (lf 15369543845) (lf 954852741669879836)) (node (node (lf 116558702747780) (lf 15033172032) (lf 116558702747780) (lf 116558702747780)) (node (lf 114912455614601) (lf 90169349013516) (lf 114912455614601) (lf 114912455614601)) (lf 1684415537856004182) (lf 116553870311459)) (node (node (lf 3288653861) (lf 891797947766325260) (lf 3288653861) (lf 3288653861)) (node (lf 134704470204565) (lf 13154058308) (lf 134704470204565) (lf 134704470204565)) (lf 3391773) (lf 1143993478645547024))) (node (node (node (lf 11208417415) (lf 117658213859356) (lf 11208417415) (lf 11208417415)) (node (lf 1466535) (lf 891802896575283236) (lf 1466535) (lf 1466535)) (lf 1843297) (lf 3187075)) (node (node (lf 1187857) (lf 954858784151928878) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 130852286480472) (lf 1613893) (lf 1613893)) (lf 16040911015) (lf 1008893184392585246)) (node (node (lf 48929945346057) (lf 1008923970718318668) (lf 48929945346057) (lf 48929945346057)) (node (lf 59928820162635) (lf 17181032462) (lf 59928820162635) (lf 59928820162635)) (lf 2007273) (lf 14228676692)) (node (node (lf 59926672416805) (lf 1130511268139532302) (lf 59926672416805) (lf 59926672416805)) (node (lf 999917328870719638) (lf 15570108504) (lf 999917328870719638) (lf 999917328870719638)) (lf 3375425) (lf 85767007469592)))) (node (node (node (node (lf 1138823) (lf 116553870213144) (lf 1138823) (lf 1138823)) (node (lf 8707709976289488486564) (lf 747682760361295894) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1810643) (lf 891802892078989348) (lf 1810643) (lf 1810643)) (lf 3424597)) (node (node (lf 9597722763) (lf 10603724830) (lf 9597722763) (lf 9597722763)) (node (lf 1564827) (lf 1130537658029604902) (lf 1564827) (lf 1564827)) (lf 1892581) (lf 9664225296)) (node (node (lf 114908697043081) (lf 963880277192015924) (lf 114908697043081) (lf 114908697043081)) (node (lf 118210990497927) (lf 107761266884616) (lf 118210990497927) (lf 118210990497927)) (lf 130307833233580) (lf 117658683621428)) (node (node (lf 8117414155484147122316) (lf 792718755695558664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1712209) (lf 17181098006) (lf 1712209) (lf 1712209)) (lf 17249059040) (lf 954842291477086224))) (node (node (node (lf 4630683653) (lf 711654507326717980) (lf 4630683653) (lf 4630683653)) (node (lf 131403384938639) (lf 11141341222) (lf 131403384938639) (lf 131403384938639)) (node (lf 6510321741) (lf 8707908146763358076998) (lf 6510321741) (lf 6510321741)) (lf 3195235)) (node (node (lf 95118293049477) (lf 95669054717996) (lf 95118293049477) (lf 95118293049477)) (node (lf 12684992669) (lf 1130538758212337712) (lf 12684992669) (lf 12684992669)) (lf 7047258149) (lf 116561319460888)) (node (node (lf 29139004497941) (lf 1008916274136809536) (lf 29139004497941) (lf 29139004497941)) (node (lf 57729796874309) (lf 882780299661443080) (lf 57729796874309) (lf 57729796874309)) (lf 9224480056519836713138) (lf 548928)) (node (node (lf 1466531) (lf 1130538755527983112) (lf 1466531) (lf 1466531)) (node (lf 14295916691) (lf 114360350015526) (lf 14295916691) (lf 14295916691)) (lf 3211535) (lf 94567664025616))) (node (node (node (lf 1543626759) (lf 10469507100) (lf 1543626759) (lf 1543626759)) (node (lf 35737416605713) (lf 15838961772) (lf 35737416605713) (lf 35737416605713)) (lf 6376054815) (lf 3260783)) (node (node (lf 87420906365063) (lf 117659287601196) (lf 87420906365063) (lf 87420906365063)) (node (lf 175926223028284) (lf 140754334285892) (lf 175926223028284) (lf 175926223028284)) (lf 7047274567) (lf 13087506460)) (node (node (lf 47830836387863) (lf 1008916274136842312) (lf 47830836387863) (lf 47830836387863)) (node (lf 128106595131529) (lf 114358605185036) (lf 128106595131529) (lf 128106595131529)) (lf 16577880279) (lf 123151745384515)) (node (node (lf 7046832167) (lf 1044920335097200652) (lf 7046832167) (lf 7046832167)) (node (lf 1098995421161226388) (lf 135253084520516) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3522845) (lf 954842291477512208))) (node (node (node (lf 1122313) (lf 94568603549726) (lf 1122313) (lf 1122313)) (node (lf 1368215) (lf 1062939682415673380) (lf 1368215) (lf 1368215)) (lf 1585320401457348696) (lf 3416479)) (node (node (lf 26939175854089) (lf 7896161322331974303790) (lf 26939175854089) (lf 26939175854089)) (node (lf 97926681115941660810297348) (lf 1130537662458789992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1908841) (lf 1144003926154002462)) (node (node (lf 1261056275853262856) (lf 117661971955796) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 59928551661581) (lf 107762072190996) (lf 59928551661581) (lf 59928551661581)) (lf 2056435) (lf 1008923970718318659)) (node (node (lf 97318390292645) (lf 1071941932995690510) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798001593970114710) (lf 129757942218856) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3506497) (lf 10603446296))))) (node (node (node (node (node (lf 90117) (lf 1144008871808172056) (lf 90117) (lf 90117)) (node (lf 103915728511141) (lf 747682760227078164) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106505241) (lf 135255903092846) (lf 48934106505241) (lf 48934106505241)) (lf 3227973)) (node (node (lf 79791760533807327459983364) (lf 9371729702649489375262) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16577257623) (lf 1130500274633703462) (lf 16577257623) (lf 16577257623)) (lf 141302345474257) (lf 3359103)) (node (node (lf 44533509398541) (lf 9371954891426951331886) (lf 44533509398541) (lf 44533509398541)) (node (lf 954873085387358340) (lf 1130537662727225452) (lf 954873085387358340) (lf 954873085387358340)) (lf 7449976939) (lf 11543273516)) (node (node (lf 1302683) (lf 698134917183275016) (lf 1302683) (lf 1302683)) (node (lf 16040730823) (lf 135249863294996) (lf 16040730823) (lf 16040730823)) (lf 2089087) (lf 1144031961552699459))) (node (node (node (lf 1597579) (lf 13422362648) (lf 1597579) (lf 1597579)) (node (lf 1433647) (lf 1130511268676403222) (lf 1433647) (lf 1433647)) (node (lf 1827019) (lf 8560081975002093977638) (lf 1827019) (lf 1827019)) (lf 3359067)) (node (node (lf 24740957921293) (lf 109961766567966) (lf 24740957921293) (lf 24740957921293)) (node (lf 2056363) (lf 891809493645049904) (lf 2056363) (lf 2056363)) (lf 1892547) (lf 89620801110040)) (node (node (lf 7674638247921714299016) (lf 123151745384500) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 44535120453701) (lf 129751499767816) (lf 44535120453701) (lf 44535120453701)) (lf 1957999) (lf 1597492)) (node (node (lf 10551960982613777399822) (lf 936833943771676680) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1513254010118275088) (lf 107763145932836) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3227907) (lf 85771570872336))) (node (node (node (lf 13221568645) (lf 7895981168451274506268) (lf 13221568645) (lf 13221568645)) (node (lf 8781505959783715618958) (lf 16845930564) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 761933) (lf 1062977062656868440) (lf 761933) (lf 761933)) (lf 3211625)) (node (node (lf 774704907278172292) (lf 94563100786732) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 4228243487) (lf 936856485035114564) (lf 4228243487) (lf 4228243487)) (lf 15906709733) (lf 548888)) (node (node (lf 117108525670547) (lf 622656) (lf 117108525670547) (lf 117108525670547)) (node (lf 57730333810761) (lf 1044909887320686600) (lf 57730333810761) (lf 57730333810761)) (lf 7852433461) (lf 954873077803057219)) (node (node (lf 125355869642914) (lf 10403020812) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933972254741) (lf 114361021104176) (lf 48933972254741) (lf 48933972254741)) (lf 3490065) (lf 79169132593168))) (node (node (node (lf 9597689991) (lf 109961632350236) (lf 9597689991) (lf 9597689991)) (node (lf 11879678096) (lf 16846323828) (lf 11879678096) (lf 11879678096)) (lf 15101321375) (lf 3277173)) (node (node (lf 96217938911371) (lf 95662612316206) (lf 96217938911371) (lf 96217938911371)) (node (lf 581699) (lf 1071965573368102982) (lf 581699) (lf 581699)) (lf 6912794663) (lf 107212987432990)) (node (node (lf 118208171532435) (lf 117661166649416) (lf 118208171532435) (lf 118208171532435)) (node (lf 1044945627757707400) (lf 1153012773467504652) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 2023639) (lf 1597516)) (node (node (lf 7046832137) (lf 1098963530625744908) (lf 7046832137) (lf 7046832137)) (node (lf 65426915254343) (lf 135253218738246) (lf 65426915254343) (lf 65426915254343)) (lf 3309861) (lf 9371900831738748370960)))) (node (node (node (node (lf 286739) (lf 1144009971319816216) (lf 286739) (lf 286739)) (node (lf 130304812916909) (lf 137998642118676) (lf 130304812916909) (lf 130304812916909)) (node (lf 53332287234073) (lf 6494001601647080685604) (lf 53332287234073) (lf 53332287234073)) (lf 3211591)) (node (node (lf 900799099506311300) (lf 954849988058710046) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 516139) (lf 936839992360697894) (lf 516139) (lf 516139)) (lf 140752589668560) (lf 3539327)) (node (node (lf 10035389090457605734408) (lf 116553870213172) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1630279) (lf 76974940848136) (lf 1630279) (lf 1630279)) (lf 1941613) (lf 1008901984982138926)) (node (node (lf 10478164998020038606868) (lf 1130484879457419272) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16040648847) (lf 9003056024455457079316) (lf 16040648847) (lf 16040648847)) (lf 141304358953199) (lf 15033172035))) (node (node (node (lf 1089541) (lf 963886874261880856) (lf 1089541) (lf 1089541)) (node (lf 61026049777679) (lf 1071941933532561430) (lf 61026049777679) (lf 61026049777679)) (node (lf 2056403) (lf 1153049059096592422) (lf 2056403) (lf 2056403)) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 1144001175227039774) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362575901) (lf 138000521166896) (lf 4362575901) (lf 4362575901)) (lf 1990851) (lf 4496818200)) (node (node (lf 1204243) (lf 14362001460) (lf 1204243) (lf 1204243)) (node (lf 48933703852103) (lf 738665111585325064) (lf 48933703852103) (lf 48933703852103)) (lf 17114718439) (lf 116553870237760)) (node (node (lf 999903581552459918) (lf 1130531058946473992) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 15101206673) (lf 127554355527716) (lf 15101206673) (lf 15101206673)) (lf 3547567) (lf 711647911062257680))) (node (node (node (lf 11074183301) (lf 95667980976156) (lf 11074183301) (lf 11074183301)) (node (lf 35737416622125) (lf 13959913552) (lf 35737416622125) (lf 35737416622125)) (lf 15101304989) (lf 3195245)) (node (node (lf 25840603766799) (lf 7896107278036934131756) (lf 25840603766799) (lf 25840603766799)) (node (lf 1564831) (lf 1130531062973005892) (lf 1564831) (lf 1564831)) (lf 15906676901) (lf 139651063988248)) (node (node (lf 116558702747794) (lf 1144030862041055296) (lf 116558702747794) (lf 116558702747794)) (node (lf 128106595147973) (lf 1153051256106614792) (lf 128106595147973) (lf 128106595147973)) (lf 134706416615636) (lf 13422362691)) (node (node (lf 10847144907794593103878) (lf 792718755963994124) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 102762974726248130400632852) (lf 17181311024) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3408153) (lf 79169937997840))) (node (node (node (lf 10134610055) (lf 1144000075715411996) (lf 10134610055) (lf 10134610055)) (node (lf 11363464594523139899412) (lf 747687708499165220) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 2089183) (lf 3309943)) (node (node (lf 10671480967) (lf 1144009971319963694) (lf 10671480967) (lf 10671480967)) (node (lf 1630403) (lf 1107999867945271376) (lf 1630403) (lf 1630403)) (lf 15638257831) (lf 954852741804097566)) (node (node (lf 963857191810515078) (lf 1008922871206674508) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 5167996939) (lf 96766553096206) (lf 5167996939) (lf 5167996939)) (lf 2023657) (lf 1008922875703066708)) (node (node (lf 11745452171) (lf 738675560569667598) (lf 11745452171) (lf 11745452171)) (node (lf 118211661586583) (lf 129756331606096) (lf 118211661586583) (lf 118211661586583)) (lf 3424565) (lf 783712100156669976)))) (node (node (node (node (lf 1204357) (lf 426008) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 140754333892628) (lf 130303739076749) (lf 130303739076749)) (node (lf 778315) (lf 7305793448880598712356) (lf 778315) (lf 778315)) (lf 3342663)) (node (node (lf 109960827576452) (lf 900806791725056030) (lf 109960827576452) (lf 109960827576452)) (node (lf 1548443) (lf 1130531060959739942) (lf 1548443) (lf 1548443)) (lf 942183) (lf 89619861864464)) (node (node (lf 114908697059465) (lf 139646432968756) (lf 114908697059465) (lf 114908697059465)) (node (lf 98531217821732469624815622) (lf 90169080578056) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7315497005) (lf 13086752820)) (node (node (lf 990878240020267148) (lf 738675560167014408) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1071978771065159822) (lf 108861718052886) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9445881521099197104318) (lf 711647907975200784))) (node (node (node (lf 4630585349) (lf 17046683672) (lf 4630585349) (lf 4630585349)) (node (lf 131403519221927) (lf 11006148635) (lf 131403519221927) (lf 131403519221927)) (node (lf 9224371956932425629850) (lf 1044942872669519940) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490145)) (node (node (lf 86321394720901) (lf 123155906297886) (lf 86321394720901) (lf 86321394720901)) (node (lf 4094009373) (lf 1130533260654116912) (lf 4094009373) (lf 4094009373)) (lf 7315726437) (lf 10939367448)) (node (node (lf 7748434236364146507923) (lf 17046683700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 48933166964745) (lf 1153012773199069192) (lf 48933166964745) (lf 48933166964745)) (lf 7986913395) (lf 123151745310784)) (node (node (lf 1351843) (lf 1098963530357309448) (lf 1351843) (lf 1351843)) (node (lf 5839167571) (lf 135250937036836) (lf 5839167571) (lf 5839167571)) (lf 3326217) (lf 774698305040252944))) (node (node (node (lf 1006706695) (lf 1144000075715215388) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622097) (lf 2056280) (lf 35737416622097) (lf 35737416622097)) (lf 8523620447) (lf 3162479)) (node (node (lf 9961448981879765196806) (lf 1008900880974053420) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 17114325151) (lf 1130537660042870852) (lf 17114325151) (lf 17114325151)) (lf 9003074085041038983332) (lf 10469269532)) (node (node (lf 1237015) (lf 17046683712) (lf 1237015) (lf 1237015)) (node (lf 128106595147913) (lf 91268860657676) (lf 128106595147913) (lf 128106595147913)) (lf 1684411689229664342) (lf 116561319460940)) (node (node (lf 2617548809) (lf 1130512367516958732) (lf 2617548809) (lf 2617548809)) (node (lf 1098999269653364932) (lf 127556503011396) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3440925) (lf 7822320286348798918672))) (node (node (node (lf 13355901063) (lf 123155772080156) (lf 13355901063) (lf 13355901063)) (node (lf 1466519) (lf 1130512369127571492) (lf 1466519) (lf 1466519)) (lf 53332690018385) (lf 3219847)) (node (node (lf 9346855575561) (lf 963865983540887598) (lf 9346855575561) (lf 9346855575561)) (node (lf 97926681115943860034904130) (lf 1130533264412213352) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16577781959) (lf 10940039198)) (node (node (lf 48929945329673) (lf 14362001484) (lf 48929945329673) (lf 48929945329673)) (node (lf 59928820162629) (lf 82473304375316) (lf 59928820162629) (lf 59928820162629)) (lf 2105577) (lf 1144030864524427348)) (node (node (lf 59926672416781) (lf 1044920335231418382) (lf 59926672416781) (lf 59926672416781)) (node (lf 1108007568553951382) (lf 15838576728) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3408193) (lf 10469212184)))) (node (node (node (node (lf 1204359) (lf 524312) (lf 1204359) (lf 1204359)) (node (lf 8707655931444491223180) (lf 1130494776001740822) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1810635) (lf 8560181053094384680996) (lf 1810635) (lf 1810635)) (lf 3539285)) (node (node (lf 13624254603) (lf 1144001175226941470) (lf 13624254603) (lf 13624254603)) (node (lf 2056383) (lf 1130538757541249062) (lf 2056383) (lf 2056383)) (lf 1925349) (lf 13087408144)) (node (node (lf 114910844559501) (lf 1008916274136809524) (lf 114910844559501) (lf 114910844559501)) (node (lf 15503909063) (lf 108860778528776) (lf 15503909063) (lf 15503909063)) (lf 130307833233580) (lf 123156241842228)) (node (node (lf 1302559) (lf 1130500272620437512) (lf 1302559) (lf 1302559)) (node (lf 53331750395977) (lf 1062931982679998486) (lf 53331750395977) (lf 53331750395977)) (lf 3162371) (lf 963849490866044944))) (node (node (node (lf 4630814725) (lf 711654508132024348) (lf 4630814725) (lf 4630814725)) (node (lf 7010555477762724118670) (lf 16845684774) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 794717) (lf 1153051260267364422) (lf 794717) (lf 794717)) (lf 3228003)) (node (node (lf 6346382602072256233604) (lf 94562295382060) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12684984476) (lf 140749300785200) (lf 12684984476) (lf 12684984476)) (lf 7852630117) (lf 117658683621400)) (node (node (lf 46731190542357) (lf 13422362688) (lf 46731190542357) (lf 46731190542357)) (node (lf 44535120437257) (lf 8560172030501967134728) (lf 44535120437257) (lf 44535120437257)) (lf 2007157) (lf 1597504)) (node (node (lf 3557138469) (lf 140747891343368) (lf 3557138469) (lf 3557138469)) (node (lf 16309215443) (lf 127554489745446) (lf 16309215443) (lf 16309215443)) (lf 3244303) (lf 9371720687753653223440))) (node (node (node (lf 2617368583) (lf 1144000075715313692) (lf 2617368583) (lf 2617368583)) (node (lf 4362477585) (lf 16846258284) (lf 4362477585) (lf 4362477585)) (lf 8523603999) (lf 3285391)) (node (node (lf 9731956871) (lf 9371909854331165917228) (lf 9731956871) (lf 9731956871)) (node (lf 1441187619047702576) (lf 138001997561926) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7047274535) (lf 1144003926019784732)) (node (node (lf 47830836371463) (lf 13422395464) (lf 47830836371463) (lf 47830836371463)) (node (lf 128107132035209) (lf 127552744914956) (lf 128107132035209) (lf 128107132035209)) (lf 17114783975) (lf 123158389325900)) (node (node (lf 7046750217) (lf 1130531059214909452) (lf 7046750217) (lf 7046750217)) (node (lf 9003002017000365523092) (lf 17181474884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3359007) (lf 963849490866470928))) (node (node (node (lf 1677860873) (lf 9371720695450234617886) (lf 1677860873) (lf 1677860873)) (node (lf 2023591) (lf 1071946881670430756) (lf 2023591) (lf 2023591)) (lf 1585320401457348688) (lf 3441021)) (node (node (lf 44531361898505) (lf 116559910174766) (lf 44531361898505) (lf 44531361898505)) (node (lf 97926681115943859833552900) (lf 1108013062084804712) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1621353597059760200) (lf 1144001175226966046)) (node (node (lf 1261056275853246472) (lf 123159530176596) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 100344237589254090412032012) (lf 114359142055956) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 2056427) (lf 14362001443)) (node (node (lf 97318390292621) (lf 1130534357884059662) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 135255500439656) (lf 53332287348821) (lf 53332287348821)) (lf 3522881) (lf 1144001175226662936))))) (node (node (node (node (node (lf 286725) (lf 95661806960664) (lf 286725) (lf 286725)) (node (lf 97318390243469) (lf 792718756500865044) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287332425) (lf 135256305746036) (lf 53332287332425) (lf 53332287332425)) (lf 3260741)) (node (node (lf 110510650499207) (lf 86865713987614) (lf 110510650499207) (lf 110510650499207)) (node (lf 1107989973884518550) (lf 882796796832153638) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 1153045214564942032) (lf 3383707)) (node (node (lf 44533509398537) (lf 139649654702126) (lf 44533509398537) (lf 44533509398537)) (node (lf 1026930679425286276) (lf 1130537662861443182) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 16040960235) (lf 13087637548)) (node (node (lf 1269907) (lf 1130480481410842632) (lf 1269907) (lf 1269907)) (node (lf 14027382927) (lf 17181081620) (lf 14027382927) (lf 14027382927)) (lf 1720444884563640414) (lf 1144031966183538774))) (node (node (node (lf 1335443) (lf 117653516156952) (lf 1335443) (lf 1335443)) (node (lf 26941189316623) (lf 936833944711200790) (lf 26941189316623) (lf 26941189316623)) (node (lf 2056415) (lf 1153035864956862502) (lf 2056415) (lf 2056415)) (lf 3391835)) (node (node (lf 42333143965709) (lf 954849988058906654) (lf 42333143965709) (lf 42333143965709)) (node (lf 9224227824150015983770) (lf 1130512369932877872) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1892515) (lf 86865915133976)) (node (node (lf 936845489248256140) (lf 622644) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 48933166964805) (lf 135249057988616) (lf 48933166964805) (lf 48933166964805)) (lf 1648378493627318318) (lf 139646432993332)) (node (node (lf 855771350710796430) (lf 85221278679048) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1513262256791027728) (lf 108862657576996) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 3326211) (lf 6420178585559972954128))) (node (node (node (lf 10000375941) (lf 94568469331996) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 13288128539) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 6241755165) (lf 1099008059235991640) (lf 6241755165) (lf 6241755165)) (lf 3228009)) (node (node (lf 774704907479523460) (lf 1008900880973955116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8523341871) (lf 107762542116932) (lf 8523341871) (lf 8523341871)) (lf 15638241477) (lf 1597464)) (node (node (lf 117108525670533) (lf 139646433067072) (lf 117108525670533) (lf 117108525670533)) (node (lf 48933703852041) (lf 1062924286098604040) (lf 48933703852041) (lf 48933703852041)) (lf 13724904574675183108148) (lf 954873085252239432)) (node (node (lf 1026915284114751620) (lf 738675560435449868) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 64327403610133) (lf 127555160834096) (lf 64327403610133) (lf 64327403610133)) (lf 3162391) (lf 9664102416))) (node (node (node (lf 10134560903) (lf 954848888547278876) (lf 10134560903) (lf 10134560903)) (node (lf 1466515) (lf 16510050422) (lf 1466515) (lf 1466515)) (lf 1827031) (lf 3211639)) (node (node (lf 10671480971) (lf 11677368366) (lf 10671480971) (lf 10671480971)) (node (lf 614467) (lf 140754334302278) (lf 614467) (lf 614467)) (lf 16040927463) (lf 900806791724818462)) (node (node (lf 10671546503) (lf 123158724870216) (lf 10671546503) (lf 10671546503)) (node (lf 1044949476249747592) (lf 1153049057351761932) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 17114783959) (lf 139651063988300)) (node (node (lf 3154485291) (lf 1130537656284774412) (lf 3154485291) (lf 3154485291)) (node (lf 48934106488855) (lf 17181491270) (lf 48934106488855) (lf 48934106488855)) (lf 3326245) (lf 117657408552976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 4295393304) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577741) (lf 1044920335634071572) (lf 130304007577741) (lf 130304007577741)) (node (lf 12691792317210438565960) (lf 747687704002871332) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3227975)) (node (node (lf 900799099506311300) (lf 1008893184392462366) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1564861) (lf 91269867700262) (lf 1564861) (lf 1564861)) (lf 140752589652176) (lf 89619861536784)) (node (node (lf 79724190736521) (lf 117653516058676) (lf 79724190736521) (lf 79724190736521)) (node (lf 12027736550504451858498) (lf 78074452492296) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7315742797) (lf 11677491246)) (node (node (lf 10478164998020038606860) (lf 698140414741495816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1071978771065159878) (lf 1153051256911921172) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 9445881521099734106334) (lf 15033983072))) (node (node (node (lf 872488965) (lf 14227767320) (lf 872488965) (lf 872488965)) (node (lf 97318524510375) (lf 1130537656955863062) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728667) (lf 1153051258119880742) (lf 1728667) (lf 1728667)) (lf 3375457)) (node (node (lf 86321394720907) (lf 116558836432926) (lf 86321394720907) (lf 86321394720907)) (node (lf 532541) (lf 1044931880975925296) (lf 532541) (lf 532541)) (lf 1990819) (lf 13086752792)) (node (node (lf 1543675923) (lf 1144031961552699444) (lf 1543675923) (lf 1543675923)) (node (lf 57729796874311) (lf 1153011673687425032) (lf 57729796874311) (lf 57729796874311)) (lf 140203773452463) (lf 116561319460928)) (node (node (lf 8191210140077751713934) (lf 1130533257969762312) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 123709085524113) (lf 129753378816036) (lf 123709085524113) (lf 123709085524113)) (lf 3178761) (lf 86871082516496))) (node (node (node (lf 13221666949) (lf 85766202359836) (lf 13221666949) (lf 13221666949)) (node (lf 26941189365777) (lf 16846028880) (lf 26941189365777) (lf 26941189365777)) (lf 14832803997) (lf 3244397)) (node (node (lf 9961376916589078724614) (lf 109962706092076) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 2089151) (lf 1130533261996294212) (lf 2089151) (lf 2089151)) (lf 16443547845) (lf 89620667072540)) (node (node (lf 116558232961156) (lf 1008923970718318656) (lf 116558232961156) (lf 116558232961156)) (node (lf 110514274869385) (lf 78074720927756) (lf 110514274869385) (lf 110514274869385)) (lf 2023543) (lf 13423370312)) (node (node (lf 11745419399) (lf 1130500272888872972) (lf 11745419399) (lf 11745419399)) (node (lf 134704470319301) (lf 108864805060676) (lf 134704470319301) (lf 134704470319301)) (lf 3424537) (lf 954842291477413904))) (node (node (node (lf 11208351879) (lf 8265096193911231774748) (lf 11208351879) (lf 11208351879)) (node (lf 11363716799950764785684) (lf 792723704772952100) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 1826975) (lf 3342711)) (node (node (lf 11745353871) (lf 900815588086579246) (lf 11745353871) (lf 11745353871)) (node (lf 1663171) (lf 127553751547992) (lf 1663171) (lf 1663171)) (lf 16577847527) (lf 954849988058832926)) (node (node (lf 13745439023113) (lf 14227767372) (lf 13745439023113) (lf 13745439023113)) (node (lf 1925323) (lf 114358739402766) (lf 1925323) (lf 1925323)) (lf 17248985321) (lf 1008922877850550356)) (node (node (lf 1417261) (lf 792718756098211854) (lf 1417261) (lf 1417261)) (node (lf 135804116066455) (lf 135253889826896) (lf 135804116066455) (lf 135804116066455)) (lf 3522869) (lf 85766202163224)))) (node (node (node (node (lf 1335429) (lf 109955995140120) (lf 1335429) (lf 1335429)) (node (lf 130304812884109) (lf 10403102742) (lf 130304812884109) (lf 130304812884109)) (node (lf 12765570287955020955674) (lf 882795692824231972) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3457357)) (node (node (lf 1006739467) (lf 86866519392286) (lf 1006739467) (lf 1006739467)) (node (lf 2056381) (lf 1130533259983028262) (lf 2056381) (lf 2056381)) (lf 942187) (lf 107212048007184)) (node (node (lf 114910844559503) (lf 109956263641140) (lf 114910844559503) (lf 114910844559503)) (node (lf 14430052551) (lf 91268592222216) (lf 14430052551) (lf 14430052551)) (lf 13429720636300764741676) (lf 109955995041827)) (node (node (lf 990895282651873428) (lf 747682759421771784) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1071978771065127054) (lf 10067050518) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9408965512754617893054) (lf 79169132363792))) (node (node (node (lf 1409392645) (lf 6346391615862070296604) (lf 1409392645) (lf 1409392645)) (node (lf 131403384971431) (lf 11007123492) (lf 131403384971431) (lf 131403384971431)) (node (lf 1810525) (lf 1153051260133146692) (lf 1810525) (lf 1810525)) (lf 3514795)) (node (node (lf 95117487743109) (lf 139648580960286) (lf 95117487743109) (lf 95117487743109)) (node (lf 499757) (lf 1130534360165761072) (lf 499757) (lf 499757)) (lf 7852597349) (lf 13086851096)) (node (node (lf 1220629) (lf 109956263641152) (lf 1220629) (lf 1220629)) (node (lf 57729259986953) (lf 8560081958509419560968) (lf 57729259986953) (lf 57729259986953)) (lf 7986896979) (lf 524323)) (node (node (lf 1368227) (lf 1130537656016338952) (lf 1368227) (lf 1368227)) (node (lf 14430150867) (lf 17181212708) (lf 14430150867) (lf 14430150867)) (lf 3244301) (lf 774698305845559312))) (node (node (node (lf 1543577607) (lf 85767007764508) (lf 1543577607) (lf 1543577607)) (node (lf 4362477613) (lf 15570526312) (lf 4362477613) (lf 4362477613)) (lf 6510338079) (lf 3211631)) (node (node (lf 87420906365067) (lf 11543347244) (lf 87420906365067) (lf 87420906365067)) (node (lf 1441187619047702576) (lf 1107993270875504708) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449944167) (lf 10940022812)) (node (node (lf 17044108140563) (lf 954873077803089992) (lf 17044108140563) (lf 17044108140563)) (node (lf 128107132035269) (lf 96766418878476) (lf 128107132035269) (lf 128107132035269)) (lf 1684415537855905878) (lf 117660831105100)) (node (node (lf 7046750245) (lf 936833944040112140) (lf 7046750245) (lf 7046750245)) (node (lf 990909030104334484) (lf 129755526299716) (lf 990909030104334484) (lf 990909030104334484)) (lf 3473693) (lf 109960827043856))) (node (node (node (lf 13356032135) (lf 139648446742556) (lf 13356032135) (lf 13356032135)) (node (lf 1564839) (lf 90170356072484) (lf 1564839) (lf 1564839)) (lf 53332555800657) (lf 3375485)) (node (node (lf 26939175854093) (lf 11677564974) (lf 26939175854093) (lf 26939175854093)) (node (lf 97926090784102505085681668) (lf 1071984265065775208) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 16577781927) (lf 10603749406)) (node (node (lf 1261021641035644936) (lf 15033172044) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 44535388872717) (lf 90169885884436) (lf 44535388872717) (lf 44535388872717)) (lf 140753999134952) (lf 1144030862041055299)) (node (node (lf 59926403915789) (lf 1130531059349127182) (lf 59926403915789) (lf 59926403915789)) (node (lf 1108003719927611542) (lf 16509747288) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3440961) (lf 86865713807384)))) (node (node (node (node (lf 1335431) (lf 139646432968728) (lf 1335431) (lf 1335431)) (node (lf 8707709976289488486540) (lf 792718756635082774) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 2056413) (lf 1044925280483475492) (lf 2056413) (lf 2056413)) (lf 3178841)) (node (node (lf 13624270987) (lf 900806791993557022) (lf 13624270987) (lf 13624270987)) (node (lf 1466523) (lf 140754334040102) (lf 1466523) (lf 1466523)) (lf 1876163) (lf 1144003925214478352)) (node (node (lf 114910844559497) (lf 13422362676) (lf 114910844559497) (lf 114910844559497)) (node (lf 14430036103) (lf 114358336749576) (lf 14430036103) (lf 14430036103)) (lf 15906717868) (lf 123158389325876)) (node (node (lf 10551816850382935736334) (lf 882790748243132424) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 44535388905489) (lf 1153051257046138902) (lf 44535388905489) (lf 44535388905489)) (lf 3187075) (lf 9663873040))) (node (node (node (lf 9463472261) (lf 86871887822876) (lf 9463472261) (lf 9463472261)) (node (lf 8781505959783715651750) (lf 11812429872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510321693) (lf 1044949469739286608) (lf 6510321693) (lf 6510321693)) (lf 3260771)) (node (node (lf 702640716170477700) (lf 94563100688428) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4362592303) (lf 140754334122032) (lf 4362592303) (lf 4362592303)) (lf 7315693637) (lf 117653516083224)) (node (node (lf 46732801155093) (lf 116553870311488) (lf 46732801155093) (lf 46732801155093)) (node (lf 57730333745221) (lf 8707754990291166740488) (lf 57730333745221) (lf 57730333745221)) (lf 7852679253) (lf 139646432993344)) (node (node (lf 88255274414894044026257412) (lf 140754333794312) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430134419) (lf 129753513033766) (lf 14430134419) (lf 14430134419)) (lf 3260687) (lf 783705504295010320))) (node (node (node (lf 4764852231) (lf 900805692481929244) (lf 4764852231) (lf 4764852231)) (node (lf 97318524526737) (lf 15973179502) (lf 97318524526737) (lf 97318524526737)) (lf 15101321431) (lf 3342703)) (node (node (lf 96217938927759) (lf 123156845821996) (lf 96217938927759) (lf 96217938927759)) (node (lf 175926223028272) (lf 1044943975603830854) (lf 175926223028272) (lf 175926223028272)) (lf 7986864231) (lf 1144000075715338268)) (node (node (lf 10256777027746147745798) (lf 7896161336625625464904) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1044949476249747652) (lf 129751768203276) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 17114783959) (lf 622627)) (node (node (lf 3288637449) (lf 1062934733606715404) (lf 3288637449) (lf 3288637449)) (node (lf 1098999269653250196) (lf 114362497499206) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3408159) (lf 9664299024))) (node (node (node (lf 40133852274697) (lf 783713200876404766) (lf 40133852274697) (lf 40133852274697)) (node (lf 2023575) (lf 1107975678689460260) (lf 2023575) (lf 2023575)) (lf 1585320401457315920) (lf 3473789)) (node (node (lf 44533509398543) (lf 9371900848231422787630) (lf 44533509398543) (lf 44533509398543)) (node (lf 125908377215173) (lf 1130538761970434152) (lf 125908377215173) (lf 125908377215173)) (lf 15638257865) (lf 94568939356204)) (node (node (lf 237595) (lf 123159664394326) (lf 237595) (lf 237595)) (node (lf 100344827939109294114947084) (lf 9932832788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 208914994659388) (lf 14362001475)) (node (node (lf 130304007577771) (lf 1130485979774369812) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106603593) (lf 17181769832) (lf 48934106603593) (lf 48934106603593)) (lf 3547567) (lf 94562295316504))))) (node (node (node (node (node (lf 90119) (lf 95662612267032) (lf 90119) (lf 90119)) (node (lf 130304007577765) (lf 1130511268542185492) (lf 130304007577765) (lf 130304007577765)) (node (lf 53332287332377) (lf 17181868148) (lf 53332287332377) (lf 53332287332377)) (lf 3293509)) (node (node (lf 110510650499205) (lf 900806791724957726) (lf 110510650499205) (lf 110510650499205)) (node (lf 516157) (lf 1130511269750145062) (lf 516157) (lf 516157)) (lf 123709958095056) (lf 3408255)) (node (node (lf 10035389090457605750796) (lf 109955995140148) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8412670170696942895236) (lf 1108016360619688046) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943819) (lf 107214061174830)) (node (node (lf 1269899) (lf 1130481580922486792) (lf 1269899) (lf 1269899)) (node (lf 16040730767) (lf 9002749779680795328532) (lf 16040730767) (lf 16040730767)) (lf 1720444884563509310) (lf 15033172003))) (node (node (node (lf 1597587) (lf 622616) (lf 1597587) (lf 1597587)) (node (lf 61026184060967) (lf 85222218203158) (lf 61026184060967) (lf 61026184060967)) (node (lf 1826971) (lf 1044926379995103270) (lf 1826971) (lf 1826971)) (lf 3490139)) (node (node (lf 42334217707533) (lf 1008893184392658974) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362575925) (lf 936845489918836784) (lf 4362575925) (lf 4362575925)) (lf 1925315) (lf 10939170840)) (node (node (lf 936845489248256136) (lf 14227767348) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 57729259987013) (lf 17180983304) (lf 57729259987013) (lf 57729259987013)) (lf 17114718443) (lf 5100822592)) (node (node (lf 999886538786652302) (lf 137997836812296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 15101206729) (lf 114360215797796) (lf 15101206729) (lf 15101206729)) (lf 3350935) (lf 711647910256951312))) (node (node (node (lf 11074117765) (lf 783712101364776988) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 13288824902) (lf 1450033) (lf 1450033)) (node (lf 761885) (lf 1153051262549065832) (lf 761885) (lf 761885)) (lf 3309929)) (node (node (lf 1171471) (lf 11543248940) (lf 1171471) (lf 1171471)) (node (lf 8523341855) (lf 138001863344196) (lf 8523341855) (lf 8523341855)) (lf 15638241445) (lf 139648916504600)) (node (node (lf 85771907383428) (lf 963886874261880896) (lf 85771907383428) (lf 85771907383428)) (node (lf 57729796874249) (lf 8707908112678497615880) (lf 57729796874249) (lf 57729796874249)) (lf 16443662549) (lf 963880277192015939)) (node (node (lf 125355399856260) (lf 747682759690207244) (lf 125355399856260) (lf 125355399856260)) (node (lf 64327135043605) (lf 129754184122416) (lf 64327135043605) (lf 64327135043605)) (lf 3277079) (lf 1143993478645448720))) (node (node (node (lf 11208302727) (lf 1008892084881031196) (lf 11208302727) (lf 11208302727)) (node (lf 1990835) (lf 16846340214) (lf 1990835) (lf 1990835)) (lf 17114587351) (lf 3252619)) (node (node (lf 11745222795) (lf 95662612414510) (lf 11745222795) (lf 11745222795)) (node (lf 680003) (lf 114359611883600) (lf 680003) (lf 680003)) (lf 16577798375) (lf 900806791725080606)) (node (node (lf 118208171532423) (lf 139651399532616) (lf 118208171532423) (lf 118208171532423)) (node (lf 1044949476249731208) (lf 1153051256375050252) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 17249001705) (lf 963886879429279828)) (node (node (lf 11745468587) (lf 1107970729880502284) (lf 11745468587) (lf 11745468587)) (node (lf 65426915254295) (lf 13959364688) (lf 65426915254295) (lf 65426915254295)) (lf 3326247) (lf 123154966773776)))) (node (node (node (node (lf 1106053) (lf 109955995041816) (lf 1106053) (lf 1106053)) (node (lf 103915460010125) (lf 1130537656821645332) (lf 103915460010125) (lf 103915460010125)) (node (lf 778333) (lf 1153012775078117412) (lf 778333) (lf 778333)) (lf 3260743)) (node (node (lf 109960357789828) (lf 10603626526) (lf 109960357789828) (lf 109960357789828)) (node (lf 1548467) (lf 137999850078246) (lf 1548467) (lf 1548467)) (lf 942181) (lf 734172510832263184)) (node (node (lf 97316511015053) (lf 123151745286196) (lf 97316511015053) (lf 97316511015053)) (node (lf 12027664485213765386246) (lf 81372987424776) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7315742765) (lf 13087653934)) (node (node (lf 103914386137229) (lf 10402988040) (lf 103914386137229) (lf 103914386137229)) (node (lf 999913480043151502) (lf 1153055654958497812) (lf 999913480043151502) (lf 999913480043151502)) (lf 9445881521099734106302) (lf 17046683715))) (node (node (node (lf 1409359877) (lf 14362001432) (lf 1409359877) (lf 1409359877)) (node (lf 105015240155303) (lf 1107970730551590934) (lf 105015240155303) (lf 105015240155303)) (node (lf 2056395) (lf 936856480538820676) (lf 2056395) (lf 2056395)) (lf 3408225)) (node (node (lf 95117487743115) (lf 117658348077086) (lf 95117487743115) (lf 95117487743115)) (node (lf 4094074909) (lf 1130531061630828592) (lf 4094074909) (lf 4094074909)) (lf 8929278100447367282850) (lf 109955995164696)) (node (node (lf 10134659219) (lf 15033172020) (lf 10134659219) (lf 10134659219)) (node (lf 44535120453641) (lf 6494001586253917896712) (lf 44535120453641) (lf 44535120453641)) (lf 17114718383) (lf 117653516083264)) (node (node (lf 303139) (lf 1071941932593037320) (lf 303139) (lf 303139)) (node (lf 123159329702032) (lf 130852890460196) (lf 123159329702032) (lf 123159329702032)) (lf 3211529) (lf 9371657637358869921808))) (node (node (node (lf 13221798021) (lf 900805692213329948) (lf 13221798021) (lf 13221798021)) (node (lf 4362477615) (lf 720923) (lf 4362477615) (lf 4362477615)) (lf 1826911) (lf 3309933)) (node (node (lf 9961448974183116652550) (lf 954857684640301100) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819226783) (lf 1071964473856475204) (lf 12819226783) (lf 12819226783)) (lf 16443547813) (lf 107212853215260)) (node (node (lf 954848892909928580) (lf 14362001472) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 128107132035271) (lf 6051207673089068548108) (lf 128107132035271) (lf 128107132035271)) (lf 69826975162455) (lf 1144024264971190339)) (node (node (lf 1035923583015338118) (lf 882790748511567884) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 134705007206597) (lf 114362363281476) (lf 134705007206597) (lf 134705007206597)) (lf 3375389) (lf 9664200720))) (node (node (node (lf 13355835527) (lf 116558702215196) (lf 13355835527) (lf 13355835527)) (node (lf 11363716799950764670996) (lf 882795697320525860) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 17114587295) (lf 3449251)) (node (node (lf 6420178585566483398790) (lf 109962840309806) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1728707) (lf 138004279394392) (lf 1728707) (lf 1728707)) (lf 16040911047) (lf 963857187447791646)) (node (node (lf 48929945346069) (lf 1144030862041055308) (lf 48929945346069) (lf 48929945346069)) (node (lf 1663115) (lf 135249460641806) (lf 1663115) (lf 1663115)) (lf 2105589) (lf 14227767363)) (node (node (lf 26941055082509) (lf 882790748645785614) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951430) (lf 17181573200) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3350935) (lf 900805692213133336)))) (node (node (node (node (lf 1597573) (lf 5100797976) (lf 1597573) (lf 1597573)) (node (lf 6936768500368374268044) (lf 738675561106538518) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1827037) (lf 8560172045895129923620) (lf 1827037) (lf 1827037)) (lf 3244369)) (node (node (lf 5033287691) (lf 954849988058808350) (lf 5033287691) (lf 5033287691)) (node (lf 1564843) (lf 1130534359494672422) (lf 1564843) (lf 1564843)) (lf 106994141370981130044981282) (lf 10939924496)) (node (node (lf 97316510998665) (lf 954873077803057204) (lf 97316510998665) (lf 97316510998665)) (node (lf 127008023060679) (lf 96766150443016) (lf 127008023060679) (lf 127008023060679)) (lf 15906717924) (lf 116559171977268)) (node (node (lf 990895282651873420) (lf 1130494775062216712) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1071978770662473870) (lf 135249997512726) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 17249067233) (lf 900799095143333904))) (node (node (node (lf 4630618117) (lf 711654506521411612) (lf 4630618117) (lf 4630618117)) (node (lf 131404458746023) (lf 16845668388) (lf 131404458746023) (lf 131404458746023)) (node (lf 6510321749) (lf 1062958370959065158) (lf 6510321749) (lf 6510321749)) (lf 3539297)) (node (node (lf 95118293082253) (lf 783720897457799212) (lf 95118293082253) (lf 95118293082253)) (node (lf 499741) (lf 1130537658700693552) (lf 499741) (lf 499741)) (lf 7047258181) (lf 116559171977240)) (node (node (lf 29139004465171) (lf 954873077803057216) (lf 29139004465171) (lf 29139004465171)) (node (lf 48933703852101) (lf 7674728314962298044424) (lf 48933703852101) (lf 48933703852101)) (lf 16443662547) (lf 1335360)) (node (node (lf 1400995) (lf 1107970729612066824) (lf 1400995) (lf 1400995)) (node (lf 16309199059) (lf 96768163708966) (lf 16309199059) (lf 16309199059)) (lf 3162383) (lf 7895981161854204739600))) (node (node (node (lf 4764803079) (lf 954848888547180572) (lf 4764803079) (lf 4764803079)) (node (lf 3288702993) (lf 16846225512) (lf 3288702993) (lf 3288702993)) (lf 8523604055) (lf 3244399)) (node (node (lf 9731956875) (lf 116559775957036) (lf 9731956875) (lf 9731956875)) (node (lf 1441187619047702576) (lf 1130538759554515012) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7986815079) (lf 10469531676)) (node (node (lf 47830433718291) (lf 963880277192048712) (lf 47830433718291) (lf 47830433718291)) (node (lf 114912455598217) (lf 107761535320076) (lf 114912455598217) (lf 114912455598217)) (lf 17114783987) (lf 123156241842252)) (node (node (lf 3288653833) (lf 85221547114508) (lf 3288653833) (lf 3288653833)) (node (lf 1098999269653364884) (lf 134153572876356) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3490077) (lf 9371846788543219826704))) (node (node (node (lf 7305658333200028598407) (lf 774706002426953758) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1564823) (lf 1044925283906158628) (lf 1564823) (lf 1564823)) (lf 12986944728738600517712) (lf 3391869)) (node (node (lf 44531361898509) (lf 1144009971320061998) (lf 44531361898509) (lf 44531361898509)) (node (lf 97926681079912863791333380) (lf 1130534363923857512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15503777959) (lf 13087522846)) (node (node (lf 1261056275853262868) (lf 17046683724) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 59928820162573) (lf 91269397528596) (lf 59928820162573) (lf 59928820162573)) (lf 2089211) (lf 1144030866671910996)) (node (node (lf 90673421238059478307651596) (lf 1130533258372415502) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1108007568553853078) (lf 2097240) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3473729) (lf 86866519113752)))) (node (node (node (node (lf 1597575) (lf 954873077803057176) (lf 1597575) (lf 1597575)) (node (lf 8707709974640019669132) (lf 1130500273559961622) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1810587) (lf 1153049058962374692) (lf 1810587) (lf 1810587)) (lf 3211609)) (node (node (lf 7453250302387237781643) (lf 7896107270340352737310) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2056371) (lf 882802294390292528) (lf 2056371) (lf 2056371)) (lf 1876131) (lf 1144021517400522768)) (node (node (lf 792713258540826760) (lf 116553870311476) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8486466154191170060422) (lf 9127526408) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 130307833233580) (lf 426019)) (node (node (lf 10551960965571011592206) (lf 1130511267736879112) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 53331750395921) (lf 91270471270436) (lf 53331750395921) (lf 53331750395921)) (lf 3195139) (lf 1143993478645219344))) (node (node (node (lf 10000343173) (lf 6420241642551826022428) (lf 10000343173) (lf 10000343173)) (node (lf 8781442908838841073806) (lf 16845766704) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 761941) (lf 1153049061915164752) (lf 761941) (lf 761941)) (lf 3342691)) (node (node (lf 774698310208405636) (lf 954857684640104492) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4362592287) (lf 891820488761327684) (lf 4362592287) (lf 4362592287)) (lf 7852564549) (lf 286744)) (node (node (lf 29139004465157) (lf 117653516156992) (lf 29139004465157) (lf 29139004465157)) (node (lf 48933166948361) (lf 936823495189987336) (lf 48933166948361) (lf 48933166948361)) (lf 7852679221) (lf 139651063988288)) (node (node (lf 125905692565637) (lf 698139315498287116) (lf 125905692565637) (lf 125905692565637)) (node (lf 1744981) (lf 135251071254566) (lf 1744981) (lf 1744981)) (lf 3326223) (lf 95667175669776))) (node (node (node (lf 4764917767) (lf 7822320292945868685340) (lf 4764917767) (lf 4764917767)) (node (lf 11879694508) (lf 16846274670) (lf 11879694508) (lf 11879694508)) (lf 1843423) (lf 3482023)) (node (node (lf 10671497359) (lf 9371954890327439704108) (lf 10671497359) (lf 10671497359)) (node (lf 175926223011888) (lf 1130531063107223622) (lf 175926223011888) (lf 175926223011888)) (lf 7449927751) (lf 89620801290270)) (node (node (lf 10256777031044682629126) (lf 116561655005256) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 936859236700815496) (lf 135249326424076) (lf 936859236700815496) (lf 936859236700815496)) (lf 2089207) (lf 1335372)) (node (node (lf 7046832165) (lf 1130533258238197772) (lf 7046832165) (lf 7046832165)) (node (lf 1761367) (lf 13288276038) (lf 1761367) (lf 1761367)) (lf 3490079) (lf 1143993478645645328))) (node (node (node (lf 4899086345) (lf 783713201681711134) (lf 4899086345) (lf 4899086345)) (node (lf 12013854871) (lf 140748495478820) (lf 12013854871) (lf 12013854871)) (lf 1585320401323098192) (lf 3506557)) (node (node (lf 26939175837705) (lf 117659421818926) (lf 26939175837705) (lf 26939175837705)) (node (lf 117111478853765) (lf 140754334580840) (lf 117111478853765) (lf 117111478853765)) (lf 15638241481) (lf 107213927055404)) (node (node (lf 253979) (lf 139652339056726) (lf 253979) (lf 253979)) (node (lf 14027415751) (lf 129752305074196) (lf 14027415751) (lf 14027415751)) (lf 208914457788476) (lf 14362894422)) (node (node (lf 130303739125925) (lf 10403086356) (lf 130303739125925) (lf 130303739125925)) (node (lf 48934106603545) (lf 135255768875116) (lf 48934106603545) (lf 48934106603545)) (lf 3178821) (lf 963864884028997656))))))
set_option maxRecDepth 524288 in
private def p19166 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16fa308c62b0c21185632f86148b83197c2e045eb8cde17aa2d1c6790b45188e34286228c77196c33446178cce185a2cdc6710b35125e31f84968c5318f424b46278c76125a20ac6290829188e31184148c4b189c20a45a38c4a1052006c5a30019166e2cd800c8b4b16940064cf783023422679c05d19ed32ee1998cf2996b06d465a43b78af20eda647c0611975168617485a08ca70ba432943eb85d20faa2ebc1810bad04ce0c281328a7315e429c458d8aee16322c8c5770b21164e2bb8592832306040c841938302064a0ccc1810331071e0d981c6838706cc0e141c583660712181c2e906050c7e175831e838306cc0e041a78306069a0d6c183035906960c181a498b30adc62c430585d20c12180c2e9060119ce2358c8e89e713cc3394cfd80da33f2640c2e9190134ae1da83ee9a53045c044422180ca023a0e7c067036a08c40e7421b84360a44110441b88360e4a693c1110111336e01c8cda9a4b105c11bc41b071d08d60da8cb5046a08dc69145e78bde179a691c27105493486033808e9a3f167c305422f836a073c138822e99b70b8425b8cda9a3b318c16a4d1985c6346217cc2e105f1346e26c83109a330f941894d17813610ca64ac5050a2d323e2978c8e8ce70bac03983ed063d195628186398a4a125c32a86730c7119b600480ce8cb319a432d86588c970b042e4c4531929002e26e85030aa6199433686730bde18e42e48497001605721cac6730c950e461c88423072916de33885b68caf199c32b4d1583e612f41bc8cfe9a2711ac6304d1181c202421eec3dd010516ce26185050a350f762d985ef0c260c3e171830e87b30f6420c83dc9a1f00fc0474d0d8ac60fd2685c311019e16ec3064d09889a064a683c42908460fba682c039078604b417c815d0bfe171633885c49a070ba402483048cd7184433585529a03088c2924cff8a06145267ec231191133ee25184a5005133e626f852499ef137c1884cf580ae0c422abc557095d33ce02b8cea99e30d2c2804ced8ce618e424b466b8c5619aa300cced010516be170803305f115562e885dc8aa316bc30044938aaa124c2a84cef80660fda676c5b30bde184c65d4ceb85c613841f1831299d308cc6444ce785a611bc0d44ce58a66154a671cc790c1533863088ce109f516762ce85fe99c318ac3234cdf995619021fbc2e1097e0f0417c43f587ea10841fb4cdd876a0fca66dc3c305f10c1e174830699b313841f483128b77199c2dd45c78cb6171a66bc3ab0a6d33560bf8453058e161c62681a099a7119418a83ee99a31174243464d85a2193245dc2ad056a22ea1e7c55f079d333e0d980470381333615f8455193517a609781468a431124243451d8a42126c28e41f78886029c64f851303ee19f432f85e8999714142984cc981ca00a2663c12f02d5331624c849b0a61330e23284329983026405f4cbd828632f2246c417091932fe22f8487091b106c1c6430985d21124184448b891a105c2454cbd889a06520d5c2cf0355065e0c081968c13118c24343b7876e14e22c5c58b0a6116762ce8609062132ee271831185c60c42331c65b0cc532e614982a1042d32de0da84f1095d32d62788067039d16be33985ae9967182433885ac996319ec30cc66f0c3132be29780ef071d178e0d785e3037932b615e82d685ef0b8417b430d85c60c32655c6710c1132a66548cab177607445d54cab83be07645cf4ca997422f140ea8bb6994f04ec5bc4ca580c601a41c740c58af20312651c2e1096e0ce417b453788be121a062c53708650306060810301ea2db2060cb4d01fa2d62008c0c10022031264dcc9b08f132862bb84670aca1642642c2bd1909327e15a85130afd327623d8c9b85b6326631986350bf106a60c181a882a305f423c83c50315052e0a5801302a1024e0d98041099e071a048c093001e024264bc0650121168602683028b3f00342d0859e992b11ec649c58919231a0c31645cd8cde1732647c2d10b2932362638500991706d40e7458f836a13dc0e743cf859a163a1e6c3cd079e10ca644c1b509d6073a643c2670549321615682da8b2b15dc2ca4c8385d20c224fdc2e90366013c014465389920c021f5c4c906110e06338865286ff0dfc1c083eb086527e64fd89f908653206268804f0609181e31586068bcb0f0c40f45a78b4e179204fc187013d08be117822d0549188632d862098fb0e141c182408bb731f42ed4c7f8a4609022ebc44b0bad31f6342862c98f705140a18028835711b40c180ed035519362bb846b0a5e164a2dac6030cce16d22f6c6670c9916ae2d585ec98f319cc3004c778c9a199c3014c758ba218ba639c6770c5d178e303862b0bc5163e2bb858e98e31804339864298df17ac337867a98db079c11e42df85be19fa635c1b703720a92634c1e70439319e0ea8bb298cb317416c4c638be6174633c85d08b87317416b45a98b52170a630c2ed05de10ca62fc17d088e062a62ec6770be5316e0a6819298b3111c2be4307899a0c1a2fdc5ab0bf5315e097802898ab060c0d54c53876a0f5a33bc6790ced31462f88c4f8d0a176a626c6890bbf18d42ef46838d0a1a0a625c6830d0a17c22ebc2b9032d0b7e2d485d6832b06040ca42dd85be0a1c16e4c4982fa10f4155818a88ff05fc22a82bf034111f623f840f08f9142628482a10865) (ReplayFast.packedGroup 6 0x4ca2d5c1d3184509be30d85ab04dd34d62258cf09a63132c0e34d2f876a0fc2696c0b7032134a61d5848a9a4f112466b4d1f858e161c68ccc4d034531be09c818a84db31bc1364d058c4a1a2233ec67d06f5340e224848899cb33940ba467d8c2a17521bec67d0c2a0df2678c0b7032d33962e885ca998f01346844cc380960702659c4c7038531c6225819698af0b2469182449837131c60ac04103892ec60358c5682ab0f1c0aa423980da08e25d7c4c519e12ea602585b8974b134402781c69747012c3094b918faa0c543f24b6980920c0a5a8c12f02992d3e26283551a0528ce02785b8869713141a545b18c2e16c244fc4c105ed20861aa85008e8f13a4280422f80ea08ba373c6af045e12640e346af840607021a5c34b06091a1601680f30cdf014c67986219966020a309c4cf038d183620b83f28c0b131c0e245e7876a330a2e3c421090d16ee1e182f8841f083c0e0431387ca0cac18945b9898e071a2cfc4d10389089625b8224825b08140e24035825a025401a859e8b6b0194044459f85c6347c239459b8082070229ac043011913d60338088893711941f7449580860d64046447589ee03846454239847219c2239c05f1a310f4629983f70aa618ec302400380062da2069c4790b4618ba068c4f51915025e13383b6800f034c00380d080b7109c218838e8007000c5d4400980ce1a12001c00300ba2e9c185805b00ce0024190849b05e20d742758c8b044611cc13d827914662ecc1e88ceb012e183c310840d0782167a239c0030616016c5d380670d0a34ea04bc47308ea01742708ceb07c6183430785bb0cae18ec06980cf0aa6124c04b84950a6a0b1c2d1868719f2162224dc49b00122e8c1ac8baa8937000c02e8009064213641888cab0c82002419084d909f612d469a8bb0874b0c2c1c8412b8942145a001cba90006166c5d24003974a2e9c2da80fd00b60024190834d00060e9430b8645174612dc27d84d704f62eca001c34d09ee019c64582c905d603f412381b508e22e8c5da80030a5e1662001c4b704460c8424d8baf048200f426a81eb09f600a43218641025631e42db85c50bfa2dd466d8b9100b2033c00182f9080e16e22dac05b00ce2e9c2da8d3b0c6a34ba2dcc3fb02b916d65d080090b6a016c0338635174e002424dc321174a0d3424d8ba28b37166c00445b5974a166e1a98baa844b17f4066cc7109f5016e5b48b9f174e016c69d80cd00120c842cd835917422e8c5d4805d191e089430685bb019e000c3058c7907ee167e2b88bb08b37166c0ec8baa8b37016c5d040ab897a025401b81f3015616d417b40cd8012033402d8ca883970dcc651419b8456328a02dc05b0ae62ed2066c3531749016e5b48b9f0396306c5d380090642016c0048321174a0f446478bb50c1e18ec2b4856f176633945d8405b80ca18d46978ba505c6323c305860d0b76016c0d88b51012a03340cd816b198e04ac6828b7489c70a440cb44bf896613ea0e5c00900d20c845d381cb0c6a34bc5d5849b96a20c1e0ab83750457180c30b83a2839700241a68ba282bf11c42cc40098012019c048808f007a197c69b4157806e349a004c00916d1055625f82f880132e7c33780091a522e9402e84e3191e184c2f3839109ca18ac24d81cb044614c4006c46b0abe0b342b9859080132da46548b9f1a6219bc006809101e2055408b8ba502ae0164647860d0c1e16ec2e3822b019a002404a8b4f02bd08ae3378ba7191e183c31d860b18360b8c02c8d31175605645a8859f182a00fc5d1830717622ed42b48ce51765055e41083e5175105566988b90801b19bc6988ba700d234b4048808f01e200ac021803d007e34cc5c880590456055444f86e702ae003404a8b5082ab01645d58b9f02aa05645a88ba303621d1c04a859a845701643578b9f16a22ebc2cf8095045616e406746e580861b9269dc0fd1741306e26d84e31835316e034808e8cdf2e9c62d866e9a73019c0464c17836a00a413281328dcb1314182459b8b36349a006c0cd0dca16ec0064c15806e13646938ce30625167626c859c96c308cc65a466f8cde01a432d8c17182a0ce460e4b4f969e0f945b0459f80b606c45ba8b51172204b401a80950b3d34de342812487a32e945d483e517210c1e1e883069a6b15bc5da4d2980d2196a62dcd2900d2316c5d34d299a52196c262862b072129ce5388a73086534a66948ba69a6711b40d3459b8b3617fa698c0650442004c3334d2f96d203dc5a84c1786860cdc60b4d2d89de0c7a694cbab06862ea2693c3751945342626483049a0b00d42cf4cdb825e199a66cc42108520e3a62dcba906562e92056c0ad005130662318c549827165c245441b8a6e117c20d4685872219e6119867189e2322a337c66f18320c8c60a466f866e0cac609466988da0b4c62a466782d60b2c2368c548cbf13dc18f465b89d20c7a11bc53708be08da31fc16f1a09054621e81508c7b060462d41f7856a07da284c57b0a1118d601e8d288c67018c693462b89ca14020dec2e319b1062e0be818a833b05fc0ce41a382fe068a0d7c1af037906360be818c85e70b8417942f585c20bd217dc2e105f506860bf81a0833f05fc0cf41cb8362072a189c2e3062517f619e8cda8bc317f42f045d98bfa1762312c6350c4917be31a86328b4b17bc2d245bf8bde)) (q (ReplayFast.packedGroup 6 0xf444d1898307b613a40d782eb147a0a840c28299083e10b40c38d69036627ec5d4899d13120f544d2837507860a7411e89af044e23c214ec4c3053a10b428284af0ae215ac29c44df87b60f4451e8185083e10b40c380ff03ae35a44e38a8b13f62ea454283d514062a341ba83c302521f621edc6b9147a26a40eb8a9087a31ae452a87b5147a06bc150829309861ffc10b88d113060f6c4df89a1135e137c0c3818513f6267401b89a507a226dc2b389ba87a3140419083e307a215c44d943db935e061c0c289fb05420a6427584e909ce0f6c4ca823d0096089c4c489b713422674213841f085a26941f783d507860f8c47c48d191a21ed42188427133213a41cb499991a21ed40d784c3133226fe1a7850091a306bc4688321098604ac28048d1830e061414982a10ffe085c4fd87b5148200cc4df860b18f215c45d488d114c126fe52e8385148e137c67a49998862109c1cb48d182aa33bc50447ff8a3a06ba3dac1af0a0a1ed43ff88cf8986146245fc031005a27123ffc6b914a91ede04a8d0a8f6b06bc28282930542085c37fc4cb0a2d1ae651e81e3131d03fe08280ff13a9193e2188427071917a602685e88c93141465b45e383aa29b22d3c185083e10b40c38a9f0a1228141ea83c302de1ae435b80288a1306140c08146894307840e38a6c87b706140c38cfa85f710c421384e509d20e32178c4a10a3d06be0d78a3c84d30bc419085090bc60bda0f8c10306ea1ed20d7ca5905260a8410e86ff035e263c0f88043148207cc4ee41f19306010c020803f03e227140ef89d904d215b44f44269937e27144e7841f085a278c1ed8268835f270c0d786ff05f6169c324864f03c60e1c4f9464f83c6193c564804f0ca3077453b464f81fe0ca405546498706078c56e45a785f603fc0f9807905260a8410e85a702521ed22d3c37703c62ba217dc1dd05f514260c08841083e10b40a083d5119d0bee17d80791ad20a4c150821d19650bee0f982930542087465982fa81570de405542fb85260a8410e8427085a09e413d8a1714fa29d41f983e702e21ffa0d7c293054208740d781dd03c6142417d8a7b19662bd2284c9c51966276217dc41f08621bfc213842d0a120a8414c8999047a06bc0ee81e305f609040158293043a03fc2d3864906f229e2324c1f301c21ed22d3c5a7159212f468a83790652181e327860705ed169e0f9827904f632cc213830b085a0fe45378a1714fa0de41f488d085f7005400b829d085a013c2d38a76835f0a8414c8999047a107c2138431085a142437f8015002e0a740d782fb05e22ac40ef89a90b4f13ac262827b095e15c429c42fb835e260c0f982930542087414c8999048229742818223133a34541bc8649070203843da8cf9158506be15082991332090407086ff008207c402182930542087414c8999047a29740c08427085a06bc4e7827b04f22b545108ac507e60f9c42188d1014a1eda0d7c2a10532266437f804103e2107c218803f0a0608f4111802b05260874213842d035e271468a83790c921ed41c081030a4a2e9c26f8c7d14e506be20f842d03be06bc1bc89d9137e15c44f183d704d30f1c13488be835f12f4281818110821454324864f0ca20e0430385a70a4a0bec0d784dd028209ec5084ac385420a644c189a1020631f44d14ab19562013c0218992956326740208a6e94f32afc1c28ac29333266453c8ab1132635a40f18c8b09d629da558ca79133235a40ee81df191613ac4d44aa788aa354a53cca791385044e0c38183022529e637f8293054208744cc81f1008629e44ee8a6e94f3010c0ef81d111aa0de45648c89150926660c3818513f61bfc0208293054208744cc898303ae271c64584eb03c627624ccc1f3133227761bc88d4933326740eb8a85191613ac0f18ac88dff0a4c150821d1ade0a4c150821d0dfe07c40c281871ae107c64cc81f113b926660f781f314f11bfe14982a1043a2ac44e58a6d03ea06140c386ff06ee0de45538a9f05d200a40da849f15020c141ab81d3133135c63828701005135be0c28187038a06cc24e80289adb0afc16c46ff830a061c37e86ff00512b0e561837706e6273a561c9d506f22b0a6b5cd6706b235a66b481d103ba26526b4ca6b03ae264a6b3cd6703be07645354d6794ee07445484113822603ba6b2c1df13b107c60f889c4833f05640cf40a9815206326b1c4690ac605a41f945078af6141c219409d889a027404c8433052a065a6b0c43d18dd357e0b1816700513576229817d087a168a6adc2cb08d205a40d44d59859605940d24d57887a32c463a847a9aab10a421183f29aa7068c6a8c5db08f1353e3418c4f058e352c0d18523018e0e5a6a6c3b508ca0c5466983f119ab15340a98cd499630acc051818c9137114c22a889a8b0310fc2a1858119620f2e1d983ff07950a5e2af82cd08d61642121c2d1194108fe1218297047d35062ae8672989717ec20a424d9896161a0f2c1e5049a07da33dcd410cf5352e163845b0b1135261b7809e9a8f132c0e24d458896335a63fc0c718fd350e23085970911327e2218c9e9a8318641e54d3586de34d269fc2c10b0d34ee15885430af902d605a8d3a9a7b079c12e80e10a5e0b441204d3b815e00a269bc5971a5134d606b809e98470b5c62e857e84db0ac4136857c8c370ae469a43b98772) (ReplayFast.packedGroup 6 0x15407880f30176276202ac02b022609e4109829d15da03bc03a8add07ca0ccc53b803102e201541ee40ef8056044c13c8213053a29dc0188aed02e20154213842d04f62bec1f980ef02ba16b404183210666197c56e415d87ce05c402a8cab0b6e171465d8add05f6088c11882690cda0572077c02b02260a740c080f101de09a407989d90023083400842a1822a03ba14ec1e114690616103851c817706040c380ba8227061408989a884d327cc0f089ea842728a40f08a16835f00ac4c74185830a2a440e98a76830b076c0f08a6a822726540ea8992820713ac0d740ef830e060c11880ee8177083405d40518996084c0e2403586ba0232015c431084e00ac01a810300c6019c0348065143228740ec8050820700d40158185030600b401e808f04d2040c50a816b04fa044a081c10304f2285c50e81df145109a6109836080a328a41348396806b06c4015818503062854032816b04fa09e451a803500a106c60208550806b109c2168113006a0fba089c427085a0d4c1f7403589861d1a015c02b007e010c4ff8a41083e10b41ea8a51078605bc416402b805600d428b8185030e044a01ac185030e129c2548028805701a40158633006a016a028ca3903aa2952015c035053a06c4028803502a6109c216808f011200ac08682a102060d4c1f8850909ce000c0e885a715510a862188185084e061c0da83da8363014401a829d011e16cc0da81b0853b10c42138ca48207359c08141b186b235ac081caad0bc62a02028c0350862109c2658551038a084c652802c806b00d408c811d005a02140338d3119720a7426182f10a0100d60818153084e107c216809101120c841ad835100a2018c03383f10a120f542738581099615440e28213006a2b245068add05422bb201ac1b109b607644f689cb15522a8c01a8a048b0310b420f83d5084e054c1f885810b1e16c41508a7503aa2bb22d8cadd03aa29c22c7ca6f03aa2b222c0ca0d03aa28022a8c2071a8d139e216841f07aa109c0a983f1151a2a245428a0305430f941e1816f10550a4e15082930302061c05e8011008e086226fc32906211306118806d0cf21302264c45b03451306218842705f60e32197c447056e15fa183cc5105b10bee03a858e85eb17cc16a429d947a29540ec8a3884d3007400f84e5053907c627884de835f130c280419b8aba0fba089c49d093e00a2081c4c900860d5c182402d820628f401681b3036a359a016c02d03360104089832f1479066e0c38185005212740d782a10526066c0e382168337129c24e851a82272954081c02b005a06bc21882a1084e0a64261835b0a02139427584e9047a044c1cb402b835e00ac081819b09ce2ba20cdc02d035e066c0f7c4cb039301040e3419b8206066c51e4103805a0bec0da85b303de1304081832d06722afa081c4c103de0bec01584f11916088c51e81f10206148c01681b50b6607241348abf05ea136402e87b684d3061c0c282fb036a09a40148a3d005608e40f8810306ea049434a4269947a07bc0d782fb005a06d42d9802b09ce07c4081830704d1130651e81ef05f600b40da8185030e0bac0148041065f077c51a426980820cba0f7c1af05f600b40da85b30056139c11c8a3d03e20a840c28293030e2b241ba803700b60bac0148041007e085c53b8a0d03de130413488c9066e2bb20f8c02b035e07c427389d883e328f417d802b047200b40da8431030a109c0c381f100820f6e01482eb071d07c60ef89c48057154401682fb036a28f40c2818700562ba432782eb005201040cdc1df174d00ae01682fb036a10c40c28427030e00ac020819a805728f401682fb0aa200ac0da85b305420a4c14c82170c9e163c12085b1065e03840f8432f9592077c537419b80520bac1c6402b83da0d842c081b50b660f6c015833913b207bc53b402b836a16cc1ed8185030e0cbc32d82eb005200ac2d8810303de0dd40cd8a768b6335944e24551886200b417d82a1084e0a642758c8b048215441c6458193aa07bc5d343db87b6273a2a8c3531a210f4609e858085f700b451e81af07a215443278d6709860bec1a985008aa316c42a886508cb710c4213841f085a27440f78a728ca30e2c52345b3830a061c1748043005116c651e82a105260f4410b81af0862109c6b385b30725154618583d1147a193c6b381af0a0a0a4c15083d1042e233a1edc1ef14dd0f46525802d147a270c0c381850366010401489fb1482107c21683751472076452a8ba907aa29444ff83c30ea50d860208d6e865f0c2c327402d835e28f435c83d107b600b42618c950c9d0bd656789ef04722a1207fc279145500b64ec89a915d22b7407f85b100ae0cbc01681850302061c0ee8a77036627ec1b08ac910ba1d04014804b141a245409c81410106154417a45b1830a061c1ba8ac913f619421edc6b914aa06bc1ed84e78986325226fc1b505390f6e0c3818505d60f6c0da802900560c2c1e88a3d0542109c14c842d09be09e42c7827b04820fcc32d847509ce03fc2d88ae7144a2bac1f381710f3516c619085b1158a2b543da8a208b6316c44eb83750fb916c619087d913ce28bc1ba805502e20e8c2d880828fb30c843ee837513821ed61f38b9089cf109c21683f31306268c4ce898d158626944db837507ce1f6a26fc3db09ee2eba1edc4df132a))) (q (q (ReplayFast.packedGroup 6 0x9263d88249116e095c3de47b184b61ec23d2c2ad0b8623e2128c7a504b609423d2c7a5049e1e9a128c25110f9288633b8c9e943b115415f8a1988f6176c0d14a1788aa0afc6a947b1849e09543d847d3880e1f4a124c25104921eca3ffc683189e079c12e82c90ffd27a622685508a8f151c4f441f1859607c2501c0df0cd11ed615b85d10cee06bc3da80a11405285617e83d2935f11340cb49a98372009400e816b05091336266854a8f0f0a5c4c0892f142a26bc11189a912a21e1c3c588b305820a9c16d85f10be61a0c33b84271a9613744ba84430afe15f4288850d0a7e18e24d7c9af12a110c622682b9017210c250ac0f113522f2c310c1ab04c10b16162862090db04e44364a1183762e82506c4650981282618e8076935f1ae4160892f120222cc15389ae940b0ab42bf45598ab20eec1f749e3889a179a1e5c13d079523764f188dc8c9f193c2c84113859a11ac08985270b29280e285821a8bd70abc09c85eb0b21044e23584af022614ac2ca4a018aca33724f0c2c113c127fe4fd858893d7313c34187fe84db150c21f813d04d922fe15588be82ef317c62c813502ed21b609e886c85bf27ac16f858093f70adc2db49f9937e1642468c4990a61169616688d089d313a425741778a76314a09fc1770ba504de09b813f0b491616291854d0b0927ce15f82da876f151c1db49938272264a4f7c1a107ce161a4f6c46519b927ae15784410282062a3ffc2c70ffd17ae2e9826b8bd609aa009c013003602224f4c549095d184e02386128a5b0bbc17483d28a5303ec58b40bf8a5214b200cc019001e02fa4f3c45b058e068201ec03d1a71132616384c893c7144c4ba494d880625324c4c465131108fe29180c7047d27862db858893bb07ac6a449d99a960b1c22d8d1893af132c28c49d582ca058401449d196422c540ea8b128eb70aa416d41778b9a05da3abc7570eb600a24e7c54d07f126be4d789cb85820b6a4e3cc5d18b12716215841d07a9270e2e782c5189e18824e0c46f18c126fe63182d893770ebc5f749b3888226ca4d4c25b12a116ae4d48c110b562cd24d4c9a903b6078460549b788820aac4d9c13b031526be628862093532ca40ea8b2e89e313c429849a5856e0572075c0eb1a65268e15b8c5e934314bc122482b858e116c4158d4a933b06a40358c54933300f40444995862a11941c6498393062cca4c9c2b719ca317a4c6c44306ee15fa4c4ccd907e1260e59681d5169123e6156857c91a315942ca48cf88ca130a464c31506bd22fe68e815c913f0aac0ae45b78b6e1a2a42ec315072120ae62681a09043174412c82f48fff352c63f84c88fb70b7c0d743618a5e0d82310c45b0c411f66031808c8f6f347462f40eb81d633223dac4470afd1d1e16181a281d3111c15b87470315038e07480e28e8f0b7c62c474198ee1452372cc5103451ae612989008d2b01c46454673886a3182071c0e3005119b63c4878d095d0d8616885e303ce03b41b08283048916a62d485f88cbf2d6c0ea8b528cb72fa45d381d5177119460ca8651032d181602386048ca3011405f464f98c60b720fbc25903ed03060608b55178603dc5b546218196068a2f2cc5105a9178e23782d30b2914b629684ae8b8b094c64244a1889a12822ddc55f0ce516de2fd82d88b67316409a853b07b10a2e15f81a283ef0ab464f81f70d020a2c2fd82da8b63096c16e412d808e04b2284c509038a01041b345a788ca0e4a26fc31507e9040e1a4810280ab0cfc02a409d83020272117c4f7045d0c06266830087a3135425f405780ae137a0cfc2b107a103d622c819e815703d4055459f88b6347a2c8c2af18dd0c4e262882080bf017c189447580ea11d22c7c0390b7502a615980a8884f116c21341af856e06ba01dc03b113d160621f8d3a8ab713a45d74557867e33ba0aac03902a9154615c8cf0841f011c10741bd80be06f21b0c46d06c11426027859e89cf0d6437244c380ea197a260c2c7189e1a0c22d8427034215340a983f28153111405444a1832a065c04c8c7a886305140cc442d88b619d43408c4f0d0617ec0d18d4b04523212213c2c70b0d0f6e23082cd0b210576222815c86c30b3c07681ac869f114c23c42f188a210f423c42a182d234ca134c45902b20682109c40108f9083606381a283e311b406f8c54838711e46488586835f111c0c641878b2e11842ae858c82bb02940c641138ab6155a081c4b7019a33ba07fc4cb04220712077c3530dc9030e5208a51064a291a02ac1730bc900ae639857e8023296400881af005601540f181dd14ee132c028802d001e071a05dc321190101560158aad03c229b42658051005a003c250402b80560144016800f0986071a028c04700a100ae089802b0ae629fa015c1dd0ae62aea008ca5900aa044c0088185146a074c51c40118862109c05d8103038615ac0ae80c303862b8c015810300222bc421880bb083e109c21689f90642044c07788bf030e05c407f41c38cf2007c0f8418780a6278458380f30c4233aa077c4c301dd030e2138523020602ec21880c302bb0d3c1c940c381760572008c181030e0834008811b06be0124061415d8862109c2918396802306040084113805615cc4dd405594b2061402a40ef840e070a02ac055035d02ee260806d054101560158113053a03bc007806d04d2) (ReplayFast.packedGroup 6 0x1844323829f1542081c25f8acc853f02ec0f1899f01262ac427d428389b202ec1418aa103c607644cf8a87012609ec5588ad709f61904655830d07c62b1a141c4f900020c2c141899f03b62a1c11c8a5c8507010403181110069055602e8d1a822b0a5420e80130296045c0cb41038002293203fc03713ad015e321864118f232ac18840018af2018403f8057159600044d58a5315f2155c2ff8cab19762bf42b48afe80af13640008a530176015c4cf81db03c62a1c55084f1040e2b4456683d10c8232ac65d847315ae0a0c51140578af2015c030c4cf174627142a5405794a6000426c84b70176015c26582070ace05540f18103156d015e529800109b20b8c05d805700c226d40f18ab680c30f0408189bd0ad200144dc405794a6136400080611606015c4d6406194a610ac20e83d300fe0004185836300c2045405d829e80c3294c215841d07a601fc1858363017613c403089b5053f0f044af406189b202ec0308a6f1609018626c81028003024c03f8a5714a610ac20e83d3008202ec26c8ab100022b4c0308473145a09e42da8a99023a076455b40618176182c63c858f141e159c00984cb0ae2330a000c98b000201842b4829f157a076454e429f8176136452984730c1631e4215841d07a60474009876880c3262c215841d07a6010452980bb053e0eb450d806103b2287c08e801313fa16742fe43ad808201942da83a9011d0a7e5118a870b6a076408e8aa08003262c529842b083a0f4c14f800107820f145118acf140d00064c5829f084a0c2c529842b07de10741e9804100fe02ec50983e312ba15d40008a23075a16d2000c3e30176103430f861d18f232ac1fb800119d51036212830b08560fbc05d840d0fb1284e5188a9b0b6a076408e8ab8881b15dc0328a3107c610340af8574853f0a6c14f81530509262e52984d9085610741e9807f0176019c13d898b08e6183c31d8a1307822b5c2998aac94270f94212830b08560fbc3ecc04101761f624c5c4250616294c215841d07a609ec1f78067008201fc05d82791462288c1f183c10fb325742ba8089075b15dc1d685988b5f2ac426c8ce080270104009814c85f302ec27d4155936a262c0668154822b04544da4005896e14cc27d864318f216bc17c82f3000a26b2278c57b0aee08cc27846ff8af61bfa3b4cb0915b22b2450945678096071a1cbc20714b50d6e08e8090822b076c54c40578aae17fc655805680ff01fc263857b0af206cc27e84af002e16e203fc35b00fe0a8c3b48115098e18ac14d8c8d09d608f41ad8a3f14fe075c51d435b898e2afc2b384c7061610bc212835b183618ac2b887d9072d1da6212830b098e18ac56d457185460a5457345678ae21da44dc856713791da64da899f098e0c2c05d857b0af2109420e842b036615341e989a707de0f041f1895d0ed213f42574abf8af6145a05dcabf017629244c8833314a52afe05d80410b722e945718abf15bd2b9e08c811d04392b8e05d8ba5008216e4571832714ad2b8e55f8aca95b710bc1cb40bb95b602ec5214add9526075c5574adb95b60cf41a0832115ba01a44d34add95ba01044d34add811e264256dca5709d306cc26384e895ab00cc0e547978af615e41758796800b14340028cec959f012c5a84ac9864e05522d7c4b7068216ba274c57b0af20bac2744ac5808e08140878cc093af0de417b42078af6081c4eb4ac38ac20fba55fcabf064e0cc45634abf95b60cf45604abb89760f041b982f2956312dc25a8ad2955b0f8c270855286230c8c1b984bd0622000417b4aa98f7209543e74aa393a207840ed8b9e953f0afc22a8c9c82a3054462c4a8d8276268c63a8a8c952301946874605840a1812303c379006e181c68a47b7855a1eda546c3fb05e109361608457049a28e2545c11d01191f5622483d280ff01fc040807b0fa901fe3ce807f10451f763ee85130f712a2654487d507361f72544c3a1073e256a202c82d106210144114a858892314a2aac9a30aaa0682540c3a70a6d19ee2c085430cf529fe0368c88807b045c01e49dd855e3582073c0e713b929f622d8d4e8c7f0b8431f481594fa24dc203881494fb102c202881894e70aac5394a7b8ac60fba216c2bd085929e62298c9308f129de59c833916850ace159818c94eb0ab4666402b805611e2539c9bf031929c6229845508a222c23d9c2bf04d11e6664f87b28e8f032c3a34393884a10bc1c943f188ca0fc218fc073063d1e5e27b84ae8a531e643cb40f98a5203e4586810516d929be1e88cdf00ad15fe2bf867705820bd2536c453193929ae64c82dc94c30de45ac42198366086252ec425085e0e32525c07d02f11f4e1a08c2e8f2f1f4c3cb4a478556063210cc1b7043128f621c8437127928e615689ca8f33102c202879891271fd42058892946b101c4aa47958f2a101c3e64a2f962e2f140ed8bb6945702a42ec8681193d28a622982c1055a326a0e1c453038522de1568d6c89e7132c60a40f98a5203e407e8b1c81a301b4068429388d6178c16984f30351034623580d1059a1652016c293005903de45b80f716b203cc58e40f781ee03ec5854a2580d2010404648b796da2d340808b0c8a532dac2948bc290fb11546a881a08dcb0afc37247d980821f623d8c7b110fa07540f08b3090fb2cac0ed8c0c8f6330745a181d3184d)) (q (ReplayFast.packedGroup 6 0x5243a6812d05e60ea414f82f70ec50be617582ef08f61144229875503361d9217bc4470d36269405285d50ba21854317837b082611ea151c0a50cf904b6151812d05d212042418a4314823182179c14905470ba45e7414982921d32103c5d30c320f220a8c2c105b105260a8829f0312009c00b80e902920ba43b187710d8a081c653429f894e128c24e84ab0cd909d61bb8bd482a308940a8862f04621d8a112c44f05de0bac13a83ef08a6089213ac4510efd0546223847902a208ae3bf84010d8905460a8822a84630adc2e88677131a06ba115c2ef19a608962ae879082a30e6417481510ee20894113c5d10cee16cc4d14151844e0adc2e8867702a1089e1cc82258d0e0bb41778cd30b0a2652103c37506e607220f9c5d10cee268c1e38c5881d30ba4177844903e60f5429d813501d107ce17482ef0fa907263ed832e82af0f041e180e8825b0ba45ed411982ae0ce4066411589ae0cf4112410584ea348a081c119133104060338d0e80ff12f403f403980722fc45f3832d17bd02ee05d8b9307ce2f8a05dc3e507c62e5a030c06116f20f045c04061878a0f0c5eb403980722fa41988bdc80730d0c1958be0806b1414468851680270adc632832e800b0d346404001974a040c1cc81c9006a0bec03a81f30366072401a8797096200142748001020602ec0098acb155e00cc1b982f7020a08aa009c1b3039200d43cb84b1000a000408180bb14862b5463c864303c609ec0098ab8806b00040e484e9006a2b740ed8a3a806b00140e484e90002040c05d8035159600cc25e837305ee180c30b83a3039213a4000810301f604044fa8ac513b500d6000803503b62a1a01ac103000a00041b981db00c200e2002c1c909d2000401a8af3000a076c54a4005806a072408a8b0100ea19e40024115800a00d408181c9022a2a5417d8523073200da08ac035039213a457981db000100d610380048027135c27d4005800a0724274800103662abc55981db09961e5c5414005839213a400081e30dfe2bca000c103073200040d98005098e13a456086ff15c20dcc52e857b0af213943b184ae800b00045248005002600d452d82eb0af615e40d984cb040e1e5c25784ef022900d60d98035159a132c1038797025a2a8201ac0bb09aa040c25b84fb0c8631e40ab81b314b6014426582070f2e0eb2009c00505d6040c05d857b054615e414d841d085606cc5798acb00a2132c10389db0f2e12bc5578375152613bc57b823d044e23b418b8aef11e6201c1ff806107a623c2002c005006a295c0098a4283e719e401bc2310725004e009803703661e5c2678a62806f06cc0098797099e10ac20e83d302060dcc4b683c114a5004e081837305d602ec2bd8579083a10ac0d98013022a13bc25784cf03e600dc54c41f389b6076455b8aab038b071455d4115952e076455a401394be040c1b984b3002628ea01cca99083a10ac01bc3d306222a3a009c4db036615e42bd82eb09de12bc26781030176004c0668ca2802702ec01c8037019a02ec17983bf022a0f044f28a0f022e004a08ac115141500d60028103017626ac4d8899f06e600d44c281f3097e191430b829f132e07641fb899a853f01d433c82391336261c07e83a283e726ac26d84d7132e09ec4dc403586e612cc0ab860318f217b432184fb0922136c28a899703e601d433c899a800b040c05d80351356267c26a800513360a7c4c281c502ad0a7e081852307322b141c94005820600d44cf837305c226ac26a85230a1602ec151829b048e0a7c47a823d04f601844dc89b5000a150c492412d83b22a1a01aca43017600d426a812d02060dcc2598041072a33fc0f681c0838b31e4096c643097d00d602081030a0602ec56584bd06e60be45578381038a04b40f6803513b50e062678af902062b2c1b9841d08560e0457742f9959610742158aef05f2133c57c838187a60c461e0896c85f302ec081839912b6091c291829b03661e5c2848a9318da089c47a41038206000417c8adf0ae62b9217cc4e914ae040e0818a4d000229241c18a5e8207293418881c9072e13540818503096602ec17c86430c8231e41c08a3f081a0f444cf807f07ee2612206cd0105f50f4663c8103096602ec0ed8a8700fe0fdc4e440618af2018217cc10309660be21cbc1030966000405d839715822a941e8864318f201fc4e983f7840a333a1cbc283147d0c4652681c9062201040348351011d0c4618881e3133d0c4652681030966142c05d860703c6261430989b505c2135405d89a7078200144dc81d904f6265a14fc223044e0bec4cb41c980022922081c00102061bfc5704103836613a40818af30996081c3cb8aaf1526075c0e489aa82070e5c081428386a20474512410385460a6c0818a3f03b228ea081cc7d05f500d63a0807e8003040c2bd857903660c4400084c7053d0006141800106e60dd401a8af300a2276a01ac3f706220a0c000837500690fde141800106e60dd405d820715e6277c0968ac5099e27dc2d781548003000418580bb06ba256a01ac001061610bc212838f00020c2c11c83ad008e0fdc54181e3006a265a1fbc04700020c2c0ed81d9133600d6031810d00690eb64e681d913910a0e14183118616000452e428385062b2c26381b30af215ec14fc4e5095e005c0e342838176136414189f102aa) (ReplayFast.packedGroup 6 0x6cc5d08015003a074c0448b16827f04fc4d14307860e0682267c2bf04a617943a344bd8b2e11842ae84bd1a86122c20c84ce8aaf0564200887c8aa3037c6994547873e10e454f452d8896350a28fc4c10be106760658153033914564c4839102a6148c4154509944218ba278c40108f111b623684e998aa26741c344e588a210320b1c3bd02c60fca26bc40105e1121622f83f507e60e0c20c848485670ab461140a38556028c41082b281d3079c11d8c6901d2085a267c38307dd033e0678524898f174433b817687a70f5c2f483d282170e7403e8a390b52042a25fc3b519a512f6233858c895f0b04255c2a7088e27e2253c3a70915128e16081c2894314ac29382f6842307fc10882a4893b3364669444f89b212dc19384fa802f0264022801687b731541468196879b157c1ed40c5818a0f342a540fb97da2dbc07d8b24881b10dc23c43e988ba34aa1e8c1bd07d219aa00bc01717610e4e00b8546871b005c4ea4113802e044a075c01701d502fe00b80be81c7005c0714387802e12821afc0171abd0d6e00b8c7a816b005c05a4303802e305a17bc017095d00a600b802885db010c1a68304805710ec229802a84ab10fc33d422780860c0a112c8c10a26249201bc22504aa28fc01b822703c20d6c4c84037844a00dc0008a3b03aa28da174c111192d08961128a56806f0ba401b84f1147d00de1748037147d0bae51085f2806f297401b82fa85d3089412a8a56853f127c28b425583be089e0008a36844b15cc5344065807e0194045419b876a0f4a0b5c5c518a20b12056c017016602b20abc25511a903a600b84cb0c91030e51780c31642075c5dd40c383c6076458a403984aa0b72011c2c1003f09643ad4017818603a436c81570726066c253802309460b0422983d100720bac00f801705d210ec156808906be0e6464e825b0d35055e29d8181093a12ac2a5844d0046066c21d88f90cea19fc34185ef02ae113c113840c82af066c253815700720bac00f801705d211ec1cc822502d60bda112c29f0449066e25380e90d5a1b3c20380230e5a1cfc1c984530e2614ec158843b0afa19d433f8c4f0bde066c23d4225870e1e420cdc19b05d60bb41cc82250719129e253873a844b11942368224894f12f401c80230d3e10ec12d8a6b094d12f6160843b055a12ce1d1834e896310ec51444a783360bac176847908fa113c1cc838c89471b2c203877689370374167849183ce09741204481854e0b62215c24704810896356873f0dc610ac39841f3942e33341148a78829311a4096403980721e3401181f30b32052201cc03903e7030c3a6819b05d607cc1d4848c83e7008c23881f30aa2129c24e851f0b320892219c2ab02a110be05b8216862f114c18b43d182ae0f42215c2c704d110964c181d303c230aa195c32b1769103622984510f090fde25e86068187030c3c643e5887e0ecc09e867a87a31d1420386b0878f05340cc43c38bca1eca1cbc0c713b104b606e812c85df0dd41b98b5c844b0894600422b979e29845f5419b8a46066c25384a30a6206ac061878d05d60bb41e3845307861a242ef85ef05de10e423c847b07320e5c070822b08ca0e3a177c0c30f1a114c17582ef0dd20b1c0d0815307e21d5413486b4878f066c3c843c39a961bda1cbc69b073e1d8a1c9c44d0a59066e06180230f1905ae044835e8047066c3628023072610d43bf8451080211e40f9862f089a19dc3b885810e45008e0118296804f1ecc6288d6c80471bdc0cd8023004e055c0b586b102b21d220b5c573072d009e22a85bb08d6009c00f819b02d615dc1e18c4f0c5a08ac1e342f785ee1ac21e3ca270ce611e21e1c45508fe06841618706872f0bac17483a906b90bde20087488047008c17b873a80470e6401142f78dee1b1434d845508760e5c50e877f1a820bda1e0c43b055a2a7a0a4c2e902922f6a011c46b05d6007c1768023195e0e321cbc401072e1eca1d6c2550eb50e8e64c82d88727060c1c943978bb611da1c9c57713810e1e2bb8d128703150c5c0437b80c22df2194c32916410de615885c30b010cae59381d317810c9631786770b010c5e1cf847a853f34fc2a6829e8623114c69f42f9870e122a17bc6f701961c3a112c7630a261c12067c65d0b7e033a0abc22505ee0cc40ab832109461274174850117a50bde174815705d62f320abc225064a0cf4175815717c10bce2cc8bf6844b127419084a30a020ba45e8822505d62f7a14fc2eb05de126a0cdc4670335089e17582ef14f50336066807e83e703a436c412d859e3152061c0e90186112c36c40c38a6e0e9c3a6803985d60ba409681f3018600e20f9c2eb14920c9c0ab8a56807307cc11382eb02ae00e2113c2ed05de1204241843283e704b40a4c2eb17ca0c945fb412d825a0bac174814881d303a417582e902ae07cc5e68bd306622f420f9c0e902ae07cc1928225864e2fc20f9c0e905d6055c5f0833d17bd055e19084a3093a14020a4cbcd06562f42074c1f3029203a43b682df0e39052607482f30292089411381570ee1089e5f3848317ed0896179822502ae294c528845f18c108963b880e981d207cc14f419b85d60bbc0cd41f383e60bcc112862f0ba219dc0d78379065d08960a48447044a11ea0f9c149088e07cc23d844f05f107ce17982e90c5e07cc113875285e7)))) (q (q (q (ReplayFast.packedGroup 6 0x160178bfb009e01741ab8bed000a2f8c5fa833109b201c45d98093180a12d427d86411956017c5cb827900c50176038805c800b013c03880051765013e0278b2480e300bc0ef8bfa80db077c5d9406383b22efa027c02f03c62fea017c06d179200bc5f180ef164a013c031402f80da2f240178bed06aa139c6408b2500c707745d9405d99022eca017c06316de01740368bc9098a2e0c07e8071005e18aa03cc5ed0cc100be185832106b22c945fa802f03ae05cc5df80830b5a32ac1878279017501c60318399074901b603684e7164901b65fa8063170600bc0b9806d00a72dbc2628053169e0d54315855b16be300c5f183330d09014e5b7807917da03ec1a280530ab62f8a029c053010616b46558c8f0cde2efc6748c0280db2e0c5fa8173005e018c5b7805300f201b45cb807300e22f8c5df833303a203ec30041d1898a2d3c1aa862b16be1a14601406d97062fd40b9802f00c6054c5fa806d176601dc079c1d3177d01de5b7805300f213ac03a831317c602ec07d833307b901b6007807917ea2dbc3028b5f01e60d2c03b83f5017613ac3cd83130241018e0e8800f00da2efc03185b91765013e027834a83a307445198bb283a3018c5df81d119fa2f2427c81dd0a6a2c9227cccfd17920d640ee8b24892b08e460141d181c229fa031c1d1179213e40318111092913e60e98b2480af015c22744f597ea13e41908bd90bca2f8c1ae811d0bd62efc26c84f5007e2e0c2fe85ff195611cc13c8b968bd713640ea8bb3008206c42da8bff172e11cc3058c7900fe2d7c102859a8bcb0c841a88bed0bca2efc26d81d5176606c40498bff038a30122f2c069096e2d8460184d5023218d45af413384f209c409945c38582114c4ff45bf818e054c4c4442f81fa28e20c5c2ab0be217cc62785d108fe05bc0c5432d884616fa108c001042108f615380268433019c4cc416388d2058a0cdc44903350556196815482ef0adc0bb41c980021b9a00fc2bf003d06e62f88480827f0e8c23c4021847a1c040d982470372086410d82b90e6e028436a808d027e0af4010413f811a04fc38540a5814a072211ec737047a1c02184c2d10549008600a801d004a008453985c3087a1d5a11ec25b0d2e06dc0d98247072e08f415586d4847b091c18486f3048e06cc0db83971a7a08f40d982470db635b43da85f2872f0ae4217423d848e0b240da81b7047a08ec29183968b9713241148d4a8b87111453945bf88520e241f7459d858229b224ec3150939152e1cf875e895b032c2b84497851a06dc0d981b9043e045c142429f855611140c54285836a06cc2b985da837312a414f41838a8214fc24b413f8daa10f439081b5002a00940d9813f0272193c0a38b7503a22dda09fc13f029e1b5415581830372170c1da82ab002a009416c83cd028e1a8c36385f10a76314c20b84c0837315ec0a986a3057e17920c1c13f036a060c2af82cd1351060e39086d5027e170c15584ad05560b6209fc7210daa0aac16585bf030612b409f854d03721b1c16089fb062106e625789dd0f02174431784d6827f06d40dc828502a610cc36387810272100409f44ad887a17cc2fc85d10cee17bc4ee81af0d76114423d898d0d65060e16587210daa06d40dc855f03060a1415d8153095a17cc2e8859c895b10f415581b305b20b7414482470f6a172c36081390bd607740ba43e187c2188a0a7c6d5029e12b438b82570d4e312454685d10e3218bc20684550b7e1b7a256c2df087a095c35b8c490b1a174415f862f0dd6135c2df8766829f127c256854b004a00540a7808d0daa06d40d9871b0ed6150c0a08b8717122e3c0ea8573171516a629d85a88c27091c16d42f985f219a2308c3ab0835181e2b18cd28c07153466944bf8aba12fa2f4c1b5036632a42b98bca8bcb1154183426d8b5e0a2413645d7887623e21e6c9c705b1060e0c183cc8bab0aac4df89b6847f132411f8d4a8b5304d45424309836a06dc16783088b3b1b544ee86c0881b101c206456d88761e921e6c57705a631aa12bc3cd04ae1ada1e6c59d079a1c5a1c0c3810e01146600a8025028d0c1638083050703144c3af430981ba08ea182c4a9093e0c141848519178d0c26254849f036a074428c8bbc860b06cc254849f0a322eb212bc6a702821a82046c08d060a1a4c69386a90e22127c00a8025095a152c0a682570e510c16184808d06090c2624f8015004a12b40a383090a9616a43908381027a0f3609c86d087032e042a185d506f7165c1e64309811a11246a18d270d221a3434784af0d390c162258cd70d2d095e09e8380817b112c540408d893e005404683091502023424f80150609023612b80f1002a008405e844b1502023212bc37b0bae095a1bdc5e50b2e03c40da8015003a00940d9814706f611241ec8a810ada022c2ed437b804a00540a3849f095a152c2d4837b0e52175438b437b8b3a0dea2d4c5a90d6d1796252849f0bca129c28045e581e2005400e8089036a06cc2ed408d894a127c0da8015003a06cc04685010bb72a8c4e88bbb03a62eaa2eac6d1095e1dca2e1c2bf05821be22dfc1b503720b2c0b48563050916ce16085af8b0a16022d4c6a705be1a822cec13b027a1b322c6c2af13f1161634085fb090115ee2338a008ae31b9416e425781e21c0412b857101e2098a2b8c1b5176e) (ReplayFast.packedGroup 6 0x1cac542872e8203279c0d082bf0e7903fe225848681f7157466940f384a622fa071c0e30e7103be64f870281c7129c07180ef0efa2a0420c860681df2a04225843508be0e9c290817f05ce0b9422c86230b9e19d447c80ef0b2e1dd436e83c5134503be172817f150210d417384590b46177434382bf13dd03ae540844b0dad038e07182e30efa0c545ef40e7862a1452071c45902fe0b9c172837b0d920b1c07184150c4a17843448d4b0a460e9c106841a81c710d454040cd88d234ba05fc07b02f502ee13d82330b29014e02981ac8063313c34185ca801300c42268181062a002205ac03108ca11340c083b507de334c004c31d006e179c1b6836f001102b617282e70b45027e203858104aa19fc20885ef0819007603384e3013d005600a801c8157118c03081a8812734740c6408d88720c5a041c021028e053405889ae80ff0ae40cb407783ce0912017c02f00ee1fbc0a0881e80ef04e409e885e805f213c407813b122d0026004802e80eb002423640178012005a038c009094101b600484e880cf0024056406380120e4a030c0090719017e004811280bb00240754057801202fa029c00901c5013e0048386808300241af403d80120d6a014c0090169009600482f6804300a4004c02503da008400485e8804b0024182401d85de2d5a00ac22b05de09d2004c04f007a044408e8009093e005400e85190ade00941768d2519b20f5c641402587b2053c39b401d809e00942bb8057003a014c12f401d803a013a01ec285001100966a28598803b125c12f4009809e06d40d9801d00c2002200ec04f094a127c0da81b3023a0ea4280805c801312a424f8517036a06cc004806309ce0092004c009007a010402781b50366044400e802580da2ed200ec4a5093e0054012850106a6051c6928cd9170a0f5412b4009809e12a4252849f003a0094031811d0222045c033805f0a020d4c1ac851b0ad61274333838118822d9c61a8c3b17fe00245ce405f80be019a036cbfd03aa2f0202fc4a9093e146c02f406783662ed2031c1b3036a0caa030c1170655017e03081d5187e2d9402f8c4680c306d46168c2516c6017e0fa83770df901762128983181e076c60f4057836a06dc16889a080a7060415c8c6a80a31154267404f809e02343c4404f8e6e091c02783c10c421bca027c54b0d2d011e0a989ce808306d40d98285065500f60db81b30572087a01dc43b056500be1c9802e8067158c66e4031876a119418d8ac2805f11341ad8c5280330a0413f82a480130dd4191803b19c606f2002c00517b200245fd8019067a2fd200cc02f17fe00c400c8b24806300245fd81e303c22f240c28bb2803300640048bfb000a00c45d981df09ea2f22018c02f17fe00c45df8a6514ce010427980ff03fe0412018c00917f6076c0ea81d9164a2ecc0d88bc8805f00245fd800517b200bc5e481e303b2077c5928bbf176600c45af80ab07ee12545b7403181263014033801900122fec0028bd914ca299c1078235180613540188be306a2014a018c03102062fb2018c00917f61354002805717b100be00c800500122fec0178bbf03b600c2017c019000a00245fd802f17660784018c4f5164900be0028bd900122fec25b8a65005e19e460184d50392011c0668b5e805f2994533800f0d5e07040fc8104803300145ec800917f612dc5328031164a078c0ed81e117922efc5d9802f00662fb40c28bff09f6190c63c807f16be011c102811b00320722019c04f17c600245fd81e3179200bc0028bd9006612dc08c844f16be190c01e8c7903962ffa027c00917f6078c5e4802f03c22ecc0ed8bbf000a2f6425b8a6514ce08bc107811916bd00f60048bfb03c201445d9402f801200bc5fd403197ea00c45df800917f6013c5d981011706077c5e48b61180600f45f184d9000a2f642fe85ff195611cc6798b9705d22dba027c03d00622efc002804117ea024c110810101760f6403083f512b900f601e8bc9009e00c46908bbe809f00245fd804100d900f60188bbf09860f7c27b88cf00ce06d40028bd900122fec25b803d039e0bec5b780e717ea013c5c18279172e016431f404f807e2a44014813107e500c60048bfb000a2f6426d8031176607645e48093036230145ff804f17c60a0c029cbed038a2fd2027c00517b200c45d9800917f607645e481b117fe013c5af807f0bfe32ac0208221172e136c2398bf4809f00c45d9800917f607645e4800517b2013c08b8be30bd62fd2027c00917f6289408b81d9179100c600481d517f500262b98c08800b00c4592800509ce2fea002c031164a01741ab8053000a013c5d981df1792017c0048bbe80bf013c6334005809e2ecc0188b2503be2f24002804d0c65014e0188b2501de0d3402e8bfa8063001402f8bfb00622ea45d9403181e6017c5fd8bf5006209e45cb817103ba2f2467e807700a5013e027800480bf2e940f08bb280bb00140278bb303c207545928101177d013e2688566805f13640278be2800b00145d28bb2800b00bc5fd800503c22c92027c4db09aa2efc60180750cf100165fa804f1766017c5f1802f17f6136402e84b919c200bc5fd84d9008600145e48473172e08842da835702222fb40aa8b6e80bf010c1a68c5a80bb010c0028bc9005e2fec190833106862f8c5f680691515013e2688043038d)) (q (ReplayFast.packedGroup 6 0x1f940c1825b02f9060e16082bf116105f64b982ad05b617c4341844305661e943bd897f115e14342888d4b084e137429985530c7603e209bc1ab01d501062f681128017010400541138082189a085c04119d903e6020862881d7253c3f2802301d625cc0fb88d881db0ae402240eb81d61f944b980f311fd03ae3f2837b10e2112c15c819701422a044b988ff12fe258c129810a802b005411540c182761552055c171173101d622385908047008c4be4051857201d2011c7e50156253c01187e503ee25ca011c94f0182008c02880ed059e0ab421d80eb11b225fc0f381130c9503ae1b088d880a30ab43f2843b00a223fc4bf82530b39014616988ff11b20af415c892b0b5e0142060c82f004606ac47f87e510e2253c21d82bd04a603ac49540798ba224ac4ee887080a301d44bc402392fa01442dd87e500a2088c53888af129e25fc417877b0046236403c892b048e02b2011c04108760afc12c802305661e942f884bb0a1e1a0c1888d4b0a66137431c407983da1f9409b8399073e05f42068079018e03f407c80c1147217c46278683043208fa03cc2bf087613242cf85dd189e177c33b85f10d12175c50284811a9614cc25d8cff00f215120bec62d0c6e313c2fd842f099104de12d83c080a31f94457894f055a014447f40e9855a096c2a340ab873e25ca04ccc69042e03a41338210808b112c6388195008a0b2c0558099183104c61278a3882271674291842a81a7165c32640c584963212056c04108b60b1c15382db0be21a0c2c4858709ba15b401d853f0a82195204ac041055e0b6c2f985d1088e1e9415981af1346140c04a81370305017619685e6808303143c780ad0ede010408986c28083010415b80ad035a0104355805d136604ec09840ad815a034c0b4857a81a706b40d380410d8606b421e817d05ce0b9406984010ef906c62e7862d0cea06bc4c6847a834f11443be40ad815a1bd20c6c4c500e102b602082b7008206b421e845505ca0b9c0be86250cfe0cbc02081ad087a115417282e702fa10542ec818d015a18bc23d83770e4e01040be82e505ce06b421e8455082a05162fd8d6c818b06b42298041087a0b9c1728d5d0c5e05f406980c5028a1aac02e84d7036a1cba0a2c1ad00820b9c1728d5d0be610ca062c2e705ca06b40208d5d0be610cc0d68453008210f417382e51aba18bc23d839902fa034c2ee86870dc2352c06284c913ce109c291872f018e054c2a6809a8263174c30c8130822706b40208407022504061da8a0c81e70af407940ef857202dc0cc4041808206b2066c18f028a03bc00b804f00de0332071c5851409010602086d6813735542d3405d8e56101c3554009816a002466a83f08083017404d80410d86101c3b7404181c61b0c205840102021df423780410aba0ed40aac15507dd04063a780410f05038e21d82e705ca038c37d873d0e4a05fc22a82bf0c4606e2071c0e308760b9c17281a702fe115431180ad0be2177408086ab0d7a11fc1f3855f0009069e35284010ddd040620088b70e5d038e2ae80b48137017404d877d08021b0a062c2e705ca05fc68282c70201026e229843b00ba0b9c17286c30816101c05e87431ab61bb40bf82c70c4618b4229843b05ce0b9423d83990136168c343809d8b0e16242a6852301c5026e17183151489010623483b5089a060404e8c53032a0f540c98549051a0a5417f80c50352026c020409d88d20ed40a1814501de0274020802106320332077c469076a11340c081a718aa0f6c020829b1a2d017607781b100b906ce15c8d2c836310ec22982e705ca06c2098c2e105ce10dc1e4405d81de06cc02e81310ef1070632c8552826301746ad86f108b61ccc0988758837b153405a41b5876a358a0a7c5650b4a0e241fc40ef8f1e1ce402e80ef0f1606d40a786f481df1d8402e878b036a0e7c23e862f0c6e19dc2fd85c50dea1c341b080ee836b11540da41b7857206420dac17f05ca0b9c21d80d2803b0364165844d034a31540b0842300ce00740c240d981b235620d9c1ad08a20b9c172843b0363293c06940bf8c62173405f41ad80ba1e2a0c2c03d19ed05ee2cc878682cf319464f405d80ba1ce20aac66907160a4a0a7ca030d31051e33b85d1134616a462c411b88ba3372080c10102070f9c21340bd8ac602d202ec76100ba14b405e874b0dae053c34c8d3700bb01743c786f508b604c202ec11b08c6051c22480bd0a420e641d5869902061d2c36b81ab0e1a0794381843105721b0c65e81950806017404181670ef9046e2318147017a14840aa874b02361b0a0a3c0bd028e1d2a0aac3ab0d31051e0aa80bd028e112c361811b19ae1a6208dc0f105c20b8c03e8b1f17a2046c5ef41558ede02f43a584090d85053e1ce8102828f1b5c36181130edd04c60bf82e705ca110c62588b68237010c034808a81d70aac68e8590817b02f437a81f1074e03aa089c2e105ce110409d8207136d03ae34c80eb02261ce416087610233096c45f41138916165c3c7410385c20b9444f8445054504060bf82e705ca10542f081a0817b02f425340e3862a341c4ca40bd81c6165c080845b08b21e0c05e86dd062a1cf415f81030baa1dd2081c7830ac60fa2080c0e30b2e03ac0bf82e705ca111c15b86230b46173c2f886750bba268c4d9857d026a14ec08081591ada) (ReplayFast.packedGroup 6 0x4c2066c1a103ae03320ecc45508f618dc2fd819883af10ec07ec45501fa11ea0d0cd5b110203346ad81a080770af401d41a18ff2093c0d08c991909068623e840b080e228c25f88ac819b23a421d8d5b11320b0c22a847b0c5a313c0d081530af6115423d862f0cee033448841d3875221720e3c8390b2222120e2c1a7193e144c209837c8383205c0d387fc837b037c15041b78496200201dc24b0a2600ea0ccc24f05b9065609d890a80b7016c2b0849c832324dc0748906831b15a41fa41638ad20fca0aec4070fc1050e291885c80b70c5402d831508ca21740ae8cd90285057e23385a481a308e4068415d862a34920aac46507220e3c683836d09da162a0a7c82d10260b7c3f9412b893204aa0a6c40712bd050e2838530825f0874265821681930ed406440bf827a101c05f847681970d2419e8b36813f0d74021836480e70ed41f7807319b901fe43784070fe5010627083d0805f094c656401b910a225c07487f4802f00bc1da80170c0e11c404f4017805e0ed4238801701f6166200bc47108ca00bc0208017025e006a020c57b0b31006e238807f15120ed423281530b32157c6a083ef087601040b1845508f618b462781a108fe006a020c43b02a611c41d78a890b4a0e2c5b680410196115423d862d0c5e313c2e881a108fe0a1c473815d108d010621d888f107a224c020864f0ff104be1da85990aba055204fca8913750236046809f064e0ca204fcbe106822c6a046cbcd17a60cd458c408b8ff2101c456402f802e11c401783150116052c23283df0ac6156404680050642057c5fb8be509c20c34305860f18f218ec04f8aac81ef2524203881a813f123c299858f180e13345ed408d8b322e12045c02f062a159423285a50a56149c6a08559004a01c426f808b037e098434a8ca88117137c18a82790b6a05342ed402f802e11c40a58a89075e2dec0178be708e2102c20240838aee079c1844065862a2654464818d06c9006e16187bc802f006c032801b013e005c041407f88e201fa041c4710a5201fe1d78a8917cd005e00d801700cb15ec2ae8467076a0fbc039844d08620ae403281430105019615c819480ab115450c401780361574233847100fe027c00b83af15120194039808d01722da40458b7b17ce2c7402a8bce811b006c03f809f002e06da032c2b907de06441de8cd900d6023200bc46708e204bc032801700e602341d780f70716169200bc55d08ce0fbc0de8017075e336204fc55d038901fe00d855d08ce0fd40e083f3063a0ef403f404b88ce053a020c2531101006e02081d300361f443ef87d7055a0e6c04f83b50f3e102c23e86370bf635b46b187ae8037074c020843b038e006c02581010012058e3d4840b0f250406156806f858212ca025c43b0582114c294802b855a04fa00dc01b038e074c02082b9055a158c1508d6302d234340b18529083201bc258802b011a091c28581010436012c0cc41c788a6074c020843b0f921f2c1cd847b0c5e19dc0e381d700121e9a0ebc04108a610ec3e581d30f920e6c23d862f0cee006c0e341d3817a01040e581d30f3e101c3f141d3838a01040e587950582114c156854d03a316dc2c341cf85820ab416c41cb88e20bca0e3c7cd0b021f0a0e2c0c919a501fe046807e8383106430641bd883201fa04fc79f0fc61f1c09e879f0fc6027c3e341af858212020a6c5b9174a0d8a080c419077a0f1a012c4fd09fe0092029c2cf00a503a609e809e819b16044a440ad877614e2046c0b1035d010605e80cd0082023422a843b01d202b407ec6370bf622da074c0e9105102b6206847b073e25ba046c455128a0e7c21c847b0c5e19dc2b180b5122616044a54041819a0104004c3b50011010606680ad03da032423282c708aa010426085f10c5a1204046840d123d032615c8419077a01fc0ca80b90299010621d816b01920e7c020881081930f7c21d80c8815b0334056843b01fa177c34481bd084d03f626480c701fa0e641d0839f01ce24d207ec45508f6040431640ad819a28f40e3862d189e1a0c4f384270a9a054c23883f505e60c5440a4041858e010407e856d015a150c3a840418992167c2ee85df0cee1a242eb8a050b02352c29985410a0633fc3a884dd0081032622a864b08f62874316862f019219dc005c683084e313c23f85d7140a14cc25d800a835b24f42c08908819b07246ad88b5035a0ed41608453019a0704444843b055a12042f8813f0d06102c1888603113907061608439062e18dc2fd8481111d033616084530fee0e7c21c80cc835b072c0e08889038207140e7888b04460c5c3168683062218bc33b839f0c960f7c26e8a050bae143429e81ac839f071418b86370bf6094451c41c1838a0b0422982a7090217e409f85ef080e07020e5c1c50582114c3fb839f019b0ab406641c99ab622620e3c453011a11e449e8407102d071621b84391149070604688a4819b096c64e401b8572113403f80cd0329003e00d800f029906e6417840712f1024e1558092836b094c25641af817200820bcc07b02f106b60e08524834f10ec284847a832f07e410182a482fb270c4d24023804620ba09bc25b0227116c15f8443055a0acc3d282db0a2214342f886831a7e352c07cc4dd0a66149432b811281d7151433180f881a715e46434023929e04dc01180eb01a6))) (q (q (ReplayFast.packedGroup 6 0xe6404d894480ab01540a4805a80ab026402d800700aa02f46a0886a817b0274053cd4111550276155843d08aa0afc0c5813e80ab0154003886880ab026402d800708e2160c2cc82c1087a163402a851d044a300202ac2c1087a16342c1825d00aa22240c5834e8133001c4a1405580aa0b042c6820f1111015616481e710aa22544f585cf0b222422005c3ed0ae9001e02d81ab0016001c3fc4047810a049a005c007001601ac04c400b800e002c04e8055008e002a04ec05b0736081c41140479a7a016a005c455000e10e4023801700d611ec31b85fb001620743cf801f1005002e00b83df0015011e0038833000e011c04e86370bf60b1c40083ad1035027e40080a90fe5027600380470c5a1ffc02d4099802e015622a843908f618bc33b80cc808f115421c805b08f60e641cd882301c2039a005c2c708aa11ec2e48055038218b43178c4f0cee002c4f340338a2621e2003c0071a82016a003c0070066011c1cf87ac808f00cc0038017008e21ec05387ae808f001c00b843908a611ec3178677029900ce003843900660e641cf87e915120b1c6a6815d01f900ce22a8007002e10e423d862f0cee00cc64f88e08067001c023843908aa11ec3178677193e10e422a847b002e18b462789e702a6115421c8465118200cc05f88d6808f10e422a847b0c5a11c40038047002e14743ee8bea808f011c1d7408b857202dc12e8c690a2e0ae40f380b7025d00260f38396800f0024003805b0132158c6a080b50386022a04cc62f0cee0024003805b193e21e403281f480131154003843900b6002423c847b0732158c07080b5093a02f2004c009057e1154003805b0c5a18dc62785fb03461204063807f075a230203fc2c903020ae40f380b704ba0264248400980b600246a0895280cb0ae40f380b704ba10c41cb8d3118d1002622a80070872016c2c1800908f2102c03240098ac611543168c4f0ffe279c0a9800909be06441cd81a7118d001e02d800700fe226404f8d41038610e423c847b08160e6445a809d11460b0407b41a1993e20d203fc43908aa06bc15f81a108f211ec205818b0732350403f41a18c6e17ec0d081fe835f115421c81af08f2102c6a08064835f216431785d10152231a003c05b038a06bc6a080e1113203c421c822307be11c41648563000a12442cc852316e2001c2de863b09260d3c160864b08160e640eb88a2835f016c6a081c7038a18dc2fd862f116a08440d78836838f18bc0e28439038d071602d8d4108aa09740f38439042e11e423d8399038901fe03f887480cb019449d41c588160b242b182190316071210cc93b01c2127210bc439041d08462e884390b2210cc44841c78ba2071a0c5c2ab031635b2107c62d0c5e18dc3ff85fb041e0afc24081a110a5083e2e8885b0b22244a103c52f03a507fe15f848110a107d644780e91159074e07081d2811710e40458478838b21d422a8439058e27ac316847908f6102c1cc807e83630adc21c81b081ef03dc2e7407f90c603f46a6807e814f029c21c81c48393327c43d41c388a622d20a6cc9f10f1042e47289dd1095011e18a8046819b327c40040bd88e21014205814c808f1a0c627846514fa279c2138429008d027e31785d1013b21e4054883c80d70e7c3ce405b83fe01ac02d82071ab602740fa843b013e25dc05e840b080e22740048954817b0f7c1a78a79038618bc26e8677096223e450284bb0a66140c2a98665072a042c67f824b0e1102766ad806b00b6081c04f81ff019a0e6418a843b03ea02f4229809d0d121a2c2f785fb081a12040e480091111072645b88a4817b22ac0e48407017a25ba103c0cd073201ac02d81f51ab60094103420d881628d2103c43b1152035c103840b12b5081e22a802a83ff01ac02d8d5b01ae07d421d88690b1a24920fac05b104d02ee16880ba831710f40c541e58302278a025c4290095078e1fd84e483bf0ffc1f241d9802e008a0dec2b7098d050e15583cc81f70afc18340d7857a0afc43f405b819a01ac02d80fb08720e6c1cc88230286228c47782ad01ae259c04d81f30462101c431800912bd035e1cd8563087206f44af857b016a054c43180d710f906f62d7891c81f7016c06681bd1511016e066806b073203ec012805a8393285c2df887c80b707241cc805b018e075c22a81a3189e177c2f88689013a066448241d7916a114c04e82ad0b6d03ee1cf839903ae157407d80df0939075e1cf839900b6037c00b87bf0f7204c43f480c508a603dc2f841c9857a0b0415f888282870af415f888082630af416087c081f7005c3df803b0f7103de341809c81af10e4156818b1ad9027e15e82c111ed026e34385dd084e352c4f384c90a9a148c0a980c7013501ae4a180cd00d60e6c49d406b819a0e646ad802508e216645fb8065913203dc6a68952804b119418a85590aba03ec26f8d07093a0ef44ca806500d6149c012809f0042035c04440fd954e29e40638142819b356c06680fd0262075c21d88830582114c15683a308f5002e02c800a826323a407ec43b01fa04c407e80cd1ab6076445a41a1855635b207ec0cd1ab603f421e8439147a22544a2800910a903f60d08d5b019a226c23d81c901fa18bc33b85d1122227742c08859001225220d0c0cd12a503f60668d5b103610ec07e87fb0263114c23d86370bf6) (ReplayFast.packedGroup 6 0x80c0fc8ba5054a034c132827306ce01fc03881bf0042028c06d8a090131028e5a28c4303b630a204ec5bb04bd026e5f58bf906722f5204bc2fb01a20e42008c5770a16147410581fd00220b341528273052e11ac12e824712a224bc01c82dd0be6174404d81630af6032404b886d053e21ca042c087010a008204cc099012b026c1568094813722cc11e897c81070ab40414099929a24e204bc8671282035c2ea896a812b2234013892881270b5c65682c11205022e22280928107110c61140478752011a03fc1e91a6901e60db881a80e3157c02f40318582173c2e8803105e901b614881eb0ca1019e2f88d6c80c330c461e833f168101763f688190282203202dc57702be159402e403990620dec01c4053857201b2028c5970aba12140c3403f8b2e090a01cc8330072209c40d88310d7e00fc3ce81f710020ae402287f9009f05ac09b403f855a0b0430d8c65019900e64198827103620c43f982c1007204643ce4039807207c43fc40398fe628ac400881b007220bc40982c10d7e27ec2138d4b0a9e00fc40488b70be2313c01889e70992056c04a403f8ffe17c445b40398fe6053c015c1470bba158c4f3815302350026028805300560024003806100b610ec01c862f0c6e19dc2fd81ad007e11bc0968199009d016e00e805b0c5e18dc33b85fb128600fe01f843b140900fe033850b05ba091c01f80a70fb900fe23781810572020c6348265007d019e4928481057a23d2030c02312420074074896880b710ec01c4053801221a421d8007001225cc01c862f0ba2164449240518876001c0048973007218b462788a90f66250a015c009005625da027c8f103be238a015c43b0012001c4b980090802114c4a182c1005500ee15382d4803f1934472401d81b2007406a804f030a00f414780b300ce01841dc401b8a860f2a004c439000e006c00485f30bf219dc2f780390115002600f85bb003e00ec004801b000e01445018439007218bc33b8249190a026201dc007003e002400d8439007600e4316862f189e19dc3d9814c807700ec2dd88fe8077031446c401b803e10e4003803b003617e42f7803900a3280c011401b803e002400d803b06c2066402888fb04da239201fc0b901620184029403b8036002400f8439000e00ec228840108f218b431b8c4f0bf61ecc01f85bb110217143d6403f8872114420084790c5a313c3d986370bf634f40cc88808077008c69e80a30be217cc2fc86770bde22bc235843902fe115423d8479073606e4166855f12c628142eb844d0b2a0dc429d8623012e0ec450a807080731144278401b8036002400f8439000e00fc01d8451080211e4316862f0c6e313c33b85fb0f6606842af85e30a5e00e40628844807700ec2dd8848807f006c004801f000e016c26b862f0c6e17442fd80a9033216ec45c4039993e20fa00dc01f0012006c21c8451080211e431786370bf618b462787b30ba200e41b081990215006e003801f0012008c69e80790be6028a004c007003603c4011807f0036002407881d9007e014404d8910807f03c40ec8451080210e41cf803f08ed01fe21c8451080211e43178677193e231a032c13300cd006e00d801f000e0024032843908a2100423c862f0cee280c3cc406594061f92004c09d003e16ec004401b8872038c05f80e708a2100423c862d189e1f3c03f8065018e037407a801a81cf001c3f2890d00ca03a44a340e3800e038c3e78a03003d038e004894e817f10e404e8451080211e401fc62f0ba200fa04ec007129d002621c8899001223a201fc91113ba216201cc83d0b22223a00fc01f0072001c0714039800e007c04e80bf01ce10e40758451080211e4316862f0c6e313c33b85fb0f6600fc01c87ba807f03dc0e480dd007e091c16e40f783e221ec062888281d7039c3f288db125a03ac0f8818281d70bac24040e792fe10e4228840108f218b462787b301ce1fa403f80dd1169039e4bf843908a2100423c862d189e1ecc31b85fb01ce1f1c098848081cf039c24082bd13d209b447e40e783e22242071c0f1073e008c05e8212817f0274003843912fe114420084790c5e174449989dd10e902f631b85fb0b6100ee01d88428147066447f409d803e0ab400f809d0872001c0788023080201ba04ec01f000e027421c84010201027616084390fca027449580e30b66144c4bc89e911b1027643884af1255026e0ef894880a30b2c028401f800e007c01184010395026664f88b88117327c46c401f83e2254c0038439129e007c44c405b90e228ac46c403f859631540d2841701b200740b080670c7a047c01f819280ab036c0428122808f036c023401f858e155a00bc54f01d500261618556800f002400388268013016c6a084710b32002400b8099000e098c0ab8bca8013016c6a08007003e026402d800912ee01542b18149011602d421d845313c204fc29181d30419022e16082bf1155002602d801f03ce02dc15c825d043a022c282800900020604164810518d9015615482a71179007e04d8055000e02743d080171082016c00f81ab1075007e22a801f0be217e42b18c4f0bde11fc206815313da219204ec00700aa026c02d809d0356028a053c25911a9028e21e80170f5621dc05182c1014d026e02a8017000e016c3e588c310aa10f465885d10356225422a8d571a82)) (q (ReplayFast.packedGroup 6 0x249c409803f88b20564060401f80ca001c2cb893300d201cc495845912220afc428871f077e204c0ac8269105617742ef86770d120cbc62c8d3f002f140c29984bb002d001e00387c500d22144488809900ca007c495891100d2214401f8933005601c4493403f9222001c3e2801f12560afc032803f00a20674472401f800e1f14488801f1266026c162806e8137244400387c500d20264428401f88b2001c3e2891100d2214400f80998bba174444f8924803f001c3e28747003d001e69480648007001c0014039800e00e204bc0070f0d025600389608127001c4be408b800e20c2042c00712e901e6003887280db001c4b2406980f224cc163881300d224ac1348085122101a6003892f08ba01a43e280791266112c4888cd102d623941648563010a13244f380c702a60fcc68680c90706098c0368240810b01a43e28081989e17c42d84079800e0dec4974073800e24bc22e88511222165c4998071124e11241da84c1014501c642882bf0baa204a037c71f04b6044c492406b83562394079892480d3001c6a2892e80c32c9c0558bf68023001c4c0400d801a00440348061067630ca034c3470fa5017e003805e80cf001c35c4065800e24ba02fc17b0fcd017600388b280b3001c4804055800e25ea020c00712a100f600387e6801311642674007800e00240208073007a20040fb8826808301cc004879d03b2002421d845100be02f423d403d80121e72018cccf1986064a014c05d032a003e09c813d10ad001e004881b001e16ec003400f8012204c0498009001e20244138455054e002405782bf02fe02c4127808b05b60acc2f8837107c203ea003c0091066002440d800f000e0024057802910222094153803100cd00a60048813001202bc014800f054e024c01e80cd006219d201ec2a7001e1ffc0334031813a01ba014c009106600a400780a70012206c4138093001200c42268041013620b2018c093001e115400480f1087201c4054804110020a9c05b80ef00fe016404f80ad105a0e6c04e803d104617c430980548053003c004809700d61fcc049881b104e0aac018845511ca02fc3f580b905e1003e00487f90356002440d8a03008200a4007809308e2166400480af054e114440482bd00f22f2c64d80bb0129003e01489e9001d00a600487f900d2002440d80290012209c0328009013100a61b080090fe6126c291825d012e0214014864b106501a6004804110360024153806900e201e415e82db0be6174404040698012206c0598247000e00243f9882f0012114440482bd00d2209a059c0091036025c00380090fe620bc0048451016600a441340b38012202423d82bd016500a61cc807f01be0e6c0148822810b170c4144029859606940b281610052021205fc6370bf60ac440281511015003e00381b3001e037c66d8550817727a412f4031813e00c4216898d148d02e604e81b081670abc1d140b188761154153847b028a18da02fc05f00710006000819680a7118c029401b887e006a053c2bf014d025e0048096815f10ec01c407f815e01fa056c2bd03e502a615f82a9018a02a40f94059857e05fc0f183b307f618b431181f3142e29e4251887d06d20dac02c84dd019d02a604e85f0814f0b1c16188ea8147173c33a8176813f287454f82290c95027662786830206279a04dc32503c5026651588008127001c0494097887a10e43f8409587f61004416405587520152049c009105d023e2ed8573065502160428122811710ec53a4081813e209a039c009103501c6004880880d700244194069855610f404582b306ee3272032c0090fe5017e0358826808300244094025857e0f0a001c92f004a000c123805f04ba237446988df118a0ac4020405f84be00e4001824712a225d415380930be619dc2c0844312f6193c4f48872804b000c12381ed11ba147401c8599004a30840dd8923121e24c445d8041888615fa012ccc31966166c5c68c47169605b40ed8b9d04f230b2006c0110131000e501800d0006045c2bb802504ba147446e8ccf14b2176c12e810f0aee08b411981cd0176315c21082bb031e0192012c11704be08240fd82050bb6041452a829d131d004600880cb00c1004619b8343068a2cea001c00d013a00e4008827904ba0bec001811d052e06341d4804101022c7c5908331163500865be8b7302e22c3a008c003023a157c16685db174a11ac1d48595070602344b24003813a0974038809700e20444010809d0072157c12e8011052e15bc0018ba5002a248c453894104da08f4235896b12e201cc1ec80251a1d000e2af8039000600940aa8069011e010c269805f04ce02b2001c65b0006197c1bb8923114e250411e897080e3027401c825d01360bec13c8071031a02544a8409b813a00e412e8011048e04842ed80c7174a005449188a71282035c1bc857112d6103c4f4864f10cd026653b8b3e808325844508939047a246a010c09d059a00442bb8021023a29645918bf903b607845de8bad04e2065a010c0210022027412e8bf900822eb40ea8bbd012f32d404b40418022296404e82cd0aee080c0fc8ba5054a026c00a826512b201fc04240218022027401c855f17fe097401082fb04f201c42b7818d06ca02645a28b9b186e31140408533008101c61e782390241008604e80390022296416685770bb6) (q (ReplayFast.packedGroup 6 0x1e1bf831e8003004422f83ab0a42001c0078001129d003e008837b000e00044bc800100e6001c0c180750072091c15682db0be617444d988708003003c00088c700ea21645158012801f00446a282ad00e600c40088247001e006c224801d13e606f42f9401d916a019451c401b801e000401c8073048e004c515887911ae04ec019400f80020ab40398247108a20f44f9801d0be5001e03a8247000200e4003805900fa00940078845109a01b442b400f8072003c0ac8459002215544d182c70ba6007c30c801b06f6252a00fc01106f6244a003c0730002091c040801f000e0b040418012800f0004039801f0072001c45a819f00c622b2040c073113101f6693801080c7018c008404b804e3424025407b94a22904004805c809701ec03e804b00a62d1203ecb3d008a30da03dcb471886013461c407999ae004203acd45002101ce0d5802a80d32c7c0258b1a80bb2c8402e8b1e80832da41138128807f01a42418041007d00a60148b2680e30e9c008406f84b6226202ec05d163100fe5e9803f17e101b615a81bb027a150c137801a80d7117422484890ade2a1202cc2b7056a2112020c04100b201745f3404197a201045e7403f807e2fa2034cbf717b601745fe40678ad20012004c33f0011017e1a0800880bb0cf4004405b873a002202cc3390011015e201800880ab0ff40044053866a0022026c3330011012e1988008808b0d2400440418686002201fc337001100d64a4800705be2162018c4bd002100ae12f800104c100a603e8008801b00341b38008804f0234004c93b00220dec004401587560042004c967001200544664009805607dc00440158022009c43182b9055a00540158715122a096c022888708b6133c0894027802a00ac1608026802b00c401c826d11460a9c00a80110052257a018c011058203b443184470b1a00e2014c2c1090217c4341845b047a109c01480fa8057005c00ac0110756208c0f888a3002a07c445182c10022117407f8863005617544af402982a6153408d8022804f096c45f8914802b0ab40138095002a218c2578918802b0ab40c482c7004e008c014801512ad00860108038805f2dec1b98b788053218430d88ca803b19dc64f8012802300a402f808b005e01040148011000e12bc03c801d1ab601540ef8092805f022c020802900ba0ab4008845b006215340138093000e12bc2d98052805301042bb8029002e00bc0458007007e017415f823d0046057c297804b00ce01640da840f0b1a01e40f28034807f339c017c08b0052005c003827904e609f40a98097059a15cc2b7826d00f6096c2d88055132617c42fa83b700f2313c2e6844d02f205d409a8c5307b20f5c0118ba508421ecc201802f00ba01b40b282fd05fe022402b82610b5500a6014805d057e00fc13e808b000e0134255826d00a701e405a8054809b08f4049403f8116001c014805d055a009c13680930af60152014cce701160ab40a981690126001c0ef8055003a01e422380750956193c09c89930ba60a240ee826a801f00a4007884c807b066c0268a848077001c09c803c806b0de402a40158552059a001c4190b8d00060f8800319ae00ec01c8001023a0444308861b022e097411b848b0832117c290803f0b2e00d466282ed002900fe44a893d11ce2154161803f056e26cc49f85cf0b2e13044a2403b8002044400186110a46047466b84350c36091c0f8848b007200ec327800680770b742f88683107a352c2cb88748003000401c4033857e1eda017c5950ad2164a000c0030c36117c1d58cd70a42107c0a5802104e609dc13c8001011d0086010802f02da05cc5ca402f963e05bc5884013928600260038069002e014c47a8253057a00cc4b98085002621a42258039054e00ec00485f51152173423182cb150206a44ad8153005d014e029803312e600e4034801701021eca029c1ab115100ce042801310d200cc02989770896060402d405380a6356c454405380660ed4042845d0a3e22da019c03312d901461368006806701444bb85b3000d004e00981890072021400384af12ee00cc029401392e600e403480170eba01444bb84af002501a60288977058200e40428d4510d201a42ea896c80d302146a28869055600e41d5805112ee112430488a900d2009c4b9406980560212032c1470be5018e2cb84611a05014e16f896c80a30dec042403d800e04f443740318582074200bc03d002e1eb402885f30cee001c2c087e100c61e8c22482cb00a61ee40188aa904c62842031c0510be6001c2e880750f39014601e80170f5a118c02887e90b2e0b4c17c859280a3073c3e740178f3a001c00b87e5047a1f3a00bc7cf007a117400382bf090209b42f887e1076a13041bd87e880270ab4160845704b6175400989e10286005c1264033876a117422485970aba061c650857b07d213bc14c83d30a0e018a00fc0331151001e032801f0892001c66b87c4805f100c5254007800e223c01781ab11c900be4098065003e001c447846312220ab41658c19018e14841cc899d005e094c2fb85c1020e0424050807d074e0394035818510c5007e003888f003e07c43e2401f803e0194003888f1222011415c88c103ee249200fc9271026007c49583ff10a2052c09d8b7c803f001c6ad888e800f01a44288911057e001c039892b003e) (ReplayFast.packedGroup 5 0x380010006020c02480310b7601c45fb802300aa003a001c0030026009c008800d000a002c43a80091169002e00180710026009c020800100060b04009889f117e173c62786830016008c22b85890a4601cc063828b00dd002e001805b0026106444f85cf0982002a006c00310b2254c00688988023016401380350356003c0288038801f000c0098059004e252447d80f310dd00360be8003014a269439a89531132143428885cf0bb2116c16386830d0216242c380f918b1002e001889f0ba217cc155806f1395002644f85d10be6096c0444007803a00160068005007a00fa002c005007a0034004400580020034002803d0046130c01c8c8100ae1ec2002c00b001e15a40068001006600dc048831b063a0e141c180050012004413c8007053200ac016401193da0082007c00101220004007800d17d22f9c0228b1c801700340318011001601d4180400b8016010a008c00101220022006c003007a15cc01480388007005c000c01500b60194012800100360faa000c011003e00541ae800d0002000c0928475004a07bc026400380b60054012851d00fe004400f800d010e04ac00e841f083a0204001808300ca0004023810d042a080403e8ccb02960b2411d8019060500960258025002a016c0328081002600540a5803b005d0096025801f002a016c0328081004a052c5bf404d800232a2025c0150106004402d80650036320c025834d00da02140708cc48097005402d80110002049c070801b00ca320c262801d008e030c17d86710919010e008809100c200e2020c83d0da6013a01fc05316422fc40268be08057098c03b802a807700ec01c40218b42008201ec0910023016c0088015000201940204011802a0044021401f802a00fa002c079012215cc002800d00ce194a002c569000a15bc2b98079025600dc019801f00d6331c004c05d0012011402f8bd080132fc40048bd2803f142c00f804b0ca600f4011805317e20f8c5f0405380d201140298bde80d70084003831f00f601ac3294079802a022c008c0790ae60042045c01b1a11019e02c806681130aac4f9403f8ae6010a008c03f002101ae0358010810b32fc008403d807a0042041cc130021020607f80108007000c008407d8c22004203acd03002101ce20d801080db08dc00840678a6e0042032c5210021018e22e801080b7117c008405988920042024c5970021010e24580108067120c008402788960042012c01117f22f545f9848b022a019a00fc363004d0076540801080370004021801a801f003c00b401b809204a2007c05b0025))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19166 : (runProg 6 (evenMask 217) (s19166,get4 s19166 0) p19166).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 37] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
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
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h56 h62 h64 h80 h84 h91 h92 h102 h103 h108 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := (R u91 Z1360 91)
  have u28 := (R u92 Z1413 92)
  have u90 := (R u124 (R u92 (R u91 Z1443 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1446 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1449 91) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s19166 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4962 u56 56) u76 76) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1131,Z6178,Z1131,Z1131⟩,⟨Z2249,(R (R (R Z7482 u16 16) u64 64) u80 80),Z2249,Z2249⟩,Z3633⟩,⟨⟨(R u20 Z161 20),(R (R Z5231 u56 56) u120 120),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u91 Z1403 91),Z6402,(R u91 Z1403 91),(R u91 Z1403 91)⟩,Z2469,Z3879⟩,⟨⟨Z366,(R (R Z5577 u56 56) u120 120),Z366,Z366⟩,⟨(R Z1759 u102 102),Z6676,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R (R Z2677 u84 84) u120 120),(R (R Z4354 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5865 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u103 Z2008 103),(R (R Z7199 u16 16) u80 80),(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u62 (R Z3183 u61 61) 62),Z4690⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5015 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1147,Z6254,Z1147,Z1147⟩,⟨(R u109 Z2318 109),(R Z7560 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3729⟩,⟨⟨Z247,Z5272,Z247,Z247⟩,⟨(R u93 Z1496 93),Z6456,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u113 Z2511 113),(R Z4050 u76 76)⟩,⟨⟨(R Z401 u80 80),(R (R Z5619 u90 90) u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1818,(R (R Z6787 u16 16) u80 80),Z1818,Z1818⟩,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z4454 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z747 u16 16),Z5994,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z2048,(R (R Z7399 u16 16) u80 80),Z2048,Z2048⟩,Z3320,(R Z4759 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5093 u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1198,(R (R Z6310 u16 16) u80 80),Z1198,Z1198⟩,⟨(R u45 Z2336 45),(R Z7811 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3793⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5439 u56 56) u90 90) u120 120),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u29 Z1557 29),Z6536,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2532 49),(R (R (R Z4106 u56 56) u76 76) u120 120)⟩,⟨⟨Z478,(R (R Z5720 u96 96) u102 102),Z478,Z478⟩,⟨Z1834,Z6857,Z1834,Z1834⟩,(R u62 Z2964 62),(R Z4556 u102 102)⟩,⟨⟨(R (R Z930 u84 84) u90 90),Z6038,(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z2150,(R (R (R Z7422 u16 16) u64 64) u80 80),Z2150,Z2150⟩,Z3395,Z4825⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5151,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R Z6338 u16 16) u80 80),(R (R (R Z1252 u84 84) u96 96) u120 120),(R (R (R Z1252 u84 84) u96 96) u120 120)⟩,(R u109 Z2411 109),Z3845⟩,⟨⟨(R u103 Z336 103),(R (R Z5505 u56 56) u120 120),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6584,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2589 49),(R Z4211 u96 96)⟩,⟨⟨(R u91 Z550 91),Z5774,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1867,(R Z6952 u108 108),Z1867,Z1867⟩,(R u124 Z3033 124),(R (R (R Z4607 u56 56) u102 102) u120 120)⟩,⟨⟨(R u20 Z1005 20),Z6086,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z2193,(R (R Z7455 u16 16) u80 80),Z2193,Z2193⟩,Z3467,(R (R Z4885 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4975 u56 56) u76 76) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1135,(R Z6206 u108 108),Z1135,Z1135⟩,⟨Z2257,(R (R (R Z7488 u16 16) u64 64) u80 80),Z2257,Z2257⟩,Z3642⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5238 u90 90) u102 102),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u29 Z1473 29),Z6414,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R (R Z2484 u80 80) u108 108),Z3885⟩,⟨⟨(R Z378 u16 16),(R (R (R Z5599 u90 90) u96 96) u102 102),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1763 u102 102),(R Z6708 u64 64),(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2731,(R Z4385 u102 102)⟩,⟨⟨Z671,Z5962,Z671,Z671⟩,⟨(R u103 Z2015 103),Z7224,(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4694 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5028 u76 76) u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1158,Z6270,Z1158,Z1158⟩,⟨(R u109 Z2322 109),(R Z7613 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3741⟩,⟨⟨Z267,(R (R (R Z5281 u56 56) u102 102) u120 120),Z267,Z267⟩,⟨(R u29 Z1502 29),(R Z6466 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2517 113),(R (R Z4078 u76 76) u96 96)⟩,⟨⟨(R Z405 u80 80),(R Z5638 u90 90),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1822,Z6794,Z1822,Z1822⟩,Z2828,(R Z4526 u96 96)⟩,⟨⟨(R Z773 u80 80),Z6006,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u103 Z2063 103),(R (R (R Z7404 u16 16) u80 80) u108 108),(R u103 Z2063 103),(R u103 Z2063 103)⟩,Z3337,Z4774⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5109,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z1202 20),(R (R Z6316 u16 16) u80 80),(R u20 Z1202 20),(R u20 Z1202 20)⟩,(R u109 Z2356 109),Z3810⟩,⟨⟨Z305,(R Z5464 u102 102),Z305,Z305⟩,⟨(R u93 (R u91 Z1590 91) 93),Z6546,(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,(R u113 Z2554 113),(R Z4119 u76 76)⟩,⟨⟨(R Z507 u76 76),(R (R (R Z5734 u56 56) u96 96) u120 120),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1838,(R Z6873 u64 64),Z1838,Z1838⟩,(R u124 Z2986 124),Z4568⟩,⟨⟨Z936,Z6052,Z936,Z936⟩,⟨Z2158,(R (R Z7432 u16 16) u80 80),Z2158,Z2158⟩,Z3430,(R Z4849 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5161 u56 56) u102 102) u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1327,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1327,Z1327⟩,(R u109 Z2421 109),Z3855⟩,⟨⟨Z343,(R (R (R Z5538 u56 56) u96 96) u120 120),Z343,Z343⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6606,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2604 113),(R Z4220 u102 102)⟩,⟨⟨(R u91 Z557 91),(R Z5796 u102 102),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u45 Z1879 45),(R (R Z7068 u16 16) u80 80),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u124 (R u92 Z3085 92) 124),Z4652⟩,⟨⟨(R u93 Z1076 93),(R Z6098 u64 64),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2209,(R (R Z7462 u16 16) u80 80),Z2209,Z2209⟩,Z3531,(R (R Z4900 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4982 u76 76) u90 90) u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1139,Z6226,Z1139,Z1139⟩,⟨(R u45 Z2302 45),Z7506,(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3649⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z5246 u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u93 Z1486 93),Z6426,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u49 Z2495 49),(R Z3998 u90 90)⟩,⟨⟨Z385,(R (R (R (R Z5604 u56 56) u90 90) u96 96) u120 120),Z385,Z385⟩,⟨(R Z1788 u39 39),(R (R Z6764 u16 16) u80 80),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R u62 Z2751 62),(R (R Z4426 u90 90) u96 96)⟩,⟨⟨(R Z718 u80 80),(R (R Z5972 u16 16) u80 80),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u103 Z2026 103),(R (R Z7293 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z3260,(R (R Z4720 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5047 u56 56) u76 76) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1180,Z6288,Z1180,Z1180⟩,⟨(R u109 Z2326 109),Z7742,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3760⟩,⟨⟨Z281,Z5302,Z281,Z281⟩,⟨(R u62 (R u29 Z1507 29) 62),Z6474,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,Z2522,(R Z4084 u76 76)⟩,⟨⟨(R u65 Z441 65),(R Z5646 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1826,(R Z6811 u108 108),Z1826,Z1826⟩,(R Z2835 u120 120),(R Z4532 u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6016,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2083,(R (R Z7408 u16 16) u80 80),Z2083,Z2083⟩,Z3353,Z4799⟩⟩,⟨⟨⟨Z88,(R (R (R Z5123 u56 56) u90 90) u120 120),Z88,Z88⟩,⟨(R u20 Z1207 20),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u20 Z1207 20),(R u20 Z1207 20)⟩,(R u45 Z2383 45),Z3817⟩,⟨⟨(R Z324 u39 39),(R Z5475 u102 102),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨(R u93 Z1594 93),Z6556,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2558 113),Z4162⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R (R Z5743 u56 56) u96 96) u120 120),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1851,(R (R Z6932 u16 16) u80 80),Z1851,Z1851⟩,(R (R Z3022 u27 27) u60 60),(R Z4593 u102 102)⟩,⟨⟨(R u20 Z990 20),Z6066,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2182,(R (R (R Z7446 u16 16) u80 80) u108 108),Z2182,Z2182⟩,Z3452,(R Z4858 u96 96)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5179 u56 56) u120 120),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u92 (R u91 Z1388 91) 92),Z6366,(R u92 (R u91 Z1388 91) 92),(R u92 (R u91 Z1388 91) 92)⟩,Z2435,Z3866⟩,⟨⟨Z353,(R Z5552 u102 102),Z353,Z353⟩,⟨Z1712,(R Z6638 u108 108),Z1712,Z1712⟩,(R u113 Z2614 113),Z4235⟩,⟨⟨Z574,(R Z5802 u102 102),Z574,Z574⟩,⟨Z1927,(R (R (R Z7081 u16 16) u64 64) u80 80),Z1927,Z1927⟩,(R u124 (R u92 Z3093 92) 124),(R (R Z4660 u56 56) u120 120)⟩,⟨⟨Z1108,Z6132,Z1108,Z1108⟩,⟨(R Z2237 u108 108),(R (R (R Z7468 u16 16) u80 80) u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3614,(R (R Z4912 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5005 u76 76) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1143,Z6242,Z1143,Z1143⟩,⟨(R u109 Z2314 109),(R Z7532 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3710⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5264 u56 56) u96 96) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1491 93),Z6440,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 Z2506 113),(R (R Z4035 u56 56) u120 120)⟩,⟨⟨Z392,(R Z5611 u90 90),Z392,Z392⟩,⟨Z1800,(R (R Z6783 u16 16) u80 80),Z1800,Z1800⟩,(R (R Z2782 u120 120) u126 126),(R Z4446 u90 90)⟩,⟨⟨Z722,Z5982,Z722,Z722⟩,⟨Z2030,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2030,Z2030⟩,(R (R (R Z3314 u96 96) u120 120) u126 126),(R Z4744 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5062 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1193,(R (R Z6298 u16 16) u80 80),Z1193,Z1193⟩,⟨(R u45 Z2331 45),Z7782,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3767⟩,⟨⟨Z290,(R (R Z5427 u56 56) u120 120),Z290,Z290⟩,⟨(R u93 Z1534 93),Z6488,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2526 49),(R Z4096 u76 76)⟩,⟨⟨Z471,(R Z5712 u96 96),Z471,Z471⟩,⟨Z1830,(R Z6841 u108 108),Z1830,Z1830⟩,Z2942,(R (R (R Z4539 u56 56) u96 96) u120 120)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6024,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z2116 109),(R (R Z7415 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3384,(R (R Z4809 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z5144 u56 56) u96 96) u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1215,(R (R Z6330 u16 16) u80 80),Z1215,Z1215⟩,(R u45 Z2395 45),Z3822⟩,⟨⟨Z331,(R (R Z5495 u56 56) u120 120),Z331,Z331⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6568 u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,(R u49 Z2578 49),(R (R Z4176 u56 56) u120 120)⟩,⟨⟨Z519,(R Z5756 u102 102),Z519,Z519⟩,⟨Z1860,(R (R Z6938 u16 16) u80 80),Z1860,Z1860⟩,(R u124 Z3028 124),(R Z4603 u102 102)⟩,⟨⟨(R u20 Z996 20),Z6078,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z2186 u108 108),(R (R Z7451 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3458,(R Z4869 u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z5218 u56 56) u120 120),Z141,Z141⟩,⟨(R u92 (R u91 Z1394 91) 92),Z6382,(R u92 (R u91 Z1394 91) 92),(R u92 (R u91 Z1394 91) 92)⟩,(R (R Z2458 u16 16) u64 64),Z3875⟩,⟨⟨Z359,Z5566,Z359,Z359⟩,⟨Z1736,Z6664,Z1736,Z1736⟩,Z2628,Z4250⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (R Z5839 u56 56) u120 120),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1943,(R (R Z7192 u16 16) u80 80),Z1943,Z1943⟩,(R u109 (R u93 Z3150 93) 109),Z4675⟩,⟨⟨Z1122,Z6154,Z1122,Z1122⟩,⟨Z2241,(R (R Z7474 u16 16) u80 80),Z2241,Z2241⟩,Z3618,(R (R (R Z4933 u56 56) u76 76) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4965 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1132,Z6182,Z1132,Z1132⟩,⟨Z2251,(R (R Z7484 u16 16) u80 80),Z2251,Z2251⟩,Z3635⟩,⟨⟨Z163,Z5234,Z163,Z163⟩,⟨(R u91 Z1406 91),Z6404,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2475,Z3880⟩,⟨⟨Z369,Z5580,Z369,Z369⟩,⟨(R Z1760 u102 102),Z6680,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u49 Z2682 49),(R (R Z4355 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5954,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u103 Z2009 103),(R (R Z7200 u16 16) u80 80),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z3211,Z4691⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5017 u56 56) u76 76) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1148,Z6256,Z1148,Z1148⟩,⟨(R u109 Z2319 109),Z7572,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3733⟩,⟨⟨Z261,(R (R Z5273 u56 56) u120 120),Z261,Z261⟩,⟨(R u93 Z1497 93),Z6458,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u113 Z2513 113),(R Z4054 u76 76)⟩,⟨⟨Z402,(R (R Z5620 u90 90) u102 102),Z402,Z402⟩,⟨Z1819,(R (R Z6788 u16 16) u80 80),Z1819,Z1819⟩,Z2787,(R (R (R Z4456 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z748 u16 16),Z5998,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z2053 u39 39) u56 56),(R (R Z7401 u16 16) u80 80),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,Z3321,(R (R Z4764 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5096,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1199,(R (R Z6312 u16 16) u80 80),Z1199,Z1199⟩,⟨(R u62 (R u45 Z2337 45) 62),(R Z7818 u108 108),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3794⟩,⟨⟨(R Z298 u102 102),(R (R Z5455 u96 96) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u29 Z1567 29),Z6538,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2549 113),(R (R (R Z4107 u56 56) u76 76) u120 120)⟩,⟨⟨Z492,(R (R (R (R Z5721 u56 56) u96 96) u102 102) u120 120),Z492,Z492⟩,⟨Z1835,(R Z6863 u108 108),Z1835,Z1835⟩,(R u62 Z2965 62),Z4563⟩,⟨⟨(R (R Z931 u84 84) u90 90),(R (R Z6042 u16 16) u80 80),(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z2151,(R (R Z7426 u16 16) u80 80),Z2151,Z2151⟩,Z3397,(R (R Z4827 u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5153 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z6340 u16 16) u80 80),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,(R u109 Z2412 109),Z3847⟩,⟨⟨Z340,(R (R Z5512 u90 90) u102 102),Z340,Z340⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6586,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2591 49),(R Z4212 u96 96)⟩,⟨⟨Z551,(R (R Z5775 u56 56) u120 120),Z551,Z551⟩,⟨(R Z1868 u108 108),(R Z6970 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u124 (R u91 Z3035 91) 124),(R (R (R Z4608 u56 56) u102 102) u120 120)⟩,⟨⟨(R u20 Z1008 20),Z6090,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z2197,(R (R Z7459 u16 16) u80 80),Z2197,Z2197⟩,Z3495,Z4888⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4978 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1136,(R Z6208 u108 108),Z1136,Z1136⟩,⟨Z2260,Z7489,Z2260,Z2260⟩,Z3644⟩,⟨⟨(R Z189 u76 76),(R Z5240 u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u29 Z1474 29),Z6418,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2486 u80 80) u108 108),Z3886⟩,⟨⟨(R Z379 u16 16),(R (R Z5601 u90 90) u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1765,(R (R Z6716 u16 16) u80 80),Z1765,Z1765⟩,Z2734,Z4402⟩,⟨⟨(R Z694 u16 16),Z5964,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u103 Z2022 103),Z7280,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3242,(R (R Z4695 u56 56) u120 120)⟩⟩,⟨⟨⟨Z35,(R Z5036 u76 76),Z35,Z35⟩,⟨Z1167,Z6278,Z1167,Z1167⟩,⟨(R u109 Z2323 109),(R Z7622 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3756⟩,⟨⟨Z270,(R Z5284 u102 102),Z270,Z270⟩,⟨(R u29 Z1503 29),(R Z6468 u108 108),(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u113 Z2518 113),(R (R Z4079 u76 76) u96 96)⟩,⟨⟨Z406,(R (R (R Z5639 u56 56) u90 90) u120 120),Z406,Z406⟩,⟨Z1823,(R Z6799 u108 108),Z1823,Z1823⟩,(R u103 Z2830 103),(R Z4527 u96 96)⟩,⟨⟨(R Z774 u80 80),Z6008,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u103 Z2065 103),(R (R Z7405 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z3339,(R Z4775 u102 102)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5111 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1203,(R (R Z6318 u16 16) u80 80),Z1203,Z1203⟩,(R u109 Z2359 109),Z3811⟩,⟨⟨Z308,Z5467,Z308,Z308⟩,⟨(R u93 (R u91 Z1591 91) 93),Z6548,(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,(R u113 Z2555 113),(R Z4120 u76 76)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z5737 u96 96),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1847,(R Z6877 u64 64),Z1847,Z1847⟩,(R (R Z2997 u90 90) u126 126),(R (R Z4575 u56 56) u120 120)⟩,⟨⟨(R Z962 u27 27),Z6054,(R Z962 u27 27),(R Z962 u27 27)⟩,⟨Z2159,(R (R (R Z7433 u16 16) u64 64) u80 80),Z2159,Z2159⟩,Z3433,(R (R Z4850 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5164 u102 102),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1328 u28 28),Z6350,(R Z1328 u28 28),(R Z1328 u28 28)⟩,(R u109 (R u103 Z2422 103) 109),Z3856⟩,⟨⟨(R u103 Z344 103),(R Z5541 u96 96),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6622,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2605 113),Z4226⟩,⟨⟨(R Z560 u76 76),(R Z5797 u102 102),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u45 Z1880 45),(R (R Z7070 u16 16) u80 80),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u124 (R u92 Z3087 92) 124),Z4654⟩,⟨⟨(R u93 Z1082 93),Z6114,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2230,(R (R Z7463 u16 16) u80 80),Z2230,Z2230⟩,Z3566,(R Z4907 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4987 u56 56) u76 76) u90 90) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R Z6232 u64 64),Z1140,Z1140⟩,⟨(R u45 Z2303 45),Z7522,(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3651⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z5258 u96 96),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u93 Z1487 93),Z6428,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u49 Z2496 49),(R Z4006 u96 96)⟩,⟨⟨Z386,(R (R Z5607 u90 90) u96 96),Z386,Z386⟩,⟨Z1789,(R (R Z6779 u16 16) u80 80),Z1789,Z1789⟩,(R u62 Z2754 62),(R (R Z4428 u90 90) u96 96)⟩,⟨⟨(R Z719 u80 80),Z5974,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u103 Z2027 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z3261,(R Z4734 u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5053 u56 56) u76 76) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1181,(R (R Z6293 u16 16) u80 80),Z1181,Z1181⟩,⟨(R u109 Z2328 109),(R Z7748 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3762⟩,⟨⟨Z284,(R (R Z5303 u56 56) u120 120),Z284,Z284⟩,⟨(R u29 Z1508 29),Z6476,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2523 49),(R (R Z4086 u76 76) u102 102)⟩,⟨⟨Z455,(R (R (R Z5649 u56 56) u90 90) u120 120),Z455,Z455⟩,⟨Z1827,(R Z6817 u64 64),Z1827,Z1827⟩,(R u49 Z2895 49),(R Z4535 u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6018,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z2084 45),(R (R Z7409 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3359,(R Z4802 u96 96)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5126 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1209,(R (R (R Z6324 u16 16) u80 80) u108 108),Z1209,Z1209⟩,(R u45 Z2385 45),Z3818⟩,⟨⟨(R Z325 u39 39),(R Z5476 u102 102),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u93 Z1595 93),Z6560,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2574,(R (R Z4173 u56 56) u120 120)⟩,⟨⟨Z512,(R (R (R Z5749 u56 56) u96 96) u120 120),Z512,Z512⟩,⟨Z1854,(R (R Z6933 u16 16) u80 80),Z1854,Z1854⟩,(R (R Z3023 u27 27) u60 60),(R Z4596 u102 102)⟩,⟨⟨(R u20 Z992 20),Z6068,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R Z2183 u108 108),(R (R Z7447 u16 16) u80 80),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3454,Z4861⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5183 u56 56) u120 120),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u92 (R u91 Z1389 91) 92),Z6368,(R u92 (R u91 Z1389 91) 92),(R u92 (R u91 Z1389 91) 92)⟩,Z2440,Z3868⟩,⟨⟨Z354,(R Z5553 u102 102),Z354,Z354⟩,⟨Z1733,Z6656,Z1733,Z1733⟩,(R u113 Z2615 113),(R (R Z4238 u56 56) u120 120)⟩,⟨⟨Z580,(R (R (R Z5803 u56 56) u102 102) u120 120),Z580,Z580⟩,⟨Z1936,(R (R Z7173 u16 16) u80 80),Z1936,Z1936⟩,(R u124 (R u92 Z3096 92) 124),Z4670⟩,⟨⟨Z1111,Z6146,Z1111,Z1111⟩,⟨(R Z2238 u108 108),(R (R (R Z7469 u16 16) u80 80) u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3615,(R (R (R Z4917 u56 56) u76 76) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z5008 u56 56) u76 76) u96 96) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1144,Z6244,Z1144,Z1144⟩,⟨(R u109 Z2315 109),Z7533,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3715⟩,⟨⟨(R u65 Z227 65),(R Z5267 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1492 93),Z6444,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u113 Z2507 113),(R (R Z4036 u56 56) u120 120)⟩,⟨⟨Z395,(R Z5612 u90 90),Z395,Z395⟩,⟨(R u103 Z1808 103),(R (R Z6784 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R (R Z2783 u102 102) u120 120),(R Z4450 u90 90)⟩,⟨⟨Z724,Z5984,Z724,Z724⟩,⟨Z2041,(R Z7378 u108 108),Z2041,Z2041⟩,Z3317,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5064 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1195,(R (R Z6300 u16 16) u80 80),Z1195,Z1195⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7790 u64 64),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3769⟩,⟨⟨Z294,(R (R Z5432 u90 90) u96 96),Z294,Z294⟩,⟨(R (R (R Z1552 u90 90) u96 96) u126 126),(R Z6490 u64 64),(R (R (R Z1552 u90 90) u96 96) u126 126),(R (R (R Z1552 u90 90) u96 96) u126 126)⟩,(R u49 Z2527 49),(R Z4098 u76 76)⟩,⟨⟨Z472,(R (R (R Z5713 u56 56) u96 96) u120 120),Z472,Z472⟩,⟨Z1831,Z6842,Z1831,Z1831⟩,Z2946,(R (R (R Z4540 u56 56) u96 96) u120 120)⟩,⟨⟨(R u20 Z894 20),(R Z6026 u64 64),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u109 Z2121 109),(R (R Z7417 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3385,Z4812⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5147 u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u20 Z1218 20),(R (R Z6332 u16 16) u80 80),(R u20 Z1218 20),(R u20 Z1218 20)⟩,(R u45 Z2398 45),Z3823⟩,⟨⟨(R u103 Z333 103),Z5498,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z6576 u108 108),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2579 49),Z4186⟩,⟨⟨Z530,(R (R (R Z5757 u56 56) u102 102) u120 120),Z530,Z530⟩,⟨Z1863,(R (R Z6940 u16 16) u80 80),Z1863,Z1863⟩,(R u124 Z3030 124),(R Z4604 u102 102)⟩,⟨⟨(R u20 Z999 20),Z6080,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z2187,(R (R (R Z7452 u16 16) u64 64) u80 80),Z2187,Z2187⟩,Z3460,(R Z4870 u102 102)⟩⟩,⟨⟨⟨(R u20 Z158 20),Z5221,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u92 (R u91 Z1395 91) 92),Z6386,(R u92 (R u91 Z1395 91) 92),(R u92 (R u91 Z1395 91) 92)⟩,(R (R Z2459 u16 16) u64 64),Z3876⟩,⟨⟨Z360,(R (R Z5568 u56 56) u120 120),Z360,Z360⟩,⟨Z1737,Z6666,Z1737,Z1737⟩,(R (R Z2649 u56 56) u60 60),Z4251⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z5843 u56 56) u120 120),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1946,(R (R Z7194 u16 16) u80 80),Z1946,Z1946⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4677 u56 56) u120 120)⟩,⟨⟨Z1124,Z6156,Z1124,Z1124⟩,⟨Z2243,(R (R Z7477 u16 16) u80 80),Z2243,Z2243⟩,Z3619,(R Z4936 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4968 u76 76) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1133,Z6186,Z1133,Z1133⟩,⟨Z2253,(R (R Z7486 u16 16) u80 80),Z2253,Z2253⟩,Z3637⟩,⟨⟨Z174,(R (R Z5236 u90 90) u96 96),Z174,Z174⟩,⟨(R u91 Z1412 91),Z6410,(R u91 Z1412 91),(R u91 Z1412 91)⟩,(R Z2482 u108 108),Z3881⟩,⟨⟨Z372,(R (R Z5583 u56 56) u120 120),Z372,Z372⟩,⟨(R Z1761 u102 102),Z6692,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u113 Z2708 113),(R (R Z4356 u56 56) u120 120)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5956,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u103 Z2010 103),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R (R Z3232 u61 61) u64 64),Z4692⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5023 u76 76) u102 102),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1154,Z6262,Z1154,Z1154⟩,⟨(R u109 Z2320 109),(R Z7611 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3735⟩,⟨⟨Z262,(R Z5278 u102 102),Z262,Z262⟩,⟨(R u93 Z1499 93),Z6460,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u113 Z2514 113),(R Z4055 u76 76)⟩,⟨⟨(R Z403 u80 80),(R (R (R (R Z5621 u56 56) u90 90) u102 102) u120 120),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1820,(R (R Z6791 u16 16) u80 80),Z1820,Z1820⟩,(R (R Z2810 u39 39) u56 56),(R Z4467 u90 90)⟩,⟨⟨(R Z771 u80 80),(R Z6002 u108 108),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z2055 u39 39) u56 56),(R (R Z7402 u16 16) u80 80),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,Z3327,Z4770⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5098 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1200,(R (R Z6313 u16 16) u80 80),Z1200,Z1200⟩,⟨(R u45 Z2338 45),(R Z7824 u108 108),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3795⟩,⟨⟨(R Z299 u102 102),(R Z5459 u96 96),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u29 Z1568 29),(R Z6542 u108 108),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2551 113),(R (R (R Z4108 u56 56) u76 76) u120 120)⟩,⟨⟨Z503,(R (R Z5724 u96 96) u102 102),Z503,Z503⟩,⟨Z1836,(R Z6864 u108 108),Z1836,Z1836⟩,(R Z2970 u60 60),Z4564⟩,⟨⟨(R Z932 u84 84),Z6046,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z2152,(R (R Z7428 u16 16) u80 80),Z2152,Z2152⟩,Z3422,(R (R (R Z4834 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5158 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 (R u91 Z1292 91) 93),(R (R Z6342 u16 16) u80 80),(R u93 (R u91 Z1292 91) 93),(R u93 (R u91 Z1292 91) 93)⟩,(R u109 (R u103 Z2419 103) 109),Z3852⟩,⟨⟨(R u103 Z341 103),(R (R (R Z5517 u56 56) u90 90) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6600 u64 64),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2602 113),Z4213⟩,⟨⟨(R u91 Z555 91),(R (R Z5779 u56 56) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1869 u108 108),(R Z7026 u64 64),(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u91 Z3044 91),(R Z4620 u102 102)⟩,⟨⟨(R u29 Z1044 29),Z6092,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2198,(R (R (R Z7460 u16 16) u64 64) u80 80),Z2198,Z2198⟩,Z3496,(R (R Z4890 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4980 u76 76) u90 90) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1137,Z6210,Z1137,Z1137⟩,⟨(R Z2263 u60 60),(R Z7494 u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3645⟩,⟨⟨(R Z190 u84 84),(R Z5242 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u93 Z1484 93),(R Z6422 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R (R Z2487 u80 80) u108 108),(R Z3974 u76 76)⟩,⟨⟨Z380,(R (R Z5602 u90 90) u96 96),Z380,Z380⟩,⟨(R Z1786 u39 39),(R (R Z6733 u16 16) u80 80),(R Z1786 u39 39),(R Z1786 u39 39)⟩,(R u62 Z2742 62),(R (R Z4407 u56 56) u120 120)⟩,⟨⟨(R Z695 u16 16),Z5966,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u103 Z2024 103),(R Z7286 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z3258,(R (R Z4696 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5038 u56 56) u76 76) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1175,Z6284,Z1175,Z1175⟩,⟨(R u109 Z2324 109),(R Z7626 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3758⟩,⟨⟨Z275,(R (R Z5294 u56 56) u120 120),Z275,Z275⟩,⟨(R u62 (R u29 Z1504 29) 62),Z6470,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,(R u113 Z2519 113),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R u1 Z408 1),(R Z5642 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1824,(R Z6805 u64 64),Z1824,Z1824⟩,Z2831,(R Z4528 u96 96)⟩,⟨⟨Z776,Z6012,Z776,Z776⟩,⟨Z2074,(R (R Z7406 u16 16) u80 80),Z2074,Z2074⟩,Z3351,(R (R Z4780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5116 u90 90) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1204,(R (R Z6320 u16 16) u80 80),Z1204,Z1204⟩,(R u109 Z2362 109),Z3813⟩,⟨⟨(R Z322 u39 39),(R (R Z5469 u56 56) u120 120),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u93 (R u91 Z1592 91) 93),Z6552,(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,(R u113 Z2556 113),(R Z4138 u90 90)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z5738 u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1848,(R (R Z6886 u16 16) u80 80),Z1848,Z1848⟩,Z2999,(R (R Z4576 u56 56) u120 120)⟩,⟨⟨(R u91 Z979 91),Z6056,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z2170,(R (R Z7444 u16 16) u80 80),Z2170,Z2170⟩,Z3434,(R Z4852 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5173,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1330 u28 28),Z6354,(R Z1330 u28 28),(R Z1330 u28 28)⟩,(R u109 (R u103 Z2423 103) 109),Z3857⟩,⟨⟨(R u103 Z346 103),(R Z5542 u102 102),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6630 u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2612 113),Z4227⟩,⟨⟨Z567,(R (R (R Z5798 u56 56) u102 102) u120 120),Z567,Z567⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z7074 u16 16) u80 80),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u124 Z3089 124),Z4656⟩,⟨⟨Z1095,Z6122,Z1095,Z1095⟩,⟨Z2235,(R (R Z7466 u16 16) u80 80),Z2235,Z2235⟩,Z3570,(R (R Z4910 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5002 u76 76) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1141,(R (R Z6234 u16 16) u80 80),Z1141,Z1141⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7524 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3675⟩,⟨⟨(R u1 Z195 1),(R (R Z5259 u96 96) u102 102),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1488 93),Z6432,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u49 Z2499 49),(R Z4016 u102 102)⟩,⟨⟨Z389,(R (R Z5608 u90 90) u102 102),Z389,Z389⟩,⟨(R u103 Z1796 103),(R (R Z6780 u16 16) u80 80),(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R Z2757 u56 56),(R Z4429 u90 90)⟩,⟨⟨(R Z720 u80 80),Z5978,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u103 Z2028 103),(R (R (R Z7300 u16 16) u80 80) u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z3263,(R (R Z4740 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5058,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1187,(R (R Z6294 u16 16) u80 80),Z1187,Z1187⟩,⟨Z2329,(R Z7762 u64 64),Z2329,Z2329⟩,Z3763⟩,⟨⟨Z285,(R (R Z5309 u56 56) u120 120),Z285,Z285⟩,⟨(R u62 (R u29 Z1509 29) 62),Z6480,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,(R u49 Z2524 49),(R (R Z4088 u76 76) u102 102)⟩,⟨⟨Z459,(R (R Z5708 u96 96) u102 102),Z459,Z459⟩,⟨Z1828,Z6823,Z1828,Z1828⟩,(R u49 Z2907 49),(R (R (R Z4537 u56 56) u96 96) u120 120)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6020,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z2110 109),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3375,(R Z4804 u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z5139 u96 96) u102 102),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u20 Z1212 20),(R (R Z6326 u16 16) u80 80),(R u20 Z1212 20),(R u20 Z1212 20)⟩,(R u45 Z2386 45),Z3820⟩,⟨⟨Z328,(R (R (R Z5477 u56 56) u102 102) u120 120),Z328,Z328⟩,⟨(R (R Z1627 u16 16) u28 28),Z6562,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,(R u49 Z2576 49),(R (R Z4174 u56 56) u120 120)⟩,⟨⟨Z513,(R Z5754 u102 102),Z513,Z513⟩,⟨Z1856,(R (R Z6934 u16 16) u80 80),Z1856,Z1856⟩,(R (R Z3024 u27 27) u60 60),(R Z4600 u102 102)⟩,⟨⟨(R u20 Z993 20),Z6070,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z2184 u108 108),(R (R Z7448 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3455,(R (R Z4864 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5189 u56 56) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u92 (R u91 Z1391 91) 92),(R Z6374 u108 108),(R u92 (R u91 Z1391 91) 92),(R u92 (R u91 Z1391 91) 92)⟩,Z2446,Z3873⟩,⟨⟨Z356,(R (R (R Z5555 u56 56) u102 102) u120 120),Z356,Z356⟩,⟨Z1734,Z6658,Z1734,Z1734⟩,(R u113 Z2616 113),(R (R Z4239 u56 56) u120 120)⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (R Z5807 u56 56) u102 102) u120 120),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1937,(R (R Z7188 u16 16) u80 80),Z1937,Z1937⟩,(R u124 (R Z3099 u108 108) 124),Z4671⟩,⟨⟨Z1114,Z6148,Z1114,Z1114⟩,⟨(R Z2239 u108 108),(R (R (R Z7472 u16 16) u80 80) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3616,(R (R Z4926 u76 76) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5011 u76 76) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1145,Z6246,Z1145,Z1145⟩,⟨(R u109 Z2316 109),(R Z7546 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3725⟩,⟨⟨(R u65 Z233 65),(R Z5268 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1494 93),(R Z6448 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u113 Z2509 113),Z4046⟩,⟨⟨Z398,(R (R (R Z5613 u56 56) u90 90) u120 120),Z398,Z398⟩,⟨(R u103 Z1809 103),(R (R Z6785 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z4452 u90 90)⟩,⟨⟨(R Z745 u16 16),Z5990,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z2043,(R Z7391 u64 64),Z2043,Z2043⟩,Z3318,(R (R (R Z4747 u56 56) u76 76) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5069 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1196,(R (R Z6302 u16 16) u80 80),Z1196,Z1196⟩,⟨(R u45 Z2333 45),(R Z7797 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3771⟩,⟨⟨(R Z295 u102 102),(R (R Z5434 u90 90) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1555 29),(R Z6492 u64 64),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2528 49),(R Z4099 u76 76)⟩,⟨⟨Z475,(R (R Z5718 u96 96) u102 102),Z475,Z475⟩,⟨Z1832,Z6851,Z1832,Z1832⟩,(R u62 Z2952 62),(R Z4551 u96 96)⟩,⟨⟨Z908,(R Z6028 u64 64),Z908,Z908⟩,⟨(R u109 Z2122 109),(R (R Z7418 u16 16) u80 80),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3386,(R Z4815 u96 96)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5148 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1230,(R (R Z6334 u16 16) u80 80),Z1230,Z1230⟩,(R u109 Z2409 109),Z3825⟩,⟨⟨Z334,(R (R Z5499 u56 56) u120 120),Z334,Z334⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z6578,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,(R u49 Z2586 49),Z4187⟩,⟨⟨(R Z536 u27 27),Z5768,(R Z536 u27 27),(R Z536 u27 27)⟩,⟨(R Z1865 u108 108),(R (R Z6941 u16 16) u80 80),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u124 Z3031 124),(R (R (R Z4605 u56 56) u102 102) u120 120)⟩,⟨⟨(R u20 Z1001 20),Z6082,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z2188 u108 108),(R (R Z7453 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3462,(R (R (R Z4872 u56 56) u102 102) u120 120)⟩⟩,⟨⟨⟨Z159,(R Z5224 u96 96),Z159,Z159⟩,⟨(R u92 (R u91 Z1396 91) 92),Z6394,(R u92 (R u91 Z1396 91) 92),(R u92 (R u91 Z1396 91) 92)⟩,(R (R Z2460 u16 16) u64 64),Z3877⟩,⟨⟨Z363,Z5571,Z363,Z363⟩,⟨Z1752,Z6668,Z1752,Z1752⟩,(R u124 Z2662 124),(R Z4334 u102 102)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5853 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1948,(R (R (R Z7195 u16 16) u80 80) u108 108),Z1948,Z1948⟩,(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z4679 u56 56) u120 120)⟩,⟨⟨Z1125,Z6172,Z1125,Z1125⟩,⟨Z2244,(R (R (R Z7478 u16 16) u64 64) u80 80),Z2244,Z2244⟩,Z3620,(R (R Z4955 u76 76) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4970 u76 76) u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1134,Z6196,Z1134,Z1134⟩,⟨Z2255,(R (R (R Z7487 u16 16) u64 64) u80 80),Z2255,Z2255⟩,Z3639⟩,⟨⟨Z180,(R Z5237 u90 90),Z180,Z180⟩,⟨(R u29 Z1468 29),Z6412,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R (R Z2483 u80 80) u108 108),Z3882⟩,⟨⟨(R Z377 u16 16),(R (R Z5598 u90 90) u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1762,Z6694,Z1762,Z1762⟩,(R u113 Z2719 113),(R Z4380 u96 96)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5960,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u103 Z2013 103),Z7212,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4693 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R (R Z5025 u56 56) u76 76) u102 102) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1155,(R Z6266 u108 108),Z1155,Z1155⟩,⟨(R u109 Z2321 109),(R Z7612 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3739⟩,⟨⟨Z263,(R Z5280 u102 102),Z263,Z263⟩,⟨(R u29 Z1501 29),Z6462,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2516 113),(R (R Z4070 u76 76) u90 90)⟩,⟨⟨(R Z404 u80 80),(R (R (R Z5634 u56 56) u90 90) u120 120),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1821,(R (R (R Z6792 u16 16) u64 64) u80 80),Z1821,Z1821⟩,(R u103 Z2827 103),(R (R Z4519 u96 96) u102 102)⟩,⟨⟨(R Z772 u80 80),(R Z6004 u108 108),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u103 Z2061 103),(R (R Z7403 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z3328,(R Z4773 u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5104 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1201,(R (R Z6314 u16 16) u80 80),Z1201,Z1201⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z7836 u64 64),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3799⟩,⟨⟨Z300,(R (R (R Z5460 u56 56) u96 96) u120 120),Z300,Z300⟩,⟨(R u29 Z1569 29),(R Z6544 u108 108),(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u113 Z2552 113),(R Z4118 u76 76)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z5732 u96 96),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1837,Z6869,Z1837,Z1837⟩,(R u124 Z2975 124),Z4567⟩,⟨⟨(R (R Z933 u84 84) u90 90),Z6050,(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z2156,(R (R Z7429 u16 16) u80 80),Z2156,Z2156⟩,Z3427,(R Z4837 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5160 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 (R u91 Z1293 91) 93),(R (R Z6344 u16 16) u80 80),(R u93 (R u91 Z1293 91) 93),(R u93 (R u91 Z1293 91) 93)⟩,(R u109 Z2420 109),Z3854⟩,⟨⟨(R u103 Z342 103),(R (R Z5533 u96 96) u102 102),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6602 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2603 113),Z4215⟩,⟨⟨Z556,(R (R Z5785 u56 56) u120 120),Z556,Z556⟩,⟨(R Z1870 u108 108),(R Z7030 u64 64),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u124 Z3083 124),Z4650⟩,⟨⟨(R u93 Z1070 93),Z6094,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2199,(R (R (R Z7461 u16 16) u80 80) u108 108),Z2199,Z2199⟩,Z3506,(R (R Z4894 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4981 u76 76) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1138,Z6224,Z1138,Z1138⟩,⟨(R u45 Z2297 45),(R Z7500 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3647⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5243 u56 56) u90 90) u120 120),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u93 Z1485 93),(R Z6424 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u49 Z2492 49),Z3978⟩,⟨⟨Z382,(R (R Z5603 u90 90) u96 96),Z382,Z382⟩,⟨(R Z1787 u39 39),(R (R Z6749 u16 16) u80 80),(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u62 Z2743 62),(R (R Z4408 u56 56) u120 120)⟩,⟨⟨Z714,(R (R Z5970 u16 16) u80 80),Z714,Z714⟩,⟨(R u103 Z2025 103),(R Z7291 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z3259,(R (R Z4719 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5043 u56 56) u76 76) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1179,Z6286,Z1179,Z1179⟩,⟨(R u109 Z2325 109),(R Z7741 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3759⟩,⟨⟨Z276,(R (R Z5299 u56 56) u120 120),Z276,Z276⟩,⟨(R u29 Z1506 29),Z6472,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2521 113),(R Z4083 u76 76)⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5643 u56 56) u90 90) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1825,Z6806,Z1825,Z1825⟩,(R u103 Z2833 103),(R Z4531 u96 96)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6014,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z7407 u16 16) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,Z3352,Z4783⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5117 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1206 20),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u20 Z1206 20),(R u20 Z1206 20)⟩,Z2382,Z3816⟩,⟨⟨(R Z323 u39 39),(R Z5474 u102 102),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u93 Z1593 93),Z6554,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2557 113),(R Z4148 u96 96)⟩,⟨⟨(R Z510 u90 90),(R (R (R Z5739 u56 56) u96 96) u120 120),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1850,Z6918,Z1850,Z1850⟩,Z3016,Z4587⟩,⟨⟨(R Z985 u84 84),Z6062,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z2179,(R (R Z7445 u16 16) u80 80),Z2179,Z2179⟩,Z3451,(R (R (R Z4855 u56 56) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5174 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1333 u28 28),Z6362,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R u109 Z2424 109),Z3861⟩,⟨⟨Z347,(R (R Z5547 u56 56) u120 120),Z347,Z347⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6632 u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2613 113),Z4231⟩,⟨⟨Z569,(R Z5801 u102 102),Z569,Z569⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z7080 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u124 (R u92 Z3091 92) 124),(R (R Z4659 u56 56) u120 120)⟩,⟨⟨Z1107,Z6130,Z1107,Z1107⟩,⟨(R Z2236 u108 108),(R (R (R Z7467 u16 16) u64 64) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3613,(R Z4911 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5003 u76 76) u96 96) u102 102),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1142,Z6238,Z1142,Z1142⟩,⟨(R u109 Z2313 109),Z7525,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3691⟩,⟨⟨(R u1 Z207 1),(R Z5261 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1490 93),Z6436,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u49 Z2505 49),(R (R Z4034 u56 56) u120 120)⟩,⟨⟨Z391,(R Z5610 u90 90),Z391,Z391⟩,⟨Z1799,(R (R Z6781 u16 16) u80 80),Z1799,Z1799⟩,(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z4442 u90 90)⟩,⟨⟨(R Z721 u80 80),Z5980,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u103 Z2029 103),(R (R Z7305 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u124 Z3296 124),(R Z4741 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5060 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1192,(R (R Z6296 u16 16) u80 80),Z1192,Z1192⟩,⟨(R u45 Z2330 45),(R Z7777 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3764⟩,⟨⟨Z287,(R Z5420 u96 96),Z287,Z287⟩,⟨(R u62 (R u29 Z1510 29) 62),Z6484,(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,(R u49 Z2525 49),(R Z4094 u76 76)⟩,⟨⟨Z465,(R Z5710 u96 96),Z465,Z465⟩,⟨Z1829,Z6840,Z1829,Z1829⟩,(R u113 Z2927 113),(R (R (R Z4538 u56 56) u96 96) u120 120)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6022,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z2115 109),(R (R Z7411 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3382,Z4807⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5141 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u20 Z1213 20),(R (R Z6328 u16 16) u80 80),(R u20 Z1213 20),(R u20 Z1213 20)⟩,(R u45 Z2394 45),Z3821⟩,⟨⟨(R u103 Z330 103),(R (R Z5490 u56 56) u120 120),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨(R (R Z1628 u28 28) u64 64),Z6564,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,(R u49 Z2577 49),(R (R Z4175 u56 56) u120 120)⟩,⟨⟨Z516,(R Z5755 u102 102),Z516,Z516⟩,⟨Z1857,(R (R Z6936 u16 16) u80 80),Z1857,Z1857⟩,(R u124 Z3026 124),(R Z4602 u102 102)⟩,⟨⟨(R u20 Z995 20),(R Z6074 u108 108),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z2185 u108 108),(R (R Z7450 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3456,Z4867⟩⟩,⟨⟨⟨Z139,(R Z5213 u102 102),Z139,Z139⟩,⟨(R u92 (R u91 Z1392 91) 92),Z6378,(R u92 (R u91 Z1392 91) 92),(R u92 (R u91 Z1392 91) 92)⟩,(R Z2457 u16 16),Z3874⟩,⟨⟨Z357,(R Z5558 u102 102),Z357,Z357⟩,⟨Z1735,Z6660,Z1735,Z1735⟩,(R u113 Z2617 113),(R (R Z4240 u56 56) u120 120)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (R (R Z5813 u56 56) u102 102) u120 120),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1940,(R (R Z7189 u16 16) u80 80),Z1940,Z1940⟩,(R u109 (R u93 Z3147 93) 109),Z4672⟩,⟨⟨Z1119,Z6152,Z1119,Z1119⟩,⟨(R Z2240 u108 108),(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3617,(R (R Z4928 u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5014 u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1146,Z6248,Z1146,Z1146⟩,⟨(R u109 Z2317 109),(R Z7556 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3726⟩,⟨⟨Z244,Z5271,Z244,Z244⟩,⟨(R u93 Z1495 93),Z6454,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u113 Z2510 113),Z4048⟩,⟨⟨(R Z400 u80 80),(R (R Z5618 u90 90) u102 102),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1815,(R (R (R Z6786 u16 16) u80 80) u108 108),Z1815,Z1815⟩,(R (R Z2785 u102 102) u126 126),(R (R (R Z4453 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z746 u16 16),Z5992,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z2045,(R (R Z7398 u16 16) u80 80),Z2045,Z2045⟩,Z3319,(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5088,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1197,(R (R Z6304 u16 16) u80 80),Z1197,Z1197⟩,⟨(R u62 (R u45 Z2335 45) 62),(R Z7807 u64 64),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3774⟩,⟨⟨(R Z296 u102 102),(R Z5436 u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u29 Z1556 29),Z6534,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u49 Z2530 49),(R (R (R Z4105 u56 56) u76 76) u120 120)⟩,⟨⟨Z476,(R (R Z5719 u96 96) u102 102),Z476,Z476⟩,⟨Z1833,(R Z6856 u108 108),Z1833,Z1833⟩,(R u62 Z2953 62),(R Z4552 u96 96)⟩,⟨⟨Z928,Z6034,Z928,Z928⟩,⟨Z2136,(R (R Z7421 u16 16) u80 80),Z2136,Z2136⟩,Z3390,(R (R Z4822 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5150,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R Z6336 u16 16) u80 80),(R (R (R Z1249 u84 84) u96 96) u120 120),(R (R (R Z1249 u84 84) u96 96) u120 120)⟩,(R u109 (R u103 Z2410 103) 109),Z3830⟩,⟨⟨(R u103 Z335 103),Z5502,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z6580,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,(R u49 Z2587 49),(R Z4202 u90 90)⟩,⟨⟨(R Z538 u27 27),(R (R Z5770 u56 56) u120 120),(R Z538 u27 27),(R Z538 u27 27)⟩,⟨(R Z1866 u108 108),(R (R Z6944 u16 16) u80 80),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u124 (R u91 Z3032 91) 124),(R (R (R Z4606 u56 56) u102 102) u120 120)⟩,⟨⟨(R u20 Z1002 20),Z6084,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z2189,(R (R (R Z7454 u16 16) u80 80) u108 108),Z2189,Z2189⟩,Z3465,(R Z4875 u102 102)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5226 u102 102),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u91 Z1400 91),(R Z6398 u64 64),(R u91 Z1400 91),(R u91 Z1400 91)⟩,(R (R Z2461 u16 16) u64 64),Z3878⟩,⟨⟨Z365,(R (R Z5573 u56 56) u120 120),Z365,Z365⟩,⟨Z1753,(R Z6672 u64 64),Z1753,Z1753⟩,(R u124 Z2668 124),(R Z4336 u102 102)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5859 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u103 Z2004 103),(R (R Z7197 u16 16) u80 80),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z4680 u56 56) u120 120)⟩,⟨⟨Z1128,(R (R Z6174 u16 16) u80 80),Z1128,Z1128⟩,⟨Z2246,(R (R Z7481 u16 16) u80 80),Z2246,Z2246⟩,Z3632,(R Z4960 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19166 ok19166)
